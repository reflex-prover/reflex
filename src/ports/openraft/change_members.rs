//! Port of openraft `openraft/src/change_members.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

//! Membership change operations and types.
//!
//! This module defines the various types of membership changes that can be performed
//! on a Raft cluster, such as adding voters, removing voters, or replacing the entire membership.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fmt;

use crate::ports::openraft::shims::display_more::DisplayBTreeSetExt;
use crate::ports::openraft::shims::display_more::DisplaySliceExt;

use crate::ports::openraft::display_ext::DisplayBTreeMapDebugValueExt;
use crate::ports::openraft::node::Node;
use crate::ports::openraft::node::NodeId;
use vstd::prelude::*;

verus! {

/// Defines various actions to change the membership, including adding or removing learners or
/// voters.
#[derive(Debug)]
#[derive(PartialEq, Eq)]
#[verifier::external_derive] // recursive through `Batch(Vec<Self>)`: a verified derive is a cyclic definition for Verus
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub enum ChangeMembers<NID, N>
where
    NID: NodeId,
    N: Node,
{
    /// Upgrade learners to voters.
    ///
    /// The learners have to present or [`error::LearnerNotFound`](`crate::ports::openraft::error::LearnerNotFound`)
    /// error will be returned.
    AddVoterIds(BTreeSet<NID>),

    /// Add voters with corresponding nodes.
    AddVoters(BTreeMap<NID, N>),

    /// Remove voters, leave removed voters as learner or not.
    RemoveVoters(BTreeSet<NID>),

    /// Replace voter ids with a new set. The node of every new voter has to already be a learner.
    ReplaceAllVoters(BTreeSet<NID>),

    /// Add nodes to membership, as learners.
    ///
    /// it **WON'T** replace existing node.
    ///
    /// Prefer using this variant instead of `SetNodes` whenever possible, as `AddNodes` ensures
    /// safety, whereas incorrect usage of `SetNodes` can result in a brain split.
    /// See: [Update-Node](`crate::ports::openraft::docs::cluster_control::dynamic_membership#update-node`)
    AddNodes(BTreeMap<NID, N>),

    /// Add or replace nodes in membership config.
    ///
    /// it **WILL** replace an existing node.
    ///
    /// Prefer using `AddNodes` instead of `SetNodes` whenever possible, as `AddNodes` ensures
    /// safety, whereas incorrect usage of `SetNodes` can result in a brain split.
    /// See: [Update-Node](`crate::ports::openraft::docs::cluster_control::dynamic_membership#update-node`)
    SetNodes(BTreeMap<NID, N>),

    /// Remove nodes from membership.
    ///
    /// If a node is still a voter, it returns
    /// [`error::LearnerNotFound`](`crate::ports::openraft::error::LearnerNotFound`) error.
    RemoveNodes(BTreeSet<NID>),

    /// Replace all nodes with a new set.
    ///
    /// Every voter has to have a corresponding node in the new
    /// set, otherwise it returns [`error::LearnerNotFound`](`crate::ports::openraft::error::LearnerNotFound`) error.
    ReplaceAllNodes(BTreeMap<NID, N>),

    /// Apply multiple changes to membership config.
    ///
    /// The changes are applied in the order they are given.
    /// And it still finishes in a two-step joint config change.
    Batch(Vec<ChangeMembers<NID, N>>),
}

impl<NID, N> Clone for ChangeMembers<NID, N>
where
    NID: NodeId,
    N: Node,
{
    // [O2, T3] the derived clone of a recursive enum is a dependency cycle for Verus; the
    // hand-written clone is trusted with the derive's meaning
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        match self {
            Self::AddVoterIds(v) => Self::AddVoterIds(v.clone()),
            Self::AddVoters(v) => Self::AddVoters(v.clone()),
            Self::RemoveVoters(v) => Self::RemoveVoters(v.clone()),
            Self::ReplaceAllVoters(v) => Self::ReplaceAllVoters(v.clone()),
            Self::AddNodes(v) => Self::AddNodes(v.clone()),
            Self::SetNodes(v) => Self::SetNodes(v.clone()),
            Self::RemoveNodes(v) => Self::RemoveNodes(v.clone()),
            Self::ReplaceAllNodes(v) => Self::ReplaceAllNodes(v.clone()),
            Self::Batch(v) => Self::Batch(v.clone()),
        }
    }
}

/// Convert a series of ids to a `Replace` operation.
#[verifier::external]
impl<NID, N> From<BTreeSet<NID>> for ChangeMembers<NID, N>
where
    NID: NodeId,
    N: Node,
{
    fn from(r: BTreeSet<NID>) -> Self {
        let ids = r.into_iter().collect::<BTreeSet<NID>>();
        ChangeMembers::ReplaceAllVoters(ids)
    }
}

#[verifier::external]
impl<NID, N> From<Vec<NID>> for ChangeMembers<NID, N>
where
    NID: NodeId,
    N: Node,
{
    fn from(r: Vec<NID>) -> Self {
        let ids = r.into_iter().collect::<BTreeSet<NID>>();
        ChangeMembers::ReplaceAllVoters(ids)
    }
}

#[verifier::external]
impl<NID, N, const K: usize> From<[NID; K]> for ChangeMembers<NID, N>
where
    NID: NodeId,
    N: Node,
{
    fn from(r: [NID; K]) -> Self {
        let ids = r.into_iter().collect::<BTreeSet<NID>>();
        ChangeMembers::ReplaceAllVoters(ids)
    }
}

#[verifier::external]
impl<NID, N> fmt::Display for ChangeMembers<NID, N>
where
    NID: NodeId,
    N: Node,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ChangeMembers::AddVoterIds(ids) => {
                write!(f, "AddVoterIds({})", ids.display())
            }
            ChangeMembers::AddVoters(nodes) => {
                write!(f, "AddVoters({})", nodes.display())
            }
            ChangeMembers::RemoveVoters(ids) => {
                write!(f, "RemoveVoters({})", ids.display())
            }
            ChangeMembers::ReplaceAllVoters(ids) => {
                write!(f, "ReplaceAllVoters({})", ids.display())
            }
            ChangeMembers::AddNodes(nodes) => {
                write!(f, "AddNodes({})", nodes.display())
            }
            ChangeMembers::SetNodes(nodes) => {
                write!(f, "SetNodes({})", nodes.display())
            }
            ChangeMembers::RemoveNodes(ids) => {
                write!(f, "RemoveNodes({})", ids.display())
            }
            ChangeMembers::ReplaceAllNodes(nodes) => {
                write!(f, "ReplaceAllNodes({})", nodes.display())
            }
            ChangeMembers::Batch(changes) => {
                write!(f, "Batch({})", changes.as_slice().display_n(1024))
            }
        }
    }
}

} // verus!

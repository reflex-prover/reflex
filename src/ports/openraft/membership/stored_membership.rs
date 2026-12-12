//! Port of openraft `openraft/src/membership/stored_membership.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::collections::BTreeSet;
use std::fmt;
use std::sync::Arc;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;

use crate::ports::openraft::Membership;
use crate::ports::openraft::log_id::LogId;
use crate::ports::openraft::node::Node;
use crate::ports::openraft::node::NodeId;
use crate::ports::openraft::quorum::QuorumSet;
use crate::ports::openraft::vote::RaftCommittedLeaderId;
use vstd::prelude::*;

verus! {

/// This struct represents information about a membership config that has already been stored in the
/// raft logs.
///
/// It includes log id and a membership config. Such a record is used in the state machine or
/// snapshot to track the last membership and its log id. And it is also used as a return value for
/// functions that return membership and its log position.
///
/// It derives `Default` for building an uninitialized membership state, e.g., when a raft-node is
/// just created.
#[derive(Debug)]   // [O8-3, T16] the derived Clone written out below, with its specification
#[derive(PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub struct StoredMembership<CLID, NID, N>
where
    CLID: RaftCommittedLeaderId,
    NID: NodeId,
    N: Node,
{
    /// The id of the log that stores this membership config
    pub log_id: Option<LogId<CLID>>,

    /// Membership config
    pub membership: Membership<NID, N>,
}

impl<CLID, NID, N> Clone for StoredMembership<CLID, NID, N>   // [O8-3, T16]
where   // [O8-3, T16]
    CLID: RaftCommittedLeaderId,   // [O8-3, T16]
    NID: NodeId,   // [O8-3, T16]
    N: Node,   // [O8-3, T16]
{   // [O8-3, T16]
    fn clone(&self) -> (r: Self)   // [O8-3, T16]
        ensures r.log_id == self.log_id, crate::ports::openraft::coupling::member::mem_same(r.membership, self.membership),
    {   // [O8-3, T16]
        Self { log_id: self.log_id, membership: self.membership.clone() }   // [O8-3, T16] a field-wise clone (the log id is Copy)
    }   // [O8-3, T16]
}   // [O8-3, T16]

impl<CLID, NID, N> Default for StoredMembership<CLID, NID, N>
where
    CLID: RaftCommittedLeaderId,
    NID: NodeId,
    N: Node,
{
    fn default() -> Self {
        Self {
            log_id: None,
            membership: Membership::default(),
        }
    }
}

impl<CLID, NID, N> StoredMembership<CLID, NID, N>
where
    CLID: RaftCommittedLeaderId,
    NID: NodeId,
    N: Node,
{
    /// Create a new StoredMembership with the given log ID and membership configuration.
    pub fn new(log_id: Option<LogId<CLID>>, membership: Membership<NID, N>) -> (r: Self)
        ensures r.log_id == log_id, r.membership == membership,   // [O8-3]
    {
        Self { log_id, membership }
    }

    pub(crate) fn new_arc(log_id: Option<LogId<CLID>>, membership: Membership<NID, N>) -> (r: Arc<Self>)
        ensures (*r).log_id == log_id, (*r).membership == membership,   // [O8-3d]
    {
        Arc::new(Self::new(log_id, membership))
    }

    /// Get the log ID at which this membership was stored.
    pub fn log_id(&self) -> (r: &Option<LogId<CLID>>)
        ensures *r == self.log_id,
    {
        &self.log_id
    }

    /// Get the membership configuration.
    pub fn membership(&self) -> (r: &Membership<NID, N>)
        ensures *r == self.membership,
    {
        &self.membership
    }

    #[allow(dead_code)]
    pub(crate) fn is_voter(&self, nid: &NID) -> (r: bool)
        ensures vstd::laws_cmp::obeys_cmp::<NID>() ==> r == self.membership.is_voter_spec(*nid),
    {
        self.membership.is_voter(nid)
    }

    /// Get an iterator over the voter node IDs.
    pub fn voter_ids(&self) -> Vec<NID> {
        self.membership.voter_ids()
    }

    /// Returns an Iterator of all learner node ids. Voters are not included.
    pub(crate) fn learner_ids(&self) -> (r: Vec<NID>)
        ensures crate::ports::openraft::shims::verus_glue::clone_is_identity::<NID>() ==> forall|i: int| 0 <= i < r@.len() ==> self.membership.nodes@.contains_key(#[trigger] r@[i]),   // [contract audit, B row 13]
    {
        self.membership.learner_ids()
    }

    /// Get the node (either voter or learner) by node id.
    pub fn get_node(&self, node_id: &NID) -> (r: Option<&N>)
        ensures vstd::laws_cmp::obeys_cmp::<NID>() ==> (r is Some <==> self.membership.nodes@.contains_key(*node_id)),   // [contract audit, B row 13]
    {
        self.membership.get_node(node_id)
    }

    /// Get an iterator over all nodes (ID and node information).
    #[verifier::external_body]
    pub fn nodes(&self) -> impl Iterator<Item = (&NID, &N)> {
        self.membership.nodes()
    }

    /// Returns reference to the joint config.
    ///
    /// Membership is defined by a joint of multiple configs.
    /// Each config is a set of node-id.
    pub fn get_joint_config(&self) -> &Vec<BTreeSet<NID>> {
        self.membership.get_joint_config()
    }
}

#[verifier::external]
impl<CLID, NID, N> fmt::Display for StoredMembership<CLID, NID, N>
where
    CLID: RaftCommittedLeaderId,
    NID: NodeId,
    N: Node,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{{log_id:{}, {}}}", self.log_id.display(), self.membership)
    }
}

/// Implement node-id joint quorum set.
impl<CLID, NID, N> QuorumSet for StoredMembership<CLID, NID, N>
where
    CLID: RaftCommittedLeaderId,
    NID: NodeId,
    N: Node,
{
    type Id = NID;

    open spec fn is_quorum_spec(&self, ids: Set<NID>) -> bool { self.membership.is_quorum_spec(ids) }   // [O4-Q]

    proof fn lemma_quorum_monotone(&self, a: Set<NID>, b: Set<NID>) { self.membership.lemma_quorum_monotone(a, b); }   // [O4-Q]

    fn is_quorum<'a, I: Iterator<Item = &'a NID> + Clone>(&self, ids: I) -> bool {
        self.membership.is_quorum(ids)
    }

    open spec fn ids_spec(&self) -> Set<NID> { self.membership.ids_spec() }   // [contract audit, B row 51]

    #[verifier::prophetic]
    open spec fn ids_cond() -> bool { <Membership<NID, N> as QuorumSet>::ids_cond() }   // [contract audit, B row 51]

    fn ids(&self) -> BTreeSet<NID> {
        self.membership.ids()
    }
}

} // verus!

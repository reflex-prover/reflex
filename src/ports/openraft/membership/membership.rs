//! Port of openraft `openraft/src/membership/membership.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use core::fmt;
use std::collections::BTreeMap;
use std::collections::BTreeSet;


use crate::ports::openraft::ChangeMembers;
use crate::ports::openraft::errors::EmptyMembership;
use crate::ports::openraft::errors::MembershipError;
use crate::ports::openraft::errors::NodeNotFound;
use crate::ports::openraft::errors::Operation;
use crate::ports::openraft::membership::IntoNodes;
use crate::ports::openraft::node::Node;
use crate::ports::openraft::node::NodeId;
use crate::ports::openraft::quorum::QuorumBridge;
use crate::ports::openraft::quorum::QuorumIntersection;
use vstd::prelude::*;
use crate::ports::openraft::shims::verus_glue::UnwrapGlue;

verus! {


broadcast use crate::ports::hash_wf::group_tables_wf; // [trusted, Verus 0.2026.12] see ports/hash_wf.rs
/// The membership configuration of the cluster.
///
/// It could be a joint of one, two or more configs, i.e., a quorum is a node set that is superset
/// of a majority of every config.
#[derive(Debug, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub struct Membership<NID, N>
where
    NID: NodeId,
    N: Node,
{
    /// Multi configs of members.
    ///
    /// AKA a joint config in original raft paper.
    pub configs: Vec<BTreeSet<NID>>,

    /// Additional info of all nodes, e.g., the connecting host and port.
    ///
    /// A node-id key that is in `nodes` but is not in `configs` is a **learner**.
    pub nodes: BTreeMap<NID, N>,
}

impl<NID, N> Default for Membership<NID, N>
where
    NID: NodeId,
    N: Node,
{
    fn default() -> Self {
        Membership {
            configs: vec![],
            nodes: BTreeMap::new(),
        }
    }
}

impl<NID, N> From<BTreeMap<NID, N>> for Membership<NID, N>
where
    NID: NodeId,
    N: Node,
{
    #[verifier::loop_isolation(false)]
    fn from(b: BTreeMap<NID, N>) -> Self {
        let mut member_ids = BTreeSet::<NID>::new();
        let b_keys = crate::ports::openraft::shims::verus_glue::map_keys_vec(&b);
        for k in b_keys.iter() {
            member_ids.insert(k.clone());
        }
        Membership::new_unchecked(vec![member_ids], b)
    }
}

#[verifier::external]
impl<NID, N> fmt::Display for Membership<NID, N>
where
    NID: NodeId,
    N: Node,
{
    #[verifier::loop_isolation(false)]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{{voters:[",)?;

        for (i, c) in self.configs.iter().enumerate() {
            if i > 0 {
                write!(f, ",",)?;
            }

            write!(f, "{{",)?;
            for (i, node_id) in c.iter().enumerate() {
                if i > 0 {
                    write!(f, ",",)?;
                }
                self.fmt_node(f, node_id)?;
            }
            write!(f, "}}")?;
        }
        write!(f, "]")?;

        let all_node_ids = self.nodes.keys().cloned().collect::<BTreeSet<_>>();
        let members = self.voter_ids().into_iter().collect::<BTreeSet<_>>();

        write!(f, ", learners:[")?;

        for (learner_cnt, learner_id) in all_node_ids.difference(&members).enumerate() {
            if learner_cnt > 0 {
                write!(f, ",")?;
            }

            self.fmt_node(f, learner_id)?;
        }
        write!(f, "]}}")?;
        Ok(())
    }
}

// Public APIs
impl<NID, N> Membership<NID, N>
where
    NID: NodeId,
    N: Node,
{
    /// Create a new Membership from a joint config of voter-ids and a collection of all
    /// `Node` (voter nodes and learner nodes).
    ///
    /// A node id that is in `nodes` but is not in `config` is a **learner**.
    ///
    /// A node presents in `config` but not in `nodes` result in an error return.
    ///
    /// The `nodes` implements [`IntoNodes`] thus it can be `BTreeMap<NodeId, Node>` or
    /// `HashMap<NodeId,Node>` including all Voter and Learner nodes.
    pub fn new<T>(config: Vec<BTreeSet<NID>>, nodes: T) -> Result<Self, MembershipError<NID>>
    where T: IntoNodes<NID, N> {
        let m = Membership {
            configs: config,
            nodes: nodes.into_nodes(),
        };

        m.ensure_valid()?;
        Ok(m)
    }

    /// Create a new Membership with default nodes from voter configurations and a collection of all
    /// the node ids.
    ///
    /// A new [`Membership`] instance is built with `Node::default()`.
    ///
    /// # Arguments
    ///
    /// - `config`: Joint configuration containing sets of voter node IDs
    /// - `nodes`: Iterator of all node IDs in the cluster
    #[verifier::loop_isolation(false)]
    pub fn new_with_defaults(config: Vec<BTreeSet<NID>>, nodes: Vec<NID>) -> Self
    where N: Default
    {
        let mut voter_nodes = BTreeMap::<NID, N>::new();
        for c in config.iter() {
            let c_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(c);
            for x in c_snap.iter() {
                voter_nodes.insert(x.clone(), N::default());
            }
        }

        let mut node_map = BTreeMap::<NID, N>::new();
        for x in nodes.into_iter() {
            node_map.insert(x, N::default());
        }
        let nodes = Self::extend_nodes(node_map, &voter_nodes);

        Membership { configs: config, nodes }
    }

    /// Returns reference to the joint config.
    ///
    /// Membership is defined by a joint of multiple configs.
    /// Each config is a vec of node-id.
    ///
    /// The returned `Vec` contains one or more configs. If there is only one config, it is in a
    /// uniform config, otherwise, it is in a joint consensus.
    pub fn get_joint_config(&self) -> &Vec<BTreeSet<NID>> {
        &self.configs
    }

    /// Returns true if this membership is in joint consensus, i.e. it has more than one config.
    pub(crate) fn is_joint(&self) -> bool {
        self.configs.len() > 1
    }

    /// Returns an Iterator of all nodes(voters and learners).
    #[verifier::external_body]
    pub fn nodes(&self) -> impl Iterator<Item = (&NID, &N)> {
        self.nodes.iter()
    }

    /// Get the node (either voter or learner) by node id.
    pub fn get_node(&self, node_id: &NID) -> (r: Option<&N>)
        ensures vstd::laws_cmp::obeys_cmp::<NID>() ==> (r is Some <==> self.nodes@.contains_key(*node_id)),   // [contract audit, B row 13]
    {
        proof { broadcast use vstd::std_specs::btree::group_btree_axioms; }   // [contract audit, B row 13]
        self.nodes.get(node_id)
    }

    /// Returns an Iterator of all voter node ids. Learners are not included.
    #[verifier::loop_isolation(false)]
    pub fn voter_ids(&self) -> Vec<NID> {
        let mut ids = BTreeSet::<NID>::new();
        for c in self.configs.iter() {
            let c_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(c);
            for id in c_snap.iter() {
                ids.insert(id.clone());
            }
        }
        let mut v = Vec::<NID>::new();
        let ids_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&ids);
        for id in ids_snap.iter() {
            v.push(id.clone());
        }
        v
    }

    /// Returns an Iterator of all learner node ids. Voters are not included.
    #[verifier::loop_isolation(false)]
    pub fn learner_ids(&self) -> (r: Vec<NID>)
        ensures crate::ports::openraft::shims::verus_glue::clone_is_identity::<NID>() ==> forall|i: int| 0 <= i < r@.len() ==> self.nodes@.contains_key(#[trigger] r@[i]),   // [contract audit, B row 13] every learner is a node
    {
        let mut v = Vec::<NID>::new();
        let node_keys = crate::ports::openraft::shims::verus_glue::map_keys_vec(&self.nodes);
        for x in kt: node_keys.iter()   // [contract audit, T3] `kt:` names the iterator for the invariant (B row 13)
            invariant
                kt.history@.len() <= node_keys@.len(),
                forall|k: int| 0 <= k < kt.history@.len() ==> #[trigger] kt.history@[k] == node_keys@[k],
                crate::ports::openraft::shims::verus_glue::clone_is_identity::<NID>() ==> forall|i: int| 0 <= i < v@.len() ==> self.nodes@.contains_key(#[trigger] v@[i]),
        {
            proof { assert(self.nodes@.dom().contains(node_keys@[kt.history@.len() as int])); }   // [contract audit, B row 13] a key of the map
            if !self.is_voter(x) {
                v.push(x.clone());
            }
        }
        v
    }
}

impl<NID, N> Membership<NID, N>
where
    NID: NodeId,
    N: Node,
{
    /// Format one node as `<node_id>:<node>`, or `<node_id>:None` if this membership has no such
    /// node.
    #[verifier::external]
    fn fmt_node(&self, f: &mut fmt::Formatter<'_>, node_id: &NID) -> fmt::Result {
        write!(f, "{node_id}:")?;
        match self.get_node(node_id) {
            Some(n) => write!(f, "{n:?}"),
            None => write!(f, "None"),
        }
    }

    /// Return true if the given node id is either a voter or a learner.
    /// [O3] membership in specifications
    pub open spec fn contains_spec(&self, id: NID) -> bool { self.nodes@.contains_key(id) }

    pub(crate) fn contains(&self, node_id: &NID) -> (r: bool)
        ensures vstd::laws_cmp::obeys_cmp::<NID>() ==> r == self.contains_spec(*node_id),
    {
        proof { broadcast use vstd::std_specs::btree::group_btree_axioms; }
        self.nodes.contains_key(node_id)
    }

    /// Check if the given `NodeId` exists and is a voter.
    #[verifier::loop_isolation(false)]
    pub(crate) fn is_voter(&self, node_id: &NID) -> (r: bool)
        ensures vstd::laws_cmp::obeys_cmp::<NID>() ==> r == self.is_voter_spec(*node_id),
    {
        proof { broadcast use vstd::std_specs::btree::group_btree_axioms; }
        // [O3, T3] the iterator loop as an index loop, so that the position carries the invariant
        for i in 0..self.configs.len()
            invariant vstd::laws_cmp::obeys_cmp::<NID>() ==> forall|j: int| 0 <= j < i ==> !(#[trigger] self.configs[j]@.contains(*node_id)),
        {
            if self.configs[i].contains(node_id) {
                return true;
            }
        }
        false
    }

    /// Create a new Membership the same as [`Self::new()`], but does not add the default
    /// value `Node::default()` if a voter id is not in `nodes`. Thus, it may create an invalid
    /// instance.
    pub(crate) fn new_unchecked<T>(configs: Vec<BTreeSet<NID>>, nodes: T) -> Self
    where T: IntoNodes<NID, N> {
        let nodes = nodes.into_nodes();
        Membership { configs, nodes }
    }

    /// Extends nodes btreemap with another.
    ///
    /// Node that present in `old` will **NOT** be replaced because changing the address of a node
    /// potentially breaks consensus guarantees.
    #[verifier::loop_isolation(false)]
    pub(crate) fn extend_nodes(old: BTreeMap<NID, N>, new: &BTreeMap<NID, N>) -> BTreeMap<NID, N> {
        let mut res = old;

        let new_entries = crate::ports::openraft::shims::verus_glue::map_entries_vec(new);
        for kv in new_entries.iter() {
            let k = &kv.0;
            let v = &kv.1;
            if !res.contains_key(k) {
                res.insert(k.clone(), v.clone());
            }
        }

        res
    }

    /// Ensure the membership config is valid:
    /// - No empty sub-config in it.
    /// - Every voter has a corresponding Node.
    pub(crate) fn ensure_valid(&self) -> Result<(), MembershipError<NID>> {
        self.ensure_non_empty_config()?;
        self.ensure_voter_nodes().map_err(|nid| NodeNotFound::new(nid, Operation::None))?;
        Ok(())
    }

    /// Ensures that no sub-config in this joint config is empty.
    #[verifier::loop_isolation(false)]
    pub(crate) fn ensure_non_empty_config(&self) -> Result<(), EmptyMembership> {
        for c in self.get_joint_config().iter() {
            if c.is_empty() {
                return Err(EmptyMembership {});
            }
        }

        Ok(())
    }

    /// Ensures that this membership defines a quorum: it holds at least one sub-config, and none
    /// of them is empty.
    ///
    /// Zero sub-configs is as unusable as an empty sub-config: [`QuorumSet::is_quorum()`] iterates
    /// the sub-configs, so with none of them it returns true for every node set.
    ///
    /// [`Membership::default()`] carries exactly that value as the empty sentinel, and storage
    /// implementations round-trip it through [`Membership::new()`], so this check is not part of
    /// [`Membership::ensure_valid()`]. Only a path that reads quorums out of a caller-supplied
    /// membership calls it.
    ///
    /// [`QuorumSet::is_quorum()`]: crate::ports::openraft::quorum::QuorumSet::is_quorum
    pub(crate) fn ensure_quorum_defined(&self) -> Result<(), EmptyMembership> {
        if self.get_joint_config().is_empty() {
            return Err(EmptyMembership {});
        }

        self.ensure_non_empty_config()
    }

    /// Ensures that every vote has a corresponding Node.
    ///
    /// If a voter is found not having a Node, it returns the voter node id in an `Err()`
    #[verifier::loop_isolation(false)]
    pub(crate) fn ensure_voter_nodes(&self) -> Result<(), NID> {
        for voter_id in self.voter_ids() {
            if !self.nodes.contains_key(&voter_id) {
                return Err(voter_id);
            }
        }

        Ok(())
    }

    /// Returns the first node id that both memberships know but describe with a different [`Node`].
    ///
    /// A node id that only one of the two memberships knows is skipped: adding a node and removing
    /// a node are not metadata changes.
    #[verifier::loop_isolation(false)]
    pub(crate) fn find_changed_node_metadata(&self, other: &Self) -> Option<NID> {
        let node_entries = crate::ports::openraft::shims::verus_glue::map_entries_vec(&self.nodes);
        for kv in node_entries.iter() {
            let node_id = &kv.0;
            let node = &kv.1;
            if let Some(other_node) = other.nodes.get(node_id) {
                if other_node != node {
                    return Some(node_id.clone());
                }
            }
        }

        None
    }

    // ---
    // Quorum related internal API
    // ---
    /// Returns true if one membership can be appended directly on top of the other, as a single
    /// log entry without an intermediate joint membership.
    ///
    /// The predicate is symmetric, and it accepts a transition only when quorum intersection
    /// follows from one of two cases:
    ///
    /// - Both memberships are uniform, i.e. each has exactly one voter set, and the two voter sets
    ///   differ by at most one node id. The majority sizes then leave no room for two disjoint
    ///   quorums.
    /// - Otherwise, the two memberships share an exactly equal voter set, which is the same
    ///   argument [`QuorumIntersection::intersects_with()`] makes for joint consensus.
    ///
    /// The rule is conservative: it rejects some transitions whose quorums do intersect. See
    /// [`UnsupportedMembershipTransition`] for examples.
    ///
    /// [`UnsupportedMembershipTransition`]: crate::ports::openraft::errors::UnsupportedMembershipTransition
    #[verifier::loop_isolation(false)]
    pub(crate) fn is_direct_append_compatible_with(&self, other: &Self) -> bool {
        if self.ensure_quorum_defined().is_err() {
            return false;
        }
        if other.ensure_quorum_defined().is_err() {
            return false;
        }

        let both_uniform = self.configs.len() == 1 && other.configs.len() == 1;

        if both_uniform {
            // [O2, T3] the count stops at two (the result is `differing <= 1`): overflow-free
            let mut differing = 0usize;
            let self_config_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&self.configs[0]);
            for id in self_config_snap.iter()
                invariant differing <= 1,
            {
                if !other.configs[0].contains(id) {
                    differing += 1;
                    if differing > 1 {
                        return false;
                    }
                }
            }
            let other_config_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&other.configs[0]);
            for id in other_config_snap.iter()
                invariant differing <= 1,
            {
                if !self.configs[0].contains(id) {
                    differing += 1;
                    if differing > 1 {
                        return false;
                    }
                }
            }
            return differing <= 1;
        }

        let intersects = self.configs.intersects_with(&other.configs);
        intersects == Some(true)
    }

    /// Returns the next coherent membership to change to, while the expected final membership is
    /// `goal`.
    ///
    /// `retain` specifies whether to retain the removed voters as learners, i.e., nodes that
    /// continue to receive log replication from the leader.
    ///
    /// E.g.(`cicj` is a joint membership of `ci` and `cj`):
    /// - `c1.next_step(c1)` returns `c1`
    /// - `c1.next_step(c2)` returns `c1c2`
    /// - `c1c2.next_step(c2)` returns `c2`
    /// - `c1c2.next_step(c1)` returns `c1`
    /// - `c1c2.next_step(c3)` returns `c2c3`
    ///
    /// With this method the membership change algo is simplified to:
    /// ```ignore
    /// while curr != goal {
    ///     let next = curr.next_coherent(goal);
    ///     change_membership(next);
    ///     curr = next;
    /// }
    /// ```
    #[verifier::loop_isolation(false)]
    pub(crate) fn next_coherent(&self, goal: BTreeSet<NID>, retain: bool) -> Self {
        let config = self.configs.bridge_to(goal);

        let mut nodes = self.nodes.clone();

        if !retain {
            let mut old_voter_ids = BTreeSet::<NID>::new();
            for c in self.configs.iter() {
                let c_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(c);
            for id in c_snap.iter() {
                    old_voter_ids.insert(id.clone());
                }
            }
            let mut new_voter_ids = BTreeSet::<NID>::new();
            for c in config.iter() {
                let c_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(c);
            for id in c_snap.iter() {
                    new_voter_ids.insert(id.clone());
                }
            }

            let old_voter_ids_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&old_voter_ids);
            for node_id in old_voter_ids_snap.iter() {
                if !new_voter_ids.contains(node_id) {
                    nodes.remove(node_id);
                }
            }
        };

        Membership::new_unchecked(config, nodes)
    }

    /// Apply a change-membership request and return a new instance.
    ///
    /// It ensures that the returned instance is valid.
    ///
    /// `retain` specifies whether to retain the removed voters as learners, i.e., nodes that
    /// continue to receive log replication from the leader.
    pub(crate) fn change(self, change: ChangeMembers<NID, N>, retain: bool) -> Result<Self, MembershipError<NID>>
        requires self.configs.len() > 0,   // [K row] a membership has at least one configuration (openraft's `Validate`)
    {
        let mut this = self;
        crate::ports::openraft::shims::tracing::debug!("{}: change: {:?}", func_name!(), change);

        let Membership { mut configs, nodes } = this.clone().compute_target_membership(change);

        // Safe unwrap(): membership changes are only evaluated on an initialized leader.
        let target_voter_ids = configs.pop().unwrap_glue();

        this.nodes = nodes;
        let new_membership = this.next_coherent(target_voter_ids, retain);

        crate::ports::openraft::shims::tracing::debug!("new membership: {}", new_membership);

        new_membership.ensure_valid()?;

        Ok(new_membership)
    }

    /// Compute the target membership configuration by applying a membership change.
    ///
    /// This method:
    /// - Uses only the last config entry from the current membership. If there are multiple
    ///   entries, it indicates an ongoing joint consensus change. The last entry represents the
    ///   target configuration toward which the cluster is transitioning.
    /// - Applies the specified membership change to create a new target configuration
    /// - Returns a new `Membership` with the target voter IDs and nodes
    ///
    /// Note: This is an intermediate step in membership changes. The result may need to be
    /// transformed into a coherent configuration before being applied.
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::loop_isolation(false)]
    fn compute_target_membership(self, change: ChangeMembers<NID, N>) -> (r: Membership<NID, N>)
        requires self.configs.len() > 0,
        ensures r.configs.len() > 0,
    {
        let mut this = self;
        let last = this.get_joint_config().last().cloned().unwrap_or_default();

        // `None` means the change does not touch the voter set, only `nodes`.
        let new_voter_ids: Option<BTreeSet<NID>> = match change {
            ChangeMembers::AddVoterIds(add_voter_ids) => {
                let mut ids = last.clone();
                let add_voter_ids_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&add_voter_ids);
                for id in add_voter_ids_snap.iter() {
                    ids.insert(id.clone());
                }
                Some(ids)
            }
            ChangeMembers::AddVoters(add_voters) => {
                // Add nodes without overriding existent
                this.nodes = Self::extend_nodes(this.nodes, &add_voters);

                let mut ids = last.clone();
                let add_voter_keys = crate::ports::openraft::shims::verus_glue::map_keys_vec(&add_voters);
                for id in add_voter_keys.iter() {
                    ids.insert(id.clone());
                }
                Some(ids)
            }
            ChangeMembers::RemoveVoters(remove_voter_ids) => {
                let mut ids = BTreeSet::<NID>::new();
                let last_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&last);
                for id in last_snap.iter() {
                    if !remove_voter_ids.contains(id) {
                        ids.insert(id.clone());
                    }
                }
                Some(ids)
            }
            ChangeMembers::ReplaceAllVoters(all_voter_ids) => Some(all_voter_ids),
            ChangeMembers::AddNodes(add_nodes) => {
                // When adding nodes, do not override existing node
                let add_node_entries = crate::ports::openraft::shims::verus_glue::map_entries_vec(&add_nodes);
                for kv in add_node_entries.iter() {
                    let node_id = &kv.0;
                    let node = &kv.1;
                    if !this.nodes.contains_key(node_id) {
                        this.nodes.insert(node_id.clone(), node.clone());
                    }
                }
                None
            }
            ChangeMembers::SetNodes(set_nodes) => {
                let set_node_entries = crate::ports::openraft::shims::verus_glue::map_entries_vec(&set_nodes);
                for kv in set_node_entries.iter() {
                    let node_id = &kv.0;
                    let node = &kv.1;
                    this.nodes.insert(node_id.clone(), node.clone());
                }
                None
            }
            ChangeMembers::RemoveNodes(remove_node_ids) => {
                let remove_node_ids_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&remove_node_ids);
                for node_id in remove_node_ids_snap.iter() {
                    this.nodes.remove(node_id);
                }
                None
            }
            ChangeMembers::ReplaceAllNodes(all_nodes) => {
                this.nodes = all_nodes;
                None
            }
            ChangeMembers::Batch(batch) => {
                // Each nested change already updated `configs` as needed.
                for change in batch
                    invariant this.configs.len() > 0,
                {
                    this = this.compute_target_membership(change);
                }
                None
            }
        };

        if let Some(voter_ids) = new_voter_ids {
            this.configs = vec![voter_ids];
        }

        this
    }
}

#[cfg(test)]
#[verifier::external]
mod tests {
    use crate::ports::openraft::shims::maplit::btreemap;
    use crate::ports::openraft::shims::maplit::btreeset;

    use crate::ports::openraft::ChangeMembers;
    use crate::ports::openraft::Membership;
    use crate::ports::openraft::errors::ChangeMembershipError;
    use crate::ports::openraft::errors::EmptyMembership;
    use crate::ports::openraft::errors::LearnerNotFound;
    use crate::ports::openraft::errors::MembershipError;
    use crate::ports::openraft::type_config::alias::ChangeMembershipErrorOf;

    #[test]
    fn test_membership_ensure_voter_nodes() -> anyhow::Result<()> {
        let m = Membership::<u64, crate::ports::openraft::EmptyNode> {
            configs: vec![btreeset! {1,2}],
            nodes: btreemap! {1=> crate::ports::openraft::EmptyNode {}},
        };
        assert_eq!(Err(2), m.ensure_voter_nodes());
        Ok(())
    }

    #[test]
    fn test_membership_change() -> anyhow::Result<()> {
        let m = || Membership::<u64, crate::ports::openraft::EmptyNode> {
            configs: vec![btreeset! {1,2}],
            nodes: btreemap! {1=> crate::ports::openraft::EmptyNode {},2=> crate::ports::openraft::EmptyNode {},3=> crate::ports::openraft::EmptyNode {}},
        };

        // Add: no such learner
        {
            let res = m().change(ChangeMembers::AddVoterIds(btreeset! {4}), true);
            let err: ChangeMembershipErrorOf = res.unwrap_err().into();
            assert_eq!(
                ChangeMembershipError::LearnerNotFound(LearnerNotFound { node_id: 4 }),
                err
            );
        }

        // Add: ok
        {
            let res = m().change(ChangeMembers::AddVoterIds(btreeset! {3}), true);
            assert_eq!(
                Ok(Membership::<u64, crate::ports::openraft::EmptyNode> {
                    configs: vec![btreeset! {1,2}, btreeset! {1,2,3}],
                    nodes: btreemap! {1=> crate::ports::openraft::EmptyNode {},2=> crate::ports::openraft::EmptyNode {},3=> crate::ports::openraft::EmptyNode {}}
                }),
                res
            );
        }

        // AddVoters
        {
            let res = m().change(ChangeMembers::AddVoters(btreemap! {5=> crate::ports::openraft::EmptyNode {}}), true);
            assert_eq!(
                Ok(Membership::<u64, crate::ports::openraft::EmptyNode> {
                    configs: vec![btreeset! {1,2}, btreeset! {1,2,5}],
                    nodes: btreemap! {1=> crate::ports::openraft::EmptyNode {},2=> crate::ports::openraft::EmptyNode {},3=> crate::ports::openraft::EmptyNode {},5=> crate::ports::openraft::EmptyNode {}}
                }),
                res
            );
        }

        // Remove: no such voter
        {
            let res = m().change(ChangeMembers::RemoveVoters(btreeset! {5}), true);
            assert_eq!(
                Ok(Membership::<u64, crate::ports::openraft::EmptyNode> {
                    configs: vec![btreeset! {1,2}],
                    nodes: btreemap! {1=> crate::ports::openraft::EmptyNode {},2=> crate::ports::openraft::EmptyNode {},3=> crate::ports::openraft::EmptyNode {}}
                }),
                res
            );
        }

        // Remove: become empty
        {
            let res = m().change(ChangeMembers::RemoveVoters(btreeset! {1,2}), true);
            assert_eq!(Err(MembershipError::EmptyMembership(EmptyMembership {})), res);
        }

        // Remove: OK retain
        {
            let res = m().change(ChangeMembers::RemoveVoters(btreeset! {1}), true);
            assert_eq!(
                Ok(Membership::<u64, crate::ports::openraft::EmptyNode> {
                    configs: vec![btreeset! {1,2}, btreeset! {2}],
                    nodes: btreemap! {1=> crate::ports::openraft::EmptyNode {},2=> crate::ports::openraft::EmptyNode {},3=> crate::ports::openraft::EmptyNode {}}
                }),
                res
            );
        }

        // Remove: OK, not retain; learner not removed
        {
            let res = m().change(ChangeMembers::RemoveVoters(btreeset! {1}), false);
            assert_eq!(
                Ok(Membership::<u64, crate::ports::openraft::EmptyNode> {
                    configs: vec![btreeset! {1,2}, btreeset! {2}],
                    nodes: btreemap! {1=> crate::ports::openraft::EmptyNode {},2=> crate::ports::openraft::EmptyNode {},3=> crate::ports::openraft::EmptyNode {}}
                }),
                res
            );
        }

        // Remove: OK, not retain; learner removed
        {
            let mem = Membership::<u64, crate::ports::openraft::EmptyNode> {
                configs: vec![btreeset! {1,2}, btreeset! {2}],
                nodes: btreemap! {1=> crate::ports::openraft::EmptyNode {},2=> crate::ports::openraft::EmptyNode {},3=> crate::ports::openraft::EmptyNode {}},
            };
            let res = mem.change(ChangeMembers::RemoveVoters(btreeset! {1}), false);
            assert_eq!(
                Ok(Membership::<u64, crate::ports::openraft::EmptyNode> {
                    configs: vec![btreeset! {2}],
                    nodes: btreemap! {2=> crate::ports::openraft::EmptyNode {},3=> crate::ports::openraft::EmptyNode {}}
                }),
                res
            );
        }

        // Replace:
        {
            let res = m().change(ChangeMembers::ReplaceAllVoters(btreeset! {2}), false);
            assert_eq!(
                Ok(Membership::<u64, crate::ports::openraft::EmptyNode> {
                    configs: vec![btreeset! {1,2}, btreeset! {2}],
                    nodes: btreemap! {1=> crate::ports::openraft::EmptyNode {},2=> crate::ports::openraft::EmptyNode {},3=> crate::ports::openraft::EmptyNode {}}
                }),
                res
            );
        }

        // AddNodes: existent voter
        {
            let res = m().change(ChangeMembers::AddNodes(btreemap! {2=> crate::ports::openraft::EmptyNode {}}), false);
            assert_eq!(
                Ok(Membership::<u64, crate::ports::openraft::EmptyNode> {
                    configs: vec![btreeset! {1,2}],
                    nodes: btreemap! {1=> crate::ports::openraft::EmptyNode {},2=> crate::ports::openraft::EmptyNode {},3=> crate::ports::openraft::EmptyNode {}}
                }),
                res
            );
        }

        // AddNodes: existent learner
        {
            let res = m().change(ChangeMembers::AddNodes(btreemap! {3=> crate::ports::openraft::EmptyNode {}}), false);
            assert_eq!(
                Ok(Membership::<u64, crate::ports::openraft::EmptyNode> {
                    configs: vec![btreeset! {1,2}],
                    nodes: btreemap! {1=> crate::ports::openraft::EmptyNode {},2=> crate::ports::openraft::EmptyNode {},3=> crate::ports::openraft::EmptyNode {}}
                }),
                res
            );
        }

        // AddNodes: Ok
        {
            let res = m().change(ChangeMembers::AddNodes(btreemap! {4=> crate::ports::openraft::EmptyNode {}}), false);
            assert_eq!(
                Ok(Membership::<u64, crate::ports::openraft::EmptyNode> {
                    configs: vec![btreeset! {1,2}],
                    nodes: btreemap! {1=> crate::ports::openraft::EmptyNode {},2=> crate::ports::openraft::EmptyNode {},3=> crate::ports::openraft::EmptyNode {}, 4=> crate::ports::openraft::EmptyNode {}}
                }),
                res
            );
        }

        // SetNodes: Ok
        {
            let m = || Membership::<u64, u64> {
                configs: vec![btreeset! {1,2}],
                nodes: btreemap! {1=>1,2=>2,3=>3},
            };

            let res = m().change(ChangeMembers::SetNodes(btreemap! {3=>30, 4=>40}), false);
            assert_eq!(
                Ok(Membership::<u64, u64> {
                    configs: vec![btreeset! {1,2}],
                    nodes: btreemap! {1=>1,2=>2,3=>30, 4=>40}
                }),
                res
            );
        }

        // RemoveNodes: cannot remove node for voter
        {
            let res = m().change(ChangeMembers::RemoveNodes(btreeset! {2}), false);
            let err: ChangeMembershipErrorOf = res.unwrap_err().into();
            assert_eq!(
                ChangeMembershipError::LearnerNotFound(LearnerNotFound { node_id: 2 }),
                err
            );
        }

        // RemoveNodes: Ok
        {
            let res = m().change(ChangeMembers::RemoveNodes(btreeset! {3}), false);
            assert_eq!(
                Ok(Membership::<u64, crate::ports::openraft::EmptyNode> {
                    configs: vec![btreeset! {1,2}],
                    nodes: btreemap! {1=> crate::ports::openraft::EmptyNode {},2=> crate::ports::openraft::EmptyNode {}}
                }),
                res
            );
        }

        // ReplaceAllNodes: Ok
        {
            let res = m().change(ChangeMembers::ReplaceAllNodes(btreemap! {1=> crate::ports::openraft::EmptyNode {},2=> crate::ports::openraft::EmptyNode {},4=> crate::ports::openraft::EmptyNode {}}), false);
            assert_eq!(
                Ok(Membership::<u64, crate::ports::openraft::EmptyNode> {
                    configs: vec![btreeset! {1,2}],
                    nodes: btreemap! {1=> crate::ports::openraft::EmptyNode {},2=> crate::ports::openraft::EmptyNode {},4=> crate::ports::openraft::EmptyNode {}}
                }),
                res
            );
        }

        Ok(())
    }

    /// Test membership change described by a batch operation.
    ///
    /// The batch operations add one voter and remove another.
    /// It still finishes in a two-step joint config change.
    #[test]
    fn test_membership_change_batch() -> anyhow::Result<()> {
        let m = || Membership::<u64, crate::ports::openraft::EmptyNode> {
            configs: vec![btreeset! {1,2}],
            nodes: btreemap! {1=> crate::ports::openraft::EmptyNode {},2=> crate::ports::openraft::EmptyNode {},3=> crate::ports::openraft::EmptyNode {}},
        };

        let rm_2_add_5 = || {
            ChangeMembers::Batch(vec![
                ChangeMembers::RemoveVoters(btreeset! {2}),
                ChangeMembers::AddVoters(btreemap! {5=> crate::ports::openraft::EmptyNode {}}),
            ])
        };

        let step1 = m().change(rm_2_add_5(), false)?;

        assert_eq!(step1, Membership::<u64, crate::ports::openraft::EmptyNode> {
            configs: vec![btreeset! {1,2}, btreeset! {1,5}],
            nodes: btreemap! {1=> crate::ports::openraft::EmptyNode {},2=> crate::ports::openraft::EmptyNode {},3=> crate::ports::openraft::EmptyNode {},5=> crate::ports::openraft::EmptyNode {}}
        });

        let step2 = step1.change(rm_2_add_5(), false)?;

        assert_eq!(step2, Membership::<u64, crate::ports::openraft::EmptyNode> {
            configs: vec![btreeset! {1,5}],
            nodes: btreemap! {1=> crate::ports::openraft::EmptyNode {},3=> crate::ports::openraft::EmptyNode {}, 5=> crate::ports::openraft::EmptyNode {}}
        });

        Ok(())
    }
}

// [O2] conversion spec deferred (O4): `obeys_from_spec` is false, the exec result unconstrained in proofs
impl<NID, N> vstd::std_specs::convert::FromSpecImpl<BTreeMap<NID, N>> for Membership<NID, N>
where
    NID: NodeId,
    N: Node,
{
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(v: BTreeMap<NID, N>) -> Self { arbitrary() }
}

// [O3, T16] `Membership`'s `Clone` written out, with what the proofs use of it: the configuration count
// (the sets' clones have no specification)
impl<NID, N> Clone for Membership<NID, N>
where
    NID: NodeId,
    N: Node,
{
    fn clone(&self) -> (r: Self)
        ensures r.configs.len() == self.configs.len(),
            forall|i: int| 0 <= i < r.configs.len() ==> (#[trigger] r.configs[i])@ == self.configs[i]@, r.nodes@ == self.nodes@,   // [O8-3] the configurations and the nodes are cloned
    {
        proof { assert(vstd::pervasive::obeys_clone_eq::<N>()); }   // [trusted, Verus 0.2026.12] the cloned nodes are the nodes; see ports/hash_wf.rs
        Membership { configs: self.configs.clone(), nodes: self.nodes.clone() }
    }
}

// [O3] voter membership in specifications (a node is a voter when some configuration contains it)
impl<NID, N> Membership<NID, N>
where
    NID: NodeId,
    N: Node,
{
    pub open spec fn is_voter_spec(&self, id: NID) -> bool {
        exists|i: int| 0 <= i < self.configs.len() && #[trigger] self.configs[i]@.contains(id)
    }
}

} // verus!

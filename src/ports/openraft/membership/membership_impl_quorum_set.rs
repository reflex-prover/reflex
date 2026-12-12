//! Port of openraft `openraft/src/membership/membership_impl_quorum_set.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::collections::BTreeSet;

use crate::ports::openraft::Membership;
use crate::ports::openraft::node::Node;
use crate::ports::openraft::node::NodeId;
use crate::ports::openraft::quorum::QuorumSet;
use vstd::prelude::*;

verus! {


broadcast use crate::ports::hash_wf::group_tables_wf; // [trusted, Verus 0.2026.12] see ports/hash_wf.rs
impl<NID, N> QuorumSet for Membership<NID, N>
where
    NID: NodeId,
    N: Node,
{
    type Id = NID;

    /// [O4-Q] A joint quorum over the membership's configs.
    open spec fn is_quorum_spec(&self, ids: Set<NID>) -> bool { forall|i: int| 0 <= i < self.configs.len() ==> (#[trigger] self.configs[i]).is_quorum_spec(ids) }

    proof fn lemma_quorum_monotone(&self, a: Set<NID>, b: Set<NID>) {
        assert forall|i: int| 0 <= i < self.configs.len() implies (#[trigger] self.configs[i]).is_quorum_spec(b) by { self.configs[i].lemma_quorum_monotone(a, b); }
    }

    #[verifier::external_body]   // [O4-Q, trusted] asks every config over a cloned generic iterator
    #[verifier::loop_isolation(false)]
    fn is_quorum<'a, I>(&self, ids: I) -> bool
    where I: Iterator<Item = &'a NID> + Clone {
        for config in self.configs.iter() {
            if !config.is_quorum(ids.clone()) {
                return false;
            }
        }
        true
    }

    /// [contract audit, B row 51] The voters: the union of the configs.
    open spec fn ids_spec(&self) -> Set<NID> { crate::ports::openraft::coupling::quorum::union_upto(self.configs@, self.configs@.len() as int) }

    #[verifier::prophetic]
    open spec fn ids_cond() -> bool { vstd::laws_cmp::obeys_cmp::<NID>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<NID>() }   // [contract audit, B row 51]

    #[verifier::loop_isolation(false)]
    fn ids(&self) -> BTreeSet<NID> {
        let mut ids = BTreeSet::new();
        proof { crate::ports::openraft::coupling::quorum::lemma_union_zero(self.configs@); }   // [contract audit, B row 51]
        for config in it: self.configs.iter()   // [contract audit, T3] `it:` names the iterator for the invariant (B row 51)
            invariant
                it.history@.len() <= self.configs@.len(),
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == self.configs@[k],
                Self::ids_cond() ==> ids@ == crate::ports::openraft::coupling::quorum::union_upto(self.configs@, it.history@.len() as int),
        {
            let ghost n = it.history@.len() as int;
            let config_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(config);
            proof { crate::ports::openraft::coupling::quorum::lemma_take_zero_set(ids@, config_snap@); }   // [contract audit, B row 51]
            for id in jt: config_snap.iter()   // [contract audit, T3] `jt:` (B row 51)
                invariant
                    jt.history@.len() <= config_snap@.len(),
                    forall|k: int| 0 <= k < jt.history@.len() ==> #[trigger] jt.history@[k] == config_snap@[k],
                    Self::ids_cond() ==> ids@ == crate::ports::openraft::coupling::quorum::union_upto(self.configs@, n) + config_snap@.take(jt.history@.len() as int).to_set(),
            {
                proof { crate::ports::openraft::coupling::quorum::lemma_take_push_set(crate::ports::openraft::coupling::quorum::union_upto(self.configs@, n), config_snap@, jt.history@.len() as int); }   // [contract audit, B row 51]
                ids.insert(id.clone());
            }
            proof { crate::ports::openraft::coupling::quorum::lemma_union_step(self.configs@, n, config_snap@); }   // [contract audit, B row 51]
        }
        ids
    }
}

#[cfg(test)]
#[verifier::external]
mod tests {
    use crate::ports::openraft::shims::maplit::btreemap;
    use crate::ports::openraft::shims::maplit::btreeset;

    use crate::ports::openraft::Membership;
    use crate::ports::openraft::quorum::QuorumSet;

    // `Membership` is the joint of its `configs`. `is_quorum`/`ids` read only `configs`,
    // so `nodes` is left empty in the quorum-set tests below.

    #[test]
    fn test_membership_is_quorum() -> anyhow::Result<()> {
        // Single config: simple majority.
        {
            let m12345 = Membership::<u64, crate::ports::openraft::EmptyNode> {
                configs: vec![btreeset! {1,2,3,4,5}],
                nodes: btreemap! {},
            };

            assert!(!m12345.is_quorum([0].iter()));
            assert!(!m12345.is_quorum([0, 1, 2].iter()));
            assert!(!m12345.is_quorum([6, 7, 8].iter()));
            assert!(m12345.is_quorum([1, 2, 3].iter()));
            assert!(m12345.is_quorum([3, 4, 5].iter()));
            assert!(m12345.is_quorum([1, 3, 4, 5].iter()));
        }

        // Joint config: must be a majority in every config.
        {
            let m12345_678 = Membership::<u64, crate::ports::openraft::EmptyNode> {
                configs: vec![btreeset! {1,2,3,4,5}, btreeset! {6,7,8}],
                nodes: btreemap! {},
            };

            assert!(!m12345_678.is_quorum([0].iter()));
            assert!(!m12345_678.is_quorum([0, 1, 2].iter()));
            assert!(!m12345_678.is_quorum([6, 7, 8].iter()));
            assert!(!m12345_678.is_quorum([1, 2, 3].iter()));
            assert!(m12345_678.is_quorum([1, 2, 3, 6, 7].iter()));
            assert!(m12345_678.is_quorum([1, 2, 3, 4, 7, 8].iter()));
        }

        Ok(())
    }

    #[test]
    fn test_membership_ids() -> anyhow::Result<()> {
        let m12345_678 = Membership::<u64, crate::ports::openraft::EmptyNode> {
            configs: vec![btreeset! {1,2,3,4,5}, btreeset! {4,5,6,7,8}],
            nodes: btreemap! {},
        };

        assert_eq!(btreeset! {1,2,3,4,5,6,7,8}, m12345_678.ids().into_iter().collect());

        Ok(())
    }
}

} // verus!

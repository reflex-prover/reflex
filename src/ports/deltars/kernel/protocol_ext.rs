//! [DL1] delta-rs `kernel/models/actions.rs:207-231`: the two `ProtocolExt` methods the commit path calls.
use std::collections::HashSet;
use crate::ports::deltars::kernel::{Protocol, TableFeature};
use vstd::prelude::*;

verus! {

broadcast use {crate::ports::deltars::shims::delta_kernel::table_features::axiom_table_feature_obeys_key_model, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs

/// delta-rs `kernel/models/actions.rs:207-209`: the two methods the commit path calls.
pub(crate) trait ProtocolExt {
    fn reader_features_set(&self) -> Option<HashSet<TableFeature>>;
    fn writer_features_set(&self) -> Option<HashSet<TableFeature>>;
}

/// delta-rs `kernel/models/actions.rs:222-231`; the `map(..).collect()` chain is a loop (T3).
impl ProtocolExt for Protocol {
    fn reader_features_set(&self) -> Option<HashSet<TableFeature>> {
        match self.reader_features() {
            Some(features) => Some(feature_set(features)),
            None => None,
        }
    }

    fn writer_features_set(&self) -> Option<HashSet<TableFeature>> {
        match self.writer_features() {
            Some(features) => Some(feature_set(features)),
            None => None,
        }
    }
}

/// `features.iter().cloned().collect()` (T3).
pub fn feature_set(features: &[TableFeature]) -> (out: HashSet<TableFeature>)
    ensures
        out@ == features@.to_set(),
{
    let mut out: HashSet<TableFeature> = HashSet::new();
    for f in it: features.iter()
        invariant
            it.history@.len() <= features@.len(),
            forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == features@[k],
            out@ == features@.take(it.history@.len() as int).to_set(),
    {
        proof {
            let n = it.history@.len() as int;
            assert(features@.take(n + 1) =~= features@.take(n).push(features@[n]));
            features@.take(n).lemma_push_to_set_commute(features@[n]);
        }
        out.insert(f.clone());
    }
    proof { assert(features@.take(features@.len() as int) =~= features@); }
    out
}

} // verus!

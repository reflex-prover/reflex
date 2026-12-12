//! [DL1] Port of delta-rs `crates/core/src/kernel/transaction/conflict_checker.rs` (lines 1-741) at the pin of third_party/delta-rs.lock.
//! Edits are marked `[port, T..]` and registered in docs/ghost-log/delta-rs/port-audit.md.

//! Helper module to check if a transaction can be committed in case of conflicting commits.
use std::collections::HashSet;

use crate::ports::deltars::shims::delta_kernel::table_features::TableFeature; // [port, T9-import]
use crate::ports::deltars::shims::delta_kernel::table_properties::IsolationLevel; // [port, T9-import]

use super::CommitInfo;
use crate::ports::deltars::DeltaTableError; // [port, T9-import]
#[cfg(all())] // [port, DT0] feature "datafusion" on
use crate::ports::deltars::delta_datafusion::DataFusionMixins; // [port, T9-import]
use crate::ports::deltars::errors::DeltaResult; // [port, T9-import]
use crate::ports::deltars::kernel::{ // [port, T9-import]
    Action, Add, ConflictReadSet, Metadata, Protocol, ProtocolExt as _, Remove, Transaction,
    Version,
};
use crate::ports::deltars::logstore::{LogStoreHandle as LogStore, get_actions}; // [port, T9-import, T4]
use crate::ports::deltars::protocol::DeltaOperation; // [port, T9-import]
use crate::ports::deltars::table::config::TablePropertiesExt as _; // [port, T9-import]

#[cfg(all())] // [port, DT0] feature "datafusion" on
use super::state::AddContainer;
#[cfg(all())] // [port, DT0] feature "datafusion" on
use crate::ports::deltars::shims::datafusion::logical_expr::Expr; // [port, T9-import]
use crate::ports::deltars::shims::itertools::Either; // [port, T9-import]
use crate::ports::deltars::shims::DynError; // [port, DT1]
use crate::ports::deltars::shims::cfg_if; // [port, T1]
use vstd::prelude::*; // [port]
use crate::ports::deltars::coupling::views::*; // [port, diff-2]
use crate::ports::deltars::kernel::snapshot::{crs_protocol, crs_h}; // [port, diff-2]
use crate::ports::deltars::coupling::history::{decode, blind_of, first_commit_info, table_files, table_proto, table_props}; // [port, diff-2]
use crate::ports::deltars::table::config::tp_iso; // [port, diff-2]
use crate::ports::deltars::delta_datafusion::{matching_files, parse_expr}; // [port, diff-2]
use crate::ports::deltars::shims::delta_kernel::actions::{fset, proto_le}; // [port, diff-2]

verus! { // [port, T8] the module is inside `verus!`; Display impls after it

broadcast use {
    crate::ports::deltars::shims::axiom_string_obeys_key_model,
    crate::ports::deltars::shims::delta_kernel::table_features::axiom_table_feature_obeys_key_model, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs // [port, diff-2]

/// Exceptions raised during commit conflict resolution
#[derive(Debug)] // [port, T8] `thiserror::Error`: Display below, after `verus!`
pub enum CommitConflictError {
    /// This exception occurs when a concurrent operation adds files in the same partition
    /// (or anywhere in an un-partitioned table) that your operation reads. The file additions
    /// can be caused by INSERT, DELETE, UPDATE, or MERGE operations.
    ConcurrentAppend,

    /// This exception occurs when a concurrent operation deleted a file that your operation read.
    /// Common causes are a DELETE, UPDATE, or MERGE operation that rewrites files.
    ConcurrentDeleteRead,

    /// This exception occurs when a concurrent operation deleted a file that your operation also deletes.
    /// This could be caused by two concurrent compaction operations rewriting the same files.
    ConcurrentDeleteDelete,

    /// This exception occurs when a concurrent transaction updates the metadata of a Delta table.
    /// Common causes are ALTER TABLE operations or writes to your Delta table that update the schema of the table.
    MetadataChanged,

    /// If a streaming query using the same checkpoint location is started multiple times concurrently
    /// and tries to write to the Delta table at the same time. You should never have two streaming
    /// queries use the same checkpoint location and run at the same time.
    ConcurrentTransaction,

    /// This exception can occur in the following cases:
    /// - When your Delta table is upgraded to a new version. For future operations to succeed
    ///   you may need to upgrade your Delta Lake version.
    /// - When multiple writers are creating or replacing a table at the same time.
    /// - When multiple writers are writing to an empty path at the same time.
    ProtocolChanged(String),

    /// Error returned when the table requires an unsupported writer version
    UnsupportedWriterVersion(i32),

    /// Error returned when the table requires an unsupported writer version
    UnsupportedReaderVersion(i32),

    /// Error returned when the snapshot has missing or corrupted data
    CorruptedState {
        /// Source error
        source: DynError, // [port, DT1]
    },

    /// Error returned when evaluating predicate
    Predicate {
        /// Source error
        source: DynError, // [port, DT1]
    },

    /// Error returned when no metadata was found in the DeltaTable.
    NoMetadata,
}

/// A struct representing different attributes of current transaction needed for conflict detection.
#[allow(unused)]
pub(crate) struct TransactionInfo<'a> {
    txn_id: String,
    /// partition predicates by which files have been queried by the transaction
    ///
    /// If any new data files or removed data files match this predicate, the
    /// transaction should fail.
    #[cfg(any())] // [port, DT0] feature "datafusion" on
    read_predicates: Option<String>,
    /// partition predicates by which files have been queried by the transaction
    #[cfg(all())] // [port, DT0] feature "datafusion" on
    read_predicates: Option<Expr>,
    /// appIds that have been seen by the transaction
    read_app_ids: HashSet<String>,
    /// delta log actions that the transaction wants to commit
    actions: &'a [Action],
    /// read [`DeltaTableState`] used for the transaction
    read_snapshot: ConflictReadSet<'a>,
    /// Whether the transaction tainted the whole table
    read_whole_table: bool,
    /// Files read by the transaction, if known. Otherwise derived from `read_predicates`
    read_files: Option<&'a [Add]>,
}

impl<'a> TransactionInfo<'a> {
    #[cfg(all())] // [port, DT0] feature "datafusion" on
    pub(crate) fn try_new( // [port, diff-2] (`pub(crate)`: the struct is)
        read_snapshot: ConflictReadSet<'a>,
        read_predicates: Option<String>,
        actions: &'a [Action],
        read_whole_table: bool,
    ) -> (r: DeltaResult<Self>) // [port, diff-2]
        ensures
            r matches Ok(ti) ==> ti.actions_spec() == actions@ && ti.whole_spec() == read_whole_table
                && ti.pred_spec() == (match read_predicates { Some(p) => Some(parse_expr(p)), None => None })
                && ti.app_ids_spec() == app_ids_of(actions@).to_set()
                && ti.crs_h_spec() == crs_h(&read_snapshot)
                && ti.rf_spec() is None,
    {
        use crate::ports::deltars::shims::datafusion::prelude::SessionContext; // [port, T9-import]

        let session = SessionContext::new();
        let log_data = read_snapshot.log_data();
        let read_predicates = match read_predicates { // [port, T3] `.map(..).transpose()?`
            Some(pred) => Some(log_data.parse_predicate_expression(pred, &session.state())?),
            None => None,
        };

        // read_app_ids is computed from `actions` inside Self::new; no need to duplicate it here.
        Ok(Self::new(
            read_snapshot,
            read_predicates,
            actions,
            read_whole_table,
        ))
    }

    #[cfg(all())] // [port, DT0] feature "datafusion" on
    pub(crate) fn new( // [port, diff-2] (`pub(crate)`: the struct is)
        read_snapshot: ConflictReadSet<'a>,
        read_predicates: Option<Expr>,
        actions: &'a [Action],
        read_whole_table: bool,
    ) -> (r: Self) // [port, diff-2]
        ensures
            r.actions_spec() == actions@ && r.whole_spec() == read_whole_table && r.pred_spec() == read_predicates
                && r.app_ids_spec() == app_ids_of(actions@).to_set()
                && r.crs_h_spec() == crs_h(&read_snapshot)
                && r.rf_spec() is None,
    {
        let mut read_app_ids = HashSet::<String>::new();
        for action in it: actions.iter() // [port, diff-2] `it:`
            invariant
                it.history@.len() <= actions@.len(),
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == actions@[k],
                read_app_ids@ == app_ids_of(actions@.take(it.history@.len() as int)).to_set(),
        {
            proof {
                lemma_take_step(actions@, it.history@.len() as int);
                app_ids_of(actions@.take(it.history@.len() as int)).lemma_push_to_set_commute(actions@[it.history@.len() as int]->Txn_0.app_id);
            }
            if let Action::Txn(Transaction { app_id, .. }) = action {
                read_app_ids.insert(app_id.clone());
            }
        }
        proof { assert(actions@.take(actions@.len() as int) =~= actions@); }
        Self {
            txn_id: "".into(),
            read_predicates,
            read_app_ids,
            actions,
            read_snapshot,
            read_whole_table,
            read_files: None,
        }
    }

    #[cfg(any())] // [port, DT0] feature "datafusion" on
    pub fn try_new(
        read_snapshot: ConflictReadSet<'a>,
        read_predicates: Option<String>,
        actions: &'a Vec<Action>,
        read_whole_table: bool,
    ) -> DeltaResult<Self> {
        let mut read_app_ids = HashSet::<String>::new();
        for action in actions.iter() {
            if let Action::Txn(Transaction { app_id, .. }) = action {
                read_app_ids.insert(app_id.clone());
            }
        }
        Ok(Self {
            txn_id: "".into(),
            read_predicates,
            read_app_ids,
            actions,
            read_snapshot,
            read_whole_table,
            read_files: None,
        })
    }

    /// Set the files read by the transaction
    pub(crate) fn with_read_files(mut self, read_files: Option<&'a [Add]>) -> (r: Self) // [port, diff-2] (`pub(crate)`: the struct is)
        ensures
            r.actions_spec() == self.actions_spec() && r.whole_spec() == self.whole_spec() && r.pred_spec() == self.pred_spec()
                && r.app_ids_spec() == self.app_ids_spec() && r.crs_h_spec() == self.crs_h_spec()
                && r.rf_spec() == (match read_files { Some(x) => Some(x@), None => None }),
    {
        self.read_files = read_files;
        self
    }

    /// Whether the transaction changed the tables metadatas
    pub(crate) closed spec fn actions_spec(&self) -> Seq<Action> { // [port, diff-2]
        self.actions@
    }

    #[cfg(all())] // [port, DT0] feature "datafusion" on
    pub(crate) closed spec fn pred_spec(&self) -> Option<Expr> { // [port, diff-2]
        self.read_predicates
    }

    pub(crate) closed spec fn app_ids_spec(&self) -> Set<String> { // [port, diff-2]
        self.read_app_ids@
    }

    pub(crate) closed spec fn crs_h_spec(&self) -> Seq<crate::ports::deltars::shims::bytes::Bytes> { // [port, diff-2]
        crs_h(&self.read_snapshot)
    }

    pub(crate) closed spec fn rf_spec(&self) -> Option<Seq<Add>> { // [port, diff-2]
        match self.read_files {
            Some(rf) => Some(rf@),
            None => None,
        }
    }

    /// [port, diff-2] The files `read_files` returns, by the fields.
    #[cfg(all())] // [port, DT0] feature "datafusion" on
    pub(crate) proof fn lemma_read_files_spec(&self)
        ensures
            self.read_files_spec() == (match self.rf_spec() {
                Some(rf) => rf,
                None => match self.pred_spec() {
                    Some(p) => matching_files(table_files(self.crs_h_spec()), seq![p]),
                    None => table_files(self.crs_h_spec()),
                },
            }),
    {
    }

    pub(crate) fn metadata_changed(&self) -> (r: bool) // [port, diff-2] (`pub(crate)`: the struct is)
        ensures
            r <==> exists|k: int| 0 <= k < self.actions_spec().len() && #[trigger] self.actions_spec()[k] is Metadata,
    {
        let mut changed = false; // [port, T3] `.iter().any(|a| matches!(a, Action::Metadata(_)))`
        for a in it: self.actions.iter() // [port, diff-2] `it:`
            invariant
                it.history@.len() <= self.actions@.len(),
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == self.actions@[k],
                changed <==> exists|k: int| 0 <= k < it.history@.len() && #[trigger] self.actions@[k] is Metadata,
        {
            if matches!(a, Action::Metadata(_)) {
                changed = true;
            }
        }
        changed
    }

    #[cfg(all())] // [port, DT0] feature "datafusion" on
    /// Files read by the transaction
    pub(crate) closed spec fn read_files_spec(&self) -> Seq<Add> { // [port, diff-2] what `read_files` returns
        match self.read_files {
            Some(rf) => rf@,
            None => match self.read_predicates {
                Some(p) => crate::ports::deltars::delta_datafusion::matching_files(
                    crate::ports::deltars::kernel::snapshot::crs_files(&self.read_snapshot),
                    seq![p],
                ),
                None => crate::ports::deltars::kernel::snapshot::crs_files(&self.read_snapshot),
            },
        }
    }

    pub(crate) fn read_files(&self) -> (r: Result<Vec<Add>, CommitConflictError>) // [port, T4] `impl Iterator`; [port, diff-2] (`pub(crate)`: the struct is)
        ensures
            r matches Ok(v) ==> v@ == self.read_files_spec(),
    {
        use crate::ports::deltars::delta_datafusion::files_matching_predicate; // [port, T9-import]

        if let Some(read_files) = self.read_files {
            Ok(read_files.to_vec()) // [port, T4] `Either::Left(read_files.iter().cloned())`
        } else if let Some(predicate) = &self.read_predicates {
            Ok( // [port, T4] `Either::Right(Either::Left(`
                match files_matching_predicate( // [port, T3] `.map_err(..)?`
                    self.read_snapshot.log_data(),
                    std::slice::from_ref(predicate),
                ) {
                    Ok(files) => files,
                    Err(err) => return Err(CommitConflictError::Predicate {
                    source: DynError::new(err), // [port, DT1]
                }),
                },
            )
        } else {
            Ok( // [port, T4] `Either::Right(Either::Right(`
                self.read_snapshot
                    .log_data()
                    .file_adds(), // [port, T11] `.into_iter().map(|f| f.to_add())`
            )
        }
    }

    #[cfg(any())] // [port, DT0] feature "datafusion" on
    /// Files read by the transaction
    pub fn read_files(&self) -> Result<impl Iterator<Item = Add> + '_, CommitConflictError> {
        if let Some(read_files) = self.read_files {
            Ok(Either::Left(read_files.iter().cloned()))
        } else {
            Ok(Either::Right(
                self.read_snapshot
                    .log_data()
                    .into_iter()
                    .map(|f| f.to_add()),
            ))
        }
    }

    pub(crate) closed spec fn whole_spec(&self) -> bool { // [port, diff-2]
        self.read_whole_table
    }

    /// Whether the whole table was read during the transaction
    pub(crate) fn read_whole_table(&self) -> (r: bool) // [port, diff-2] (`pub(crate)`: the struct is)
        ensures
            r == self.whole_spec(),
    {
        self.read_whole_table
    }
}

/// Summary of the Winning commit against which we want to check the conflict
#[derive(Debug)]
pub(crate) struct WinningCommitSummary {
    pub actions: Vec<Action>,
    pub commit_info: Option<CommitInfo>,
}

impl WinningCommitSummary {
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, diff-2]
    pub(crate) async fn try_new( // [port, diff-2] (`pub(crate)`: the struct is)
        log_store: &LogStore, // [port, T4] `&dyn LogStore`
        read_version: Version,
        winning_commit_version: Version,
        sv: &mut crate::ports::deltars::coupling::store::StoreView, // [port, diff-2]
    ) -> (r: DeltaResult<Self>) // [port, diff-2]
        requires
            winning_commit_version == read_version + 1, // [port, diff-2] the caller's (the commit loop's) obligation
        ensures
            crate::ports::deltars::coupling::store::grows_except(*old(sv), *final(sv), None),
            crate::ports::deltars::coupling::store::rx_grows(*old(sv), *final(sv)), // [DL8] the read's answer crossed the receive record
            r matches Err(e) ==> !crate::ports::deltars::errors::definitive(e),
            r matches Ok(s) ==> winning_commit_version < final(sv).h@@.len()
                && s.actions@ == decode(final(sv).h@@[winning_commit_version as int])
                && s.blind_spec() == blind_of(s.actions@),
    {
        // NOTE using assert, since a wrong version would right now mean a bug in our code.
        assert!(winning_commit_version == read_version + 1); // [port, T9] `assert_eq!(..)`: same panic, Verus has no `assert_eq!`

        let commit_log_bytes = log_store.read_commit_entry(winning_commit_version, sv).await?; // [port, diff-2] `sv`
        match commit_log_bytes {
            Some(bytes) => {
                let actions = get_actions(winning_commit_version, &bytes)?; // ← ADD ? HERE
                let mut commit_info = None; // [port, T3] `.iter().find(..).map(..)`: the first CommitInfo
                for action in it: actions.iter() // [port, diff-2] `it:`
                    invariant
                        it.history@.len() <= actions@.len(),
                        forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == actions@[k],
                        commit_info == first_commit_info(actions@.take(it.history@.len() as int)),
                {
                    proof { lemma_take_step(actions@, it.history@.len() as int); }
                    if commit_info.is_none() {
                        if let Action::CommitInfo(info) = action {
                            commit_info = Some(info.clone());
                        }
                    }
                }

                proof { assert(actions@.take(actions@.len() as int) =~= actions@); }
                Ok(Self {
                    actions,
                    commit_info,
                })
            }
            None => Err(DeltaTableError::InvalidVersion(winning_commit_version)),
        }
    }

    pub(crate) fn metadata_updates(&self) -> (out: Vec<Metadata>) // [port, diff-2]
        ensures
            out@ == metadatas_of(self.actions@),
    {
        let mut out = Vec::new(); // [port, T3] `.iter().cloned().filter_map(..).collect()`
        for action in it: self.actions.iter() // [port, diff-2] `it:`
            invariant
                it.history@.len() <= self.actions@.len(),
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == self.actions@[k],
                out@ == metadatas_of(self.actions@.take(it.history@.len() as int)),
        {
            proof { lemma_take_step(self.actions@, it.history@.len() as int); }
            if let Action::Metadata(metadata) = action {
                out.push(metadata.clone());
            }
        }
        proof { assert(self.actions@.take(self.actions@.len() as int) =~= self.actions@); }
        out
    }

    pub(crate) fn app_level_transactions(&self) -> (out: HashSet<String>) // [port, diff-2]
        ensures
            out@ == app_ids_of(self.actions@).to_set(),
    {
        let mut out = HashSet::new(); // [port, T3] `.iter().cloned().filter_map(..).collect()`
        for action in it: self.actions.iter() // [port, diff-2] `it:`
            invariant
                it.history@.len() <= self.actions@.len(),
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == self.actions@[k],
                out@ == app_ids_of(self.actions@.take(it.history@.len() as int)).to_set(),
        {
            proof {
                lemma_take_step(self.actions@, it.history@.len() as int);
                app_ids_of(self.actions@.take(it.history@.len() as int)).lemma_push_to_set_commute(self.actions@[it.history@.len() as int]->Txn_0.app_id);
            }
            if let Action::Txn(txn) = action {
                out.insert(txn.app_id.clone());
            }
        }
        proof { assert(self.actions@.take(self.actions@.len() as int) =~= self.actions@); }
        out
    }

    pub(crate) fn protocol(&self) -> (out: Vec<Protocol>) // [port, diff-2]
        ensures
            out@ == protocols_of(self.actions@),
    {
        let mut out = Vec::new(); // [port, T3] `.iter().cloned().filter_map(..).collect()`
        for action in it: self.actions.iter() // [port, diff-2] `it:`
            invariant
                it.history@.len() <= self.actions@.len(),
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == self.actions@[k],
                out@ == protocols_of(self.actions@.take(it.history@.len() as int)),
        {
            proof { lemma_take_step(self.actions@, it.history@.len() as int); }
            if let Action::Protocol(protocol) = action {
                out.push(protocol.clone());
            }
        }
        proof { assert(self.actions@.take(self.actions@.len() as int) =~= self.actions@); }
        out
    }

    pub(crate) fn removed_files(&self) -> (out: Vec<Remove>) // [port, diff-2]
        ensures
            out@ == removes_of(self.actions@),
    {
        let mut out = Vec::new(); // [port, T3] `.iter().cloned().filter_map(..).collect()`
        for action in it: self.actions.iter() // [port, diff-2] `it:`
            invariant
                it.history@.len() <= self.actions@.len(),
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == self.actions@[k],
                out@ == removes_of(self.actions@.take(it.history@.len() as int)),
        {
            proof { lemma_take_step(self.actions@, it.history@.len() as int); }
            if let Action::Remove(remove) = action {
                out.push(remove.clone());
            }
        }
        proof { assert(self.actions@.take(self.actions@.len() as int) =~= self.actions@); }
        out
    }

    pub(crate) fn added_files(&self) -> (out: Vec<Add>) // [port, diff-2]
        ensures
            out@ == adds_of(self.actions@),
    {
        let mut out = Vec::new(); // [port, T3] `.iter().cloned().filter_map(..).collect()`
        for action in it: self.actions.iter() // [port, diff-2] `it:`
            invariant
                it.history@.len() <= self.actions@.len(),
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == self.actions@[k],
                out@ == adds_of(self.actions@.take(it.history@.len() as int)),
        {
            proof { lemma_take_step(self.actions@, it.history@.len() as int); }
            if let Action::Add(add) = action {
                out.push(add.clone());
            }
        }
        proof { assert(self.actions@.take(self.actions@.len() as int) =~= self.actions@); }
        out
    }

    pub(crate) fn blind_append_added_files(&self) -> (out: Vec<Add>) // [port, diff-2]
        ensures
            out@ == (if self.blind_spec() { adds_of(self.actions@) } else { Seq::empty() }),
    {
        if self.is_blind_append().unwrap_or(false) {
            self.added_files()
        } else {
            vec![]
        }
    }

    pub(crate) fn changed_data_added_files(&self) -> (out: Vec<Add>) // [port, diff-2]
        ensures
            out@ == (if self.blind_spec() { Seq::empty() } else { adds_of(self.actions@) }),
    {
        if self.is_blind_append().unwrap_or(false) {
            vec![]
        } else {
            self.added_files()
        }
    }

    /// [port, diff-2] `commitInfo.isBlindAppend` is set and true.
    pub(crate) open spec fn blind_spec(&self) -> bool {
        self.commit_info matches Some(c) && c.is_blind_append == Some(true)
    }

    pub(crate) fn is_blind_append(&self) -> (r: Option<bool>) // [port, diff-2]
        ensures
            (r matches Some(b) && b) == self.blind_spec(),
    {
        match &self.commit_info { // [port, T3] `.as_ref().map(..)`
            Some(opt) => Some(opt.is_blind_append.unwrap_or(false)),
            None => None,
        }
    }
}

/// Checks if a failed commit may be committed after a conflicting winning commit
pub(crate) struct ConflictChecker<'a> {
    /// transaction information for current transaction at start of check
    txn_info: TransactionInfo<'a>,
    /// Summary of the transaction, that has been committed ahead of the current transaction
    winning_commit_summary: WinningCommitSummary,
    /// Isolation level for the current transaction
    isolation_level: IsolationLevel,
}

impl<'a> ConflictChecker<'a> {
    pub(crate) fn new( // [port, diff-2] (`pub(crate)`: the struct is)
        transaction_info: TransactionInfo<'a>,
        winning_commit_summary: WinningCommitSummary,
        operation: Option<&DeltaOperation>,
    ) -> (r: ConflictChecker<'a>) // [port, diff-2]
        ensures
            r.check_in() == (crate::ports::deltars::coupling::checker::CheckIn {
                w: winning_commit_summary.actions@,
                blind: winning_commit_summary.blind_spec(),
                t: transaction_info.actions_spec(),
                whole: transaction_info.whole_spec(),
                pred: transaction_info.pred_spec(),
                reads: transaction_info.read_files_spec(),
                app_ids: transaction_info.app_ids_spec(),
                iso: r.check_in().iso,
                proto: table_proto(transaction_info.crs_h_spec()),
            }),
            // the downgrade to snapshot isolation fires only for an empty winning commit
            r.check_in().iso == tp_iso(table_props(transaction_info.crs_h_spec())) || winning_commit_summary.actions@.len() == 0,
    {
        let downgraded = match operation { // [port, T3] `operation.and_then(|op| ..)`
            Some(op) => {
                if can_downgrade_to_snapshot_isolation(
                    &winning_commit_summary.actions,
                    op,
                    &transaction_info
                        .read_snapshot
                        .log_data()
                        .table_properties()
                        .isolation_level(),
                ) {
                    Some(IsolationLevel::SnapshotIsolation)
                } else {
                    None
                }
            }
            None => None,
        };
        let isolation_level = match downgraded { // [port, T3] `.unwrap_or_else(|| ..)`
            Some(level) => level,
            None => {
                transaction_info
                    .read_snapshot
                    .log_data()
                    .table_properties()
                    .isolation_level()
            }
        };

        Self {
            txn_info: transaction_info,
            winning_commit_summary,
            isolation_level,
        }
    }

    /// This function checks conflict of the `initial_current_transaction_info` against the
    /// `winning_commit_version` and returns an updated [`TransactionInfo`] that represents
    /// the transaction as if it had started while reading the `winning_commit_version`.
    /// [port, diff-2] The check's inputs as data (coupling/checker.rs).
    pub(crate) closed spec fn check_in(&self) -> crate::ports::deltars::coupling::checker::CheckIn {
        crate::ports::deltars::coupling::checker::CheckIn {
            w: self.winning_commit_summary.actions@,
            blind: self.winning_commit_summary.blind_spec(),
            t: self.txn_info.actions_spec(),
            whole: self.txn_info.whole_spec(),
            pred: self.txn_info.read_predicates,
            reads: self.txn_info.read_files_spec(),
            app_ids: self.txn_info.read_app_ids@,
            iso: self.isolation_level,
            proto: crs_protocol(&self.txn_info.read_snapshot),
        }
    }

    /// [port, diff-2] The six checks' facts, as each check states them.
    pub(crate) closed spec fn checks_ok(&self) -> bool {
        let w = self.winning_commit_summary.actions@;
        let t = self.txn_info.actions_spec();
        let ps = protocols_of(w);
        let added = added_to_check_spec(self.isolation_level, t, &self.winning_commit_summary);
        &&& forall|i: int| 0 <= i < ps.len() ==> proto_le(#[trigger] ps[i], crs_protocol(&self.txn_info.read_snapshot))
        &&& (ps.len() > 0 ==> forall|k: int| 0 <= k < t.len() ==> !(#[trigger] t[k] is Protocol))
        &&& metadatas_of(w).len() == 0
        &&& (self.txn_info.whole_spec() ==> added.len() == 0)
        &&& (self.txn_info.read_predicates matches Some(p) ==> (!self.txn_info.whole_spec() ==>
                forall|i: int| 0 <= i < added.len() ==> !crate::ports::deltars::delta_datafusion::expr_matches(p, #[trigger] added[i])))
        &&& forall|j: int| #![trigger w[j]] 0 <= j < w.len() ==> match w[j] {
                Action::Remove(b) => b.data_change ==> !self.txn_info.whole_spec() && !reads_path(self.txn_info.read_files_spec(), b.path),
                _ => true,
            }
        &&& forall|i: int, j: int| #![trigger t[i], w[j]] 0 <= i < t.len() && 0 <= j < w.len() ==> !(
                t[i] matches Action::Remove(a) && is_remove_of(w[j], a.path))
        &&& forall|j: int| #![trigger w[j]] 0 <= j < w.len() ==> !(w[j] matches Action::Txn(x) && self.txn_info.read_app_ids@.contains(x.app_id))
    }

    /// [port, diff-2] What a passing `check_conflicts` establishes: `facts` with every Remove counted (D3's fix; at the
    /// pin, only Removes with `dataChange = true`).
    pub(crate) open spec fn facts_ok(&self) -> bool {
        crate::ports::deltars::coupling::checker::facts(self.check_in(), true)
    }

    /// [port, diff-2] The checks' statements are `facts(.., true)` of the check's inputs.
    pub(crate) proof fn lemma_checks_are_facts(&self)
        requires
            self.checks_ok(),
        ensures
            self.facts_ok(),
    {
        use crate::ports::deltars::coupling::checker::{facts, counted_remove_of, has_protocol, has_metadata, added_spec};
        let c = self.check_in();
        let w = c.w;
        let t = c.t;
        assert(added_spec(c) == added_to_check_spec(self.isolation_level, t, &self.winning_commit_summary));
        if protocols_of(w).len() > 0 {
            assert(!has_protocol(t));
        }
        assert forall|j: int, x: String| 0 <= j < w.len() && #[trigger] is_dc_remove_of(w[j], x)
            implies !c.whole && !reads_path(c.reads, x) by {
            match w[j] {
                Action::Remove(b) => {},
                _ => {},
            }
        }
        assert forall|i: int, j: int| 0 <= i < t.len() && 0 <= j < w.len() implies !(
            #[trigger] t[i] matches Action::Remove(a) && counted_remove_of(#[trigger] w[j], a.path, true)) by {
            if let Action::Remove(a) = t[i] {
                assert(!is_remove_of(w[j], a.path));
            }
        }
    }

    pub(crate) fn check_conflicts(&self) -> (r: Result<(), CommitConflictError>) // [port, diff-2] (`pub(crate)`: the struct is)
        ensures
            r is Ok ==> self.facts_ok(),
    {
        self.check_protocol_compatibility()?;
        self.check_no_metadata_updates()?;
        self.check_for_added_files_that_should_have_been_read_by_current_txn()?;
        self.check_for_deleted_files_against_current_txn_read_files()?;
        self.check_for_deleted_files_against_current_txn_deleted_files()?;
        self.check_for_updated_application_transaction_ids_that_current_txn_depends_on()?;
        proof { self.lemma_checks_are_facts(); } // [port, diff-2]
        Ok(())
    }

    /// Asserts that the client is up to date with the protocol and is allowed
    /// to read and write against the protocol set by the committed transaction.
    fn check_protocol_compatibility(&self) -> (r: Result<(), CommitConflictError>) // [port, diff-2]
        ensures
            r is Ok ==> {
                let ps = protocols_of(self.winning_commit_summary.actions@);
                &&& forall|i: int| 0 <= i < ps.len() ==> proto_le(#[trigger] ps[i], crs_protocol(&self.txn_info.read_snapshot))
                &&& (ps.len() > 0 ==> forall|k: int| 0 <= k < self.txn_info.actions_spec().len() ==> !(#[trigger] self.txn_info.actions_spec()[k] is Protocol))
            },
    {
        for p in it: self.winning_commit_summary.protocol() // [port, diff-2] `it:`
            invariant
                it.history@.len() <= protocols_of(self.winning_commit_summary.actions@).len(),
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == protocols_of(self.winning_commit_summary.actions@)[k],
                forall|k: int| 0 <= k < it.history@.len() ==> proto_le(#[trigger] protocols_of(self.winning_commit_summary.actions@)[k], crs_protocol(&self.txn_info.read_snapshot)),
        {
            let (win_read, curr_read) = (
                p.min_reader_version(),
                self.txn_info
                    .read_snapshot
                    .log_data()
                    .protocol()
                    .min_reader_version(),
            );
            let (win_write, curr_write) = (
                p.min_writer_version(),
                self.txn_info
                    .read_snapshot
                    .log_data()
                    .protocol()
                    .min_writer_version(),
            );
            // curr_read < win_read: our reader capability is below the new minimum — can't read this format.
            // curr_write < win_write: our writer capability is below the new minimum — can't safely write.
            if curr_read < win_read || curr_write < win_write {
                return Err(CommitConflictError::ProtocolChanged(fmt_versions( // [port, T8] `format!`
                    win_read, win_write, curr_read, curr_write
                )));
            };

            // A table feature can be enabled without moving the protocol versions, in which
            // case the comparison above sees nothing. Enabling one still changes what a valid
            // commit looks like, and the requirement may live outside the Metadata action that
            // `check_no_metadata_updates` guards: clustering, for example, carries its
            // per-column statistics requirement in a DomainMetadata action. Our transaction was
            // built without knowing about the feature, so treat it as a protocol change.
            let curr_reader_features = self
                .txn_info
                .read_snapshot
                .log_data()
                .protocol()
                .reader_features_set();
            let curr_writer_features = self
                .txn_info
                .read_snapshot
                .log_data()
                .protocol()
                .writer_features_set();
            let added_reader =
                newly_enabled_features(&p.reader_features_set(), &curr_reader_features);
            let added_writer =
                newly_enabled_features(&p.writer_features_set(), &curr_writer_features);
            if !added_reader.is_empty() || !added_writer.is_empty() {
                return Err(CommitConflictError::ProtocolChanged(fmt_features( // [port, T8] `format!`
                    &added_reader,
                    &added_writer
                )));
            };
        }
        let mut txn_sets_protocol = false; // [port, T3] `.iter().any(|a| matches!(a, Action::Protocol(_)))`
        for a in it: self.txn_info.actions.iter() // [port, diff-2] `it:`
            invariant
                it.history@.len() <= self.txn_info.actions@.len(),
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == self.txn_info.actions@[k],
                txn_sets_protocol <==> exists|k: int| 0 <= k < it.history@.len() && #[trigger] self.txn_info.actions@[k] is Protocol,
        {
            if matches!(a, Action::Protocol(_)) {
                txn_sets_protocol = true;
            }
        }
        if !self.winning_commit_summary.protocol().is_empty()
            && txn_sets_protocol
        {
            return Err(CommitConflictError::ProtocolChanged(
                String::from("protocol changed"), // [port, T9] `"protocol changed".into()`
            ));
        };
        Ok(())
    }

    /// Check if the committed transaction has changed metadata.
    fn check_no_metadata_updates(&self) -> (r: Result<(), CommitConflictError>) // [port, diff-2]
        ensures
            r is Ok <==> metadatas_of(self.winning_commit_summary.actions@).len() == 0,
    {
        // Fail if the metadata is different than what the txn read.
        if !self.winning_commit_summary.metadata_updates().is_empty() {
            Err(CommitConflictError::MetadataChanged)
        } else {
            Ok(())
        }
    }

    /// Check if the new files added by the already committed transactions
    /// should have been read by the current transaction.
    fn check_for_added_files_that_should_have_been_read_by_current_txn(
        &self,
    ) -> (r: Result<(), CommitConflictError>) // [port, diff-2]
        ensures
            r is Ok ==> {
                let added = added_to_check_spec(self.isolation_level, self.txn_info.actions_spec(), &self.winning_commit_summary);
                &&& (self.txn_info.whole_spec() ==> added.len() == 0)
                &&& (self.txn_info.read_predicates matches Some(p) ==> (!self.txn_info.whole_spec() ==>
                    forall|i: int| 0 <= i < added.len() ==> !crate::ports::deltars::delta_datafusion::expr_matches(p, #[trigger] added[i])))
            },
    {
        // Skip check, if the operation can be downgraded to snapshot isolation
        if matches!(self.isolation_level, IsolationLevel::SnapshotIsolation) {
            return Ok(());
        }

        // Fail if new files have been added that the txn should have read.
        let added_files_to_check = match self.isolation_level {
            IsolationLevel::WriteSerializable if !self.txn_info.metadata_changed() => {
                // don't conflict with blind appends
                self.winning_commit_summary.changed_data_added_files()
            }
            IsolationLevel::Serializable | IsolationLevel::WriteSerializable => {
                let mut files = self.winning_commit_summary.changed_data_added_files();
                let blind = self.winning_commit_summary.blind_append_added_files(); // [port, T3] `files.extend(..)`
                let ghost files0 = files@; // [port, diff-2]
                for f in it: blind.iter() // [port, diff-2] `it:`
                    invariant
                        it.history@.len() <= blind@.len(),
                        forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == blind@[k],
                        files@ == files0 + blind@.take(it.history@.len() as int),
                {
                    proof { assert(blind@.take(it.history@.len() as int + 1) =~= blind@.take(it.history@.len() as int).push(blind@[it.history@.len() as int])); }
                    files.push(f.clone());
                }
                proof {
                    assert(blind@.take(blind@.len() as int) =~= blind@);
                    assert(files@ =~= adds_of(self.winning_commit_summary.actions@));
                }
                files
            }
            IsolationLevel::SnapshotIsolation => vec![],
        };

        // Here we need to check if the current transaction would have read the
        // added files. for this we need to be able to evaluate predicates. Err on the safe side is
        // to assume all files match
        cfg_if::cfg_if! {
            if #[cfg(all())] { // [port, DT0] feature "datafusion" on
                let added_files_matching_predicates = if let (Some(predicate), false) = (
                    &self.txn_info.read_predicates,
                    self.txn_info.read_whole_table(),
                ) {
                    let read_snapshot = self.txn_info.read_snapshot.log_data();
                    let arrow_schema = read_snapshot.read_schema();
                    let partition_columns = self
                        .txn_info
                        .read_snapshot
                        .log_data()
                        .metadata()
                        .partition_columns()
                        .to_vec();
                    match AddContainer::new(&added_files_to_check, &partition_columns, arrow_schema)
                        .predicate_matches(predicate.clone())
                    { // [port, T3] `.map_err(..)?.cloned().collect()`
                        Ok(matched) => cloned_adds(&matched),
                        Err(err) => return Err(CommitConflictError::Predicate {
                            source: DynError::new(err), // [port, DT1]
                        }),
                    }
                } else if self.txn_info.read_whole_table() {
                    added_files_to_check
                } else {
                    vec![]
                };
            } else {
                let added_files_matching_predicates = if self.txn_info.read_whole_table()
                {
                    added_files_to_check
                } else {
                    vec![]
                };
            }
        }

        if !added_files_matching_predicates.is_empty() {
            Err(CommitConflictError::ConcurrentAppend)
        } else {
            Ok(())
        }
    }

    /// Check if [Remove] actions added by already committed transactions
    /// conflicts with files read by the current transaction.
    fn check_for_deleted_files_against_current_txn_read_files(
        &self,
    ) -> (r: Result<(), CommitConflictError>) // [port, diff-2]
        ensures
            r is Ok ==> forall|j: int| #![trigger self.winning_commit_summary.actions@[j]]
                0 <= j < self.winning_commit_summary.actions@.len() ==> match self.winning_commit_summary.actions@[j] {
                    Action::Remove(b) => b.data_change ==> !self.txn_info.whole_spec() && !reads_path(self.txn_info.read_files_spec(), b.path),
                    _ => true,
                },
    {
        // Fail if files have been deleted that the txn read.
        let mut read_file_path: HashSet<String> = HashSet::new(); // [port, T3] `.read_files()?.map(..).collect()`
        let mut read_files = self.txn_info.read_files()?; // [port, P1] `mut`
        let ghost all = read_files@;
        // [port, P1] the original streams the read files (`impl Iterator`) and clones each path; the port's `Vec` (T4)
        // holds them all, so it is drained and each path moved into the set (docs/ghost-log/delta-rs/perf.md §5)
        while read_files.len() > 0
            invariant
                read_files@.len() <= all.len(),
                forall|k: int| 0 <= k < read_files@.len() ==> #[trigger] read_files@[k] == all[k],
                forall|x: String| #[trigger] read_file_path@.contains(x) <==> exists|k: int| read_files@.len() <= k < all.len() && #[trigger] all[k].path == x,
            decreases read_files@.len(),
        {
            match read_files.pop() {
                Some(f) => {
                    let ghost n = read_files@.len() as int;
                    assert(all[n] == f);
                    read_file_path.insert(f.path);
                    assert forall|x: String| #[trigger] read_file_path@.contains(x) <==> exists|k: int| n <= k < all.len() && #[trigger] all[k].path == x by {
                        if x == all[n].path {
                            assert(n <= n < all.len() && all[n].path == x);
                        }
                    }
                },
                None => {},
            }
        }
        assert(forall|x: String| read_file_path@.contains(x) <==> reads_path(self.txn_info.read_files_spec(), x)) by {
            assert(all == self.txn_info.read_files_spec());
        }

        // Only consider removals with data_change = true as conflicts.
        // Removals with data_change = false (e.g., from OPTIMIZE/compaction)
        // don't change the logical data, only the physical layout, so they
        // shouldn't conflict with concurrent read operations.
        let mut removed_files_with_data_change: Vec<Remove> = Vec::new(); // [port, T3] `.removed_files().into_iter().filter(..).collect()`
        let mut deleted_read_overlap: Option<Remove> = None; // [port, T3] `.iter().find(..)`, in the same pass
        for action in it: self.winning_commit_summary.actions.iter() // [port, diff-2] `it:`
            invariant
                it.history@.len() <= self.winning_commit_summary.actions@.len(),
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == self.winning_commit_summary.actions@[k],
                forall|x: String| #[trigger] read_file_path@.contains(x) <==> reads_path(self.txn_info.read_files_spec(), x),
                (removed_files_with_data_change@.len() == 0) <==> forall|j: int| 0 <= j < it.history@.len() ==> !(#[trigger] self.winning_commit_summary.actions@[j] matches Action::Remove(b) && b.data_change),
                deleted_read_overlap is None <==> forall|j: int| 0 <= j < it.history@.len() ==> !(#[trigger] self.winning_commit_summary.actions@[j] matches Action::Remove(b) && b.data_change && read_file_path@.contains(b.path)),
        {
            if let Action::Remove(r) = action {
                if r.data_change {
                    removed_files_with_data_change.push(r.clone());
                    if deleted_read_overlap.is_none() && read_file_path.contains(&r.path) {
                        deleted_read_overlap = Some(r.clone());
                    }
                }
            }
        }

        if deleted_read_overlap.is_some()
            || (!removed_files_with_data_change.is_empty() && self.txn_info.read_whole_table())
        {
            Err(CommitConflictError::ConcurrentDeleteRead)
        } else {
            Ok(())
        }
    }

    /// Check if [Remove] actions added by already committed transactions conflicts
    /// with [Remove] actions this transaction is trying to add.
    fn check_for_deleted_files_against_current_txn_deleted_files(
        &self,
    ) -> (r: Result<(), CommitConflictError>) // [port, diff-2]
        ensures
            r is Ok ==> forall|i: int, j: int| #![trigger self.txn_info.actions@[i], self.winning_commit_summary.actions@[j]]
                0 <= i < self.txn_info.actions@.len() && 0 <= j < self.winning_commit_summary.actions@.len() ==> !(
                    self.txn_info.actions@[i] matches Action::Remove(a) && is_remove_of(self.winning_commit_summary.actions@[j], a.path)),
    {
        // Fail if a file is deleted twice.
        let mut winning_deleted_files: HashSet<String> = HashSet::new(); // [port, T3] `.removed_files().iter().filter(..).map(..).collect()`
        for action in it: self.winning_commit_summary.actions.iter() // [port, diff-2] `it:`
            invariant
                it.history@.len() <= self.winning_commit_summary.actions@.len(),
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == self.winning_commit_summary.actions@[k],
                forall|x: String| #[trigger] winning_deleted_files@.contains(x) <==> exists|j: int| 0 <= j < it.history@.len() && #[trigger] is_remove_of(self.winning_commit_summary.actions@[j], x),
        {
            if let Action::Remove(r) = action {
                // [fix D3] Every Remove counts, as in Spark's checker (`ConflictChecker.scala:1245-1263`) and upstream's
                // #4943: a compaction that removed the file has already copied its rows elsewhere.
                proof { assert(is_remove_of(self.winning_commit_summary.actions@[it.history@.len() as int], r.path)); }
                winning_deleted_files.insert(r.path.clone());
            }
        }
        // [port, T3] `txn_deleted_files.intersection(&winning_deleted_files).collect()`: this transaction's removes, in
        // order, that the winning commit also removes
        let mut intersection: Vec<&String> = Vec::new();
        for action in it: self.txn_info.actions.iter() // [port, diff-2] `it:`
            invariant
                it.history@.len() <= self.txn_info.actions@.len(),
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == self.txn_info.actions@[k],
                forall|x: String| #[trigger] winning_deleted_files@.contains(x) <==> exists|j: int| 0 <= j < self.winning_commit_summary.actions@.len() && #[trigger] is_remove_of(self.winning_commit_summary.actions@[j], x),
                (intersection@.len() == 0) <==> forall|i: int| 0 <= i < it.history@.len() ==> !(#[trigger] self.txn_info.actions@[i] matches Action::Remove(a) && winning_deleted_files@.contains(a.path)),
        {
            if let Action::Remove(remove) = action {
                if winning_deleted_files.contains(&remove.path) {
                    intersection.push(&remove.path);
                }
            }
        }

        if !intersection.is_empty() {
            Err(CommitConflictError::ConcurrentDeleteDelete)
        } else {
            Ok(())
        }
    }

    /// Checks if the winning transaction corresponds to some AppId on which
    /// current transaction also depends.
    fn check_for_updated_application_transaction_ids_that_current_txn_depends_on(
        &self,
    ) -> (r: Result<(), CommitConflictError>) // [port, diff-2]
        ensures
            r is Ok ==> forall|j: int| #![trigger self.winning_commit_summary.actions@[j]]
                0 <= j < self.winning_commit_summary.actions@.len() ==> !(self.winning_commit_summary.actions@[j] matches Action::Txn(t) && self.txn_info.read_app_ids@.contains(t.app_id)),
    {
        // Fail if the appIds seen by the current transaction has been updated by the winning
        // transaction i.e. the winning transaction have [Txn] corresponding to
        // some appId on which current transaction depends on. Example - This can happen when
        // multiple instances of the same streaming query are running at the same time.
        let winning_txns = self.winning_commit_summary.app_level_transactions();
        // [port, T3] `winning_txns.intersection(&self.txn_info.read_app_ids).collect()`, over the winning commit's `Txn`
        // actions (`winning_txns` is the set of their app ids)
        let mut txn_overlap: Vec<&String> = Vec::new();
        for action in it: self.winning_commit_summary.actions.iter() // [port, diff-2] `it:`
            invariant
                it.history@.len() <= self.winning_commit_summary.actions@.len(),
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == self.winning_commit_summary.actions@[k],
                (txn_overlap@.len() == 0) <==> forall|j: int| 0 <= j < it.history@.len() ==> !(#[trigger] self.winning_commit_summary.actions@[j] matches Action::Txn(t) && self.txn_info.read_app_ids@.contains(t.app_id)),
        {
            if let Action::Txn(txn) = action {
                if self.txn_info.read_app_ids.contains(&txn.app_id) {
                    txn_overlap.push(&txn.app_id);
                }
            }
        }
        if !txn_overlap.is_empty() {
            Err(CommitConflictError::ConcurrentTransaction)
        } else {
            Ok(())
        }
    }
}

/// Names of the features present in `winning` but not in `current`, sorted for a stable message.
#[verifier::external_body] // [port, T6] a `HashSet` difference: its meaning is the specification
fn newly_enabled_features(
    winning: &Option<HashSet<TableFeature>>,
    current: &Option<HashSet<TableFeature>>,
) -> (r: Vec<String>) // [port, diff-2]
    ensures
        (r@.len() == 0) <==> (winning matches Some(w) ==> w@.subset_of(match current { Some(c) => c@, None => Set::empty() })),
{
    let Some(winning) = winning else {
        return Vec::new();
    };
    let empty = HashSet::new();
    let current = match current { // [port, T3] `.as_ref().unwrap_or(&empty)`
        Some(c) => c,
        None => &empty,
    };
    let mut added: Vec<String> = Vec::new(); // [port, T3] `.difference(current).map(..).collect()`
    for feature in winning.iter() {
        if !current.contains(feature) {
            added.push(feature_name(feature)); // [port, T8] `feature.to_string()`
        }
    }
    sort_strings(&mut added); // [port, T6] `added.sort()`
    added
}

// implementation and comments adopted from
// https://github.com/delta-io/delta/blob/1c18c1d972e37d314711b3a485e6fb7c98fce96d/core/src/main/scala/org/apache/spark/sql/delta/OptimisticTransaction.scala#L1268
//
// For no-data-change transactions such as OPTIMIZE/Auto Compaction/ZorderBY, we can
// change the isolation level to SnapshotIsolation. SnapshotIsolation allows reduced conflict
// detection by skipping the
// [ConflictChecker::check_for_added_files_that_should_have_been_read_by_current_txn] check i.e.
// don't worry about concurrent appends.
//
// We can also use SnapshotIsolation for empty transactions. e.g. consider a commit:
// t0 - Initial state of table
// t1 - Q1, Q2 starts
// t2 - Q1 commits
// t3 - Q2 is empty and wants to commit.
// In this scenario, we can always allow Q2 to commit without worrying about new files
// generated by Q1.
//
// The final order which satisfies both Serializability and WriteSerializability is: Q2, Q1
// Note that Metadata only update transactions shouldn't be considered empty. If Q2 above has
// a Metadata update (say schema change/identity column high watermark update), then Q2 can't
// be moved above Q1 in the final SERIALIZABLE order. This is because if Q2 is moved above Q1,
// then Q1 should see the updates from Q2 - which actually didn't happen.
pub(super) fn can_downgrade_to_snapshot_isolation<'a>(
    actions: &'a Vec<Action>, // [port, T4] `impl IntoIterator<Item = &'a Action>`
    operation: &DeltaOperation,
    isolation_level: &IsolationLevel,
) -> (r: bool) // [port, diff-2]
    ensures
        r ==> actions@.len() == 0,
{
    let mut data_changed = false;
    let mut has_non_file_actions = false;
    for action in it: actions.iter() // [port, T4]; [port, diff-2] `it:`
        invariant
            it.history@.len() > 0 ==> data_changed || has_non_file_actions,
    {
        match action {
            Action::Add(act) if act.data_change => data_changed = true,
            Action::Remove(rem) if rem.data_change => data_changed = true,
            _ => has_non_file_actions = true,
        }
    }

    if has_non_file_actions {
        // if Non-file-actions are present (e.g. METADATA etc.), then don't downgrade the isolation level.
        return false;
    }

    match isolation_level {
        IsolationLevel::Serializable => !data_changed,
        IsolationLevel::WriteSerializable => !data_changed && !operation.changes_data(),
        IsolationLevel::SnapshotIsolation => false, // this case should never happen, since spanpshot isolation cannot be configured on table
    }
}

/// [port, diff-2] The winning commit's files a transaction must not have missed (Spark's rule, by isolation level).
pub(crate) open spec fn added_to_check_spec(iso: IsolationLevel, txn_actions: Seq<Action>, w: &WinningCommitSummary) -> Seq<Add> {
    let meta_changed = exists|k: int| 0 <= k < txn_actions.len() && #[trigger] txn_actions[k] is Metadata;
    match iso {
        IsolationLevel::SnapshotIsolation => Seq::empty(),
        IsolationLevel::WriteSerializable => if !meta_changed && w.blind_spec() { Seq::empty() } else { adds_of(w.actions@) },
        IsolationLevel::Serializable => adds_of(w.actions@),
    }
}

// [port, T3] `.cloned().collect()` of `check_for_added_files_that_should_have_been_read_by_current_txn` (a `for` loop
// cannot sit inside the `cfg_if!` expansion)
fn cloned_adds(matched: &Vec<&Add>) -> (out: Vec<Add>)
    ensures
        out@.len() == matched@.len(),
{
    let mut out: Vec<Add> = Vec::new();
    for a in it: matched.iter()
        invariant
            out@.len() == it.history@.len(),
    {
        out.push((*a).clone());
    }
    out
}

// [port, T8] the messages of the `format!`s above; [port, T6] the sort
#[verifier::external_body]
fn fmt_versions(win_read: i32, win_write: i32, curr_read: i32, curr_write: i32) -> String {
    format!(
        "required read/write {win_read}/{win_write}, current read/write {curr_read}/{curr_write}"
    )
}

#[verifier::external_body]
fn fmt_features(added_reader: &Vec<String>, added_writer: &Vec<String>) -> String {
    format!(
        "winning commit enabled table features, reader [{}], writer [{}]",
        added_reader.join(", "),
        added_writer.join(", ")
    )
}

#[verifier::external_body]
fn feature_name(feature: &TableFeature) -> String {
    feature.to_string()
}

#[verifier::external_body]
#[verifier::deprecated_postcondition_mut_ref_style(false)]
fn sort_strings(v: &mut Vec<String>)
    ensures
        final(v)@.len() == old(v)@.len(),
{
    v.sort();
}

} // verus! [port, T8]

// [port, T8] `thiserror::Error` for `CommitConflictError`: the messages of the dropped `#[error]` attributes
impl std::fmt::Display for CommitConflictError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CommitConflictError::ConcurrentAppend => write!(f, "Commit failed: a concurrent transactions added new data.\nHelp: This transaction's query must be rerun to include the new data. Also, if you don't care to require this check to pass in the future, the isolation level can be set to Snapshot Isolation."),
            CommitConflictError::ConcurrentDeleteRead => write!(f, "Commit failed: a concurrent transaction deleted data this operation read.\nHelp: This transaction's query must be rerun to exclude the removed data. Also, if you don't care to require this check to pass in the future, the isolation level can be set to Snapshot Isolation."),
            CommitConflictError::ConcurrentDeleteDelete => write!(f, "Commit failed: a concurrent transaction deleted the same data your transaction deletes.\nHelp: you should retry this write operation. If it was based on data contained in the table, you should rerun the query generating the data."),
            CommitConflictError::MetadataChanged => write!(f, "Metadata changed since last commit."),
            CommitConflictError::ConcurrentTransaction => write!(f, "Concurrent transaction failed."),
            CommitConflictError::ProtocolChanged(m) => write!(f, "Protocol changed since last commit: {m}"),
            CommitConflictError::UnsupportedWriterVersion(v) => write!(f, "Delta-rs does not support writer version {v}"),
            CommitConflictError::UnsupportedReaderVersion(v) => write!(f, "Delta-rs does not support reader version {v}"),
            CommitConflictError::CorruptedState { source } => write!(f, "Snapshot is corrupted: {source}"),
            CommitConflictError::Predicate { source } => write!(f, "Error evaluating predicate: {source}"),
            CommitConflictError::NoMetadata => write!(f, "No metadata found, please make sure table is loaded."),
        }
    }
}

impl std::error::Error for CommitConflictError {}

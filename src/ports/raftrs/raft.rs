//! Port of raft-rs `src/raft.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

// Copyright 2019 TiKV Project Authors. Licensed under Apache-2.0.

// Copyright 2015 The etcd Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

use crate::ports::raftrs::shims::cmp;
use std::ops::{Deref, DerefMut};

use crate::ports::raftrs::eraftpb::{
    ConfChange, ConfChangeType, ConfChangeV2, ConfState, Entry, EntryType, HardState, Message, MessageType, // [port, T9] ConfChangeType: the verified proposal check
    Snapshot,
};
use crate::ports::raftrs::shims::raft_proto::protocompat::*;
use crate::ports::raftrs::shims::raft_proto::ConfChangeI;
use crate::ports::raftrs::shims::rand::Rng;
use crate::ports::raftrs::shims::slog::Logger;

#[cfg(feature = "failpoints")]
use crate::ports::raftrs::shims::fail::fail_point;
use crate::ports::raftrs::shims::slog::{debug, error, info, o, trace};

use super::errors::{Error, Result, StorageError};
use super::raft_log::RaftLog;
use super::read_only::{ReadOnly, ReadOnlyOption, ReadState};
use super::storage::{GetEntriesContext, GetEntriesFor, Storage};
use super::Config;
use crate::ports::raftrs::confchange::Changer;
use crate::ports::raftrs::quorum::VoteResult;
use crate::ports::raftrs::util;
use crate::ports::raftrs::util::NO_LIMIT;
use crate::ports::raftrs::{confchange, Progress, ProgressState, ProgressTracker};

// CAMPAIGN_PRE_ELECTION represents the first phase of a normal election when
// Config.pre_vote is true.
#[doc(hidden)]
pub const CAMPAIGN_PRE_ELECTION: &[u8] = b"CampaignPreElection";
#[doc(hidden)]
// CAMPAIGN_ELECTION represents a normal (time-based) election (the second phase
// of the election when Config.pre_vote is true).
#[doc(hidden)]
pub const CAMPAIGN_ELECTION: &[u8] = b"CampaignElection";
#[doc(hidden)]
// CAMPAIGN_TRANSFER represents the type of leader transfer.
#[doc(hidden)]
pub const CAMPAIGN_TRANSFER: &[u8] = b"CampaignTransfer";

/// The role of the node.

use vstd::prelude::*;
use crate::protocol::Raft::ghost_log::Entry as GhostEntry;
use crate::protocol::Raft::types::LConstants;
use crate::ports::raftrs::coupling::{RPerm, certified, next_send}; // [SR] the send rule
use crate::ports::raftrs::coupling::{Sets, Held, no_sets, wr, app, app_all, held_after, can, lemma_pre, lemma_no_sets}; // [experiment] permissions given before the records
use crate::ports::raftrs::coupling::{msg_view_at, comp_recorded_in, comps_recorded_in, modeled_msg_type, recv_modeled, ci_view, ghost_frame, msg_view, rank, role_view, lemma_rank_bounds, dangling_opener, lemma_log_grows_keeps, lemma_log_grows_push, lemma_log_grows_trans, log_grows, vote_resp_trigger, ctx_view, msg_view_count};
use crate::ports::raftrs::alpha::{value_view, is_conf_type, gated_entry, gated_cc, gated_cc_view, cc_v2_view, cc_v1_view, entry_value_view, change_view, gated_conf_payload, gated_shape, simple_shape, leave_shape, enter_shape, gated_singles, adds_of, removes_of, learners_of, last_change, payload_cc, lemma_change_view, lemma_gated_shapes_exclusive, lemma_adds_removes_disjoint, lemma_ids_of_in, lemma_last_change_in, axiom_spec_cc_v2_empty, ents_view};
use crate::ports::raftrs::eraftpb::{parse_conf_change_v1, parse_conf_change_v2, conf_change_into_v2, ConfChangeTransition};
use crate::ports::raftrs::confchange::{simple_gated, enter_joint_gated, leave_joint_gated, joint_gated, MapChangeType};
use crate::ports::raftrs::tracker::{fresh_progress_ok, one_change, applied_changes, last_map_change, changes_shape, lemma_applied_changes_shape, lemma_last_map_change_in};
use crate::ports::raftrs::coupling::{lemma_idx_view_insert, lemma_idx_view_remove, idx_view, log_conf_free, lemma_log_conf_free_iff, lemma_log_conf_free_join, lemma_log_conf_free_sub, lemma_log_conf_free_agree, lemma_rank_le_id};
use crate::protocol::Raft::ghost_log::{replay, seg_trigger, seg_sends, seg_state, ActionLabel, LogField, LogValue, Entry as GEntry, fully_closed, log_inv, wf as log_wf, routed, dst_ok};
use crate::protocol::Raft::types::{LState, LServerRole, LLogEntry, LRaftMessage, LReadReq, LConfChange};
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::membership::*;
use crate::protocol::Raft::read_index::*;

verus! {



broadcast use {crate::ports::raftrs::raft_log::RaftLog::lemma_view_idem, // [A14 H3] the view over a view is the view
    crate::ports::raftrs::shims::fx::axiom_fx_builds_valid_hashers, // [port, T7] the hasher's validity axiom
    crate::ports::raftrs::certs::lemma_certs_push_auto, // [A11] a push keeps the persistence chain
    crate::ports::raftrs::certs::lemma_marks_kept_push_auto, // [A14 H2] and the last certificate
    crate::ports::raftrs::certs::lemma_b45_push_auto, // [fix F10] (B45, T1) and the Readies' term and vote, and no send to itself
    crate::ports::raftrs::certs::lemma_persisted_ok_grow, // [B45, R2' (P3)] and what a leader's persisted index rests on
    crate::ports::raftrs::certs::lemma_persisted_ok_push_auto, // [B45, R2' (P3)] (a push)
    crate::ports::raftrs::certs::lemma_commits_push_auto, // [B45, R2' (e)] and the commits' witnesses
    crate::ports::raftrs::outputs::lemma_read_outs_push_auto, // [A13 F2] and every read output's witness
    crate::protocol::Raft::ghost_log::group_log_grows, // [A19] the log-growth rules of the step template
    crate::ports::raftrs::outputs::group_recvs, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs // [A19] and IOMatch's receive half through them

/// A constant represents invalid id of raft.
pub const INVALID_ID: u64 = 0;
/// A constant represents invalid index of raft log.
pub const INVALID_INDEX: u64 = 0;

#[derive(Debug, PartialEq, Eq, Clone, Copy, Default, Structural)] // [port, T9] Structural: exec `==` visible to specs
pub enum StateRole {
    /// The node is a follower of the leader.
    #[default]
    Follower,
    /// The node could become a leader.
    Candidate,
    /// The node is a leader.
    Leader,
    /// The node could become a candidate, if `prevote` is enabled.
    PreCandidate,
}

/// A constant represents invalid id of raft.
/// A constant represents invalid index of raft log.

/// SoftState provides state that is useful for logging and debugging.
/// The state is volatile and does not need to be persisted to the WAL.
#[derive(Default, PartialEq, Eq, Debug, Structural)] // [port, T9] Structural: exec `==` visible to specs
pub struct SoftState {
    /// The potential leader of the cluster.
    pub leader_id: u64,
    /// The soft role this node may take.
    pub raft_state: StateRole,
}

/// UncommittedState is used to keep track of information of uncommitted
/// log entries on 'leader' node
// [port, T9] `pub` (Verus: a struct with any private field is opaque to open specs)
pub struct UncommittedState {
    /// Specify maximum of uncommitted entry size.
    /// When this limit is reached, all proposals to append new log will be dropped
    pub max_uncommitted_size: usize,

    /// Record current uncommitted entries size.
    pub uncommitted_size: usize,

    /// Record index of last log entry when node becomes leader from candidate.
    /// See https://github.com/tikv/raft-rs/pull/398#discussion_r502417531 for more detail
    pub last_log_tail_index: u64,
}

impl UncommittedState {
    #[inline]
    pub fn is_no_limit(&self) -> (r: bool)
        ensures r == (self.max_uncommitted_size == usize::MAX),
    {
        self.max_uncommitted_size == NO_LIMIT as usize
    }

    pub fn maybe_increase_uncommitted_size(&mut self, ents: &[Entry]) -> (r: bool)
        // [0b-0] entries without data are never refused (rule 1 below)
        ensures (forall|i: int| 0 <= i < ents@.len() ==> #[trigger] ents@[i].data@.len() == 0) ==> r,
    {
        // fast path
        if self.is_no_limit() {
            return true;
        }

        // [port, T3] `iter().map(..).sum()` as an index loop; the sum saturates (LO)
        let mut size: usize = 0;
        for i in 0..ents.len()
            invariant (forall|j: int| 0 <= j < ents@.len() ==> #[trigger] ents@[j].data@.len() == 0) ==> size == 0,
        {
            size = size.saturating_add(ents[i].get_data().len());
        }

        // 1. we should never drop an entry without any data(eg. leader election)
        // 2. we should allow at least one uncommitted entry
        // 3. add these entries will not cause size overlimit
        // [port, T3-LO] `size + self.uncommitted_size` saturates: with the limit
        // below usize::MAX (checked above) a saturated sum is never accepted.
        if size == 0
            || self.uncommitted_size == 0
            || size.saturating_add(self.uncommitted_size) <= self.max_uncommitted_size
        {
            self.uncommitted_size += size;
            true
        } else {
            false
        }
    }

    pub fn maybe_reduce_uncommitted_size(&mut self, ents: &[Entry]) -> bool {
        // fast path
        if self.is_no_limit() || ents.is_empty() {
            return true;
        }

        // user may advance a 'Ready' which is generated before this node becomes leader
        // [port, T3] `iter().skip_while(..).map(..).sum()` as an index loop with a
        // skipping flag; the sum saturates (LO)
        let mut size: usize = 0;
        let mut skipping = true;
        for i in 0..ents.len() {
            if skipping && ents[i].index <= self.last_log_tail_index {
            } else {
                skipping = false;
                size = size.saturating_add(ents[i].get_data().len());
            }
        }

        if size > self.uncommitted_size {
            self.uncommitted_size = 0;
            false
        } else {
            self.uncommitted_size -= size;
            true
        }
    }
}

/// The core struct of raft consensus.
///
/// It's a helper struct to get around rust borrow checks.
// [port, T9] all fields `pub` (see UncommittedState)
pub struct RaftCore<T: Storage> {
    /// The current election term.
    pub term: u64,

    /// Which peer this raft is voting for.
    pub vote: u64,

    /// The ID of this node.
    pub id: u64,

    /// The current read states.
    pub read_states: Vec<ReadState>,

    /// The persistent log.
    pub raft_log: RaftLog<T>,

    /// The maximum number of messages that can be inflight.
    pub max_inflight: usize,

    /// The maximum length (in bytes) of all the entries.
    pub max_msg_size: u64,

    /// The peer is requesting snapshot, it is the index that the follower
    /// needs it to be included in a snapshot.
    pub pending_request_snapshot: u64,

    /// The current role of this node.
    pub state: StateRole,

    /// Indicates whether state machine can be promoted to leader,
    /// which is true when it's a voter and its own id is in progress list.
    pub promotable: bool,

    /// The leader id.
    pub leader_id: u64,

    /// ID of the leader transfer target when its value is not None.
    ///
    /// If this is Some(id), we follow the procedure defined in raft thesis 3.10.
    pub lead_transferee: Option<u64>,

    /// Only one conf change may be pending (in the log, but not yet
    /// applied) at a time. This is enforced via `pending_conf_index`, which
    /// is set to a value >= the log index of the latest pending
    /// configuration change (if any). Config changes are only allowed to
    /// be proposed if the leader's applied index is greater than this
    /// value.
    ///
    /// This value is conservatively set in cases where there may be a configuration change pending,
    /// but scanning the log is possibly expensive. This implies that the index stated here may not
    /// necessarily be a config change entry, and it may not be a `BeginMembershipChange` entry, even if
    /// we set this to one.
    pub pending_conf_index: u64,

    /// The queue of read-only requests.
    pub read_only: ReadOnly,

    /// Ticks since it reached last electionTimeout when it is leader or candidate.
    /// Number of ticks since it reached last electionTimeout or received a
    /// valid message from current leader when it is a follower.
    pub election_elapsed: usize,

    /// Number of ticks since it reached last heartbeatTimeout.
    /// only leader keeps heartbeatElapsed.
    pub heartbeat_elapsed: usize,

    /// Whether to check the quorum
    pub check_quorum: bool,

    /// Enable the prevote algorithm.
    ///
    /// This enables a pre-election vote round on Candidates prior to disrupting the cluster.
    ///
    /// Enable this if greater cluster stability is preferred over faster elections.
    pub pre_vote: bool,

    pub skip_bcast_commit: bool,
    pub batch_append: bool,
    pub disable_proposal_forwarding: bool,

    pub heartbeat_timeout: usize,
    pub election_timeout: usize,

    // randomized_election_timeout is a random number between
    // [min_election_timeout, max_election_timeout - 1]. It gets reset
    // when raft changes its state to follower or candidate.
    pub randomized_election_timeout: usize,
    pub min_election_timeout: usize,
    pub max_election_timeout: usize,

    /// The logger for the raft structure.
    pub logger: crate::ports::raftrs::shims::slog::Logger,

    /// The election priority of this node.
    pub priority: i64,

    /// Track uncommitted log entry on this node.
    pub uncommitted_state: UncommittedState,

    /// Max size per committed entries in a `Read`.
    pub max_committed_size_per_ready: u64,
}

/// A struct that represents the raft consensus itself. Stores details concerning the current
/// and possible state the system can take.
// [port, T9] `prs` made `pub` (see UncommittedState)
pub struct Raft<T: Storage> {
    pub prs: ProgressTracker,

    /// The list of messages.
    pub msgs: Vec<Message>,
    /// Internal raftCore.
    pub r: RaftCore<T>,

    // [port, A3] The ghost log and its coupling (coupling.rs). Ghost fields
    // are erased at compile time; they add no runtime state.
    /// The ghost log: what this node did, in the spec's vocabulary.
    pub log: Tracked<crate::protocol::ghost_log_handle::GLog<crate::protocol::Raft::ghost_log::RaftP>>, // [A21] changed only through the handle's operations
    /// The spec constants this node is bound to (`c_bound`).
    pub c: Ghost<LConstants>,
    // [A14 H1] the spec fields raft-rs does not keep (V1-V5) are read from the
    // replay of `log` (coupling.rs, `votes_g()` ... `conf_g()`)
    /// [A9] The static universe of raft ids this node may ever see as
    /// members (the spec's `servers` are its ranks). Fixed at construction to
    /// the initial voters: a change adding an id outside it is outside the
    /// gate. Ranks are taken over the universe, never over the current voters.
    pub universe: Ghost<Set<u64>>,
    // [A14 H2] the persistence certificates are the `Ready` marks of `log` (certs.rs)
    /// [fix F10] (B45) The term and vote the Readies carried (`certs::tv_log_ok`): a leader's messages may leave
    /// before their Ready is persisted only while no Ready that changed them is unreported.
    pub tv: TvTrack,
}

/// [fix F10] (B45) The term and vote of the last Ready handed out, and the number of the last Ready that changed them
/// while the host has not reported it persisted.
pub struct TvTrack {
    pub term: u64,
    pub vote: u64,
    pub pending: Option<u64>,
}

impl<T: Storage> Deref for Raft<T> {
    type Target = RaftCore<T>;

    #[inline]
    fn deref(&self) -> (out: &RaftCore<T>)
        ensures *out == self.r,
    {
        &self.r
    }
}

} // verus!

// [port, T4-a] `impl DerefMut for Raft<T>` removed: Verus models reads through
// `Deref` precisely but not writes through `DerefMut`; the write sites are
// spelled `self.r.<field>` instead (T4-b), as raft-rs itself already does
// in 45 places.

#[allow(dead_code)] // ensure Raft<T> is always Send
trait AssertSend: Send {}
impl<T: Storage + Send> AssertSend for Raft<T> {}

verus! {

impl<T: Storage> RaftCore<T> {
    /// [port, A2] Well-formedness of the core: the log is well-formed, the
    /// term and the inflight window leave room for the increments raft-rs
    /// performs, and the election timer range is non-empty.
    pub open spec fn wf(&self) -> bool {
        &&& self.raft_log.wf()
        &&& self.term < u64::MAX
        &&& self.max_inflight <= usize::MAX / 2
        &&& self.min_election_timeout < self.max_election_timeout
    }
}

/// [port, A3] The message types the first-submission gate keeps off the
/// wire (`RawNode::gated_msg_type` decides it in exec).
pub open spec fn gated_msg_type_spec(t: MessageType) -> bool {
    false   // [A10] no type is gated any more (snapshots and their status reports are inside)
}

/// [A7] The modeled messages whose term the `step` prelude has aligned with the
/// node's by the time a handler runs: a PreVote (a request for a future term)
/// and a granted PreVoteResponse deliberately leave the term alone.
pub open spec fn term_prelude_msg(m: Message) -> bool {
    modeled_msg_type(m.msg_type) && m.msg_type != MessageType::MsgRequestPreVote
        && !(m.msg_type == MessageType::MsgRequestPreVoteResponse && !m.reject)
}

/// [port, A3] raw_node.rs `is_response_msg`, as a spec.
pub open spec fn is_response_msg_spec(t: MessageType) -> bool {
    ||| t == MessageType::MsgAppendResponse
    ||| t == MessageType::MsgRequestVoteResponse
    ||| t == MessageType::MsgHeartbeatResponse
    ||| t == MessageType::MsgUnreachable
    ||| t == MessageType::MsgRequestPreVoteResponse
}

/// [port, A3] The responses that travel on the wire inside the gate.
pub open spec fn wire_response_msg_spec(t: MessageType) -> bool {
    ||| t == MessageType::MsgAppendResponse
    ||| t == MessageType::MsgRequestVoteResponse
    ||| t == MessageType::MsgHeartbeatResponse
}

/// [port, A2] Validity of an incoming append (`MsgAppend`): entries are
/// contiguous from `index + 1` and stay inside the index space. This is the
/// documented contract of `RaftLog::maybe_append`; a host must check it on
/// messages coming off the wire.
pub open spec fn append_msg_wf(m: Message) -> bool {
    &&& forall|i: int| 0 <= i < m.entries@.len() ==> #[trigger] m.entries@[i].index == m.index + 1 + i
    &&& m.index + 1 + m.entries@.len() <= u64::MAX
    // [A3] a replicated entry carries its leader's term (raft-rs reads a
    // term-0 entry past the end as already present; the spec appends it)
    &&& forall|i: int| 0 <= i < m.entries@.len() ==> #[trigger] m.entries@[i].term > 0
}

/// [port, A3] `append_msg_wf` decided in exec: the entries are contiguous
/// from `index + 1` and stay inside the index space.
pub fn append_msg_ok(m: &Message) -> (r: bool)
    ensures r ==> append_msg_wf(*m),
{
    let n = m.entries.len();
    if m.index == u64::MAX || (n as u64) > u64::MAX - 1 - m.index {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == m.entries@.len(),
            m.index + 1 + n <= u64::MAX,
            forall|j: int| 0 <= j < i ==> #[trigger] m.entries@[j].index == m.index + 1 + j,
            forall|j: int| 0 <= j < i ==> #[trigger] m.entries@[j].term > 0,
        decreases n - i,
    {
        if m.entries[i].index != m.index + 1 + (i as u64) || m.entries[i].term == 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// [port, T3] `campaign`'s byte-string tag as an enum (byte-string constants
/// are outside the Verus subset; the `&'static [u8]` entry point is kept as
/// an external wrapper for the tests).
#[derive(Debug, PartialEq, Eq, Clone, Copy, Structural)]
pub enum CampaignType {
    PreElection,
    Election,
    Transfer,
}

/// `CAMPAIGN_TRANSFER` as an owned context (see `CampaignType`).
#[verifier::external_body]
// [port, T2] `CAMPAIGN_TRANSFER.to_vec()` as the port's `Bytes` (Arc<Vec<u8>>)
pub fn campaign_transfer_context() -> crate::ports::raftrs::eraftpb::Bytes {
    std::sync::Arc::new(CAMPAIGN_TRANSFER.to_vec())
}

fn new_message(to: u64, field_type: MessageType, from: Option<u64>) -> (m: Message)
    ensures m.msg_type == field_type, m.to == to, m.term == 0, m.entries@.len() == 0,
        // [A3] the remaining fields are proto defaults
        from is None ==> m.from == INVALID_ID,
        m.index == 0, m.log_term == 0, m.commit == 0, m.commit_term == 0, m.reject == false,
        m.reject_hint == 0, m.request_snapshot == 0, m.context@.len() == 0,
{
    let mut m = Message::default();
    m.to = to;
    if let Some(id) = from {
        m.from = id;
    }
    m.set_msg_type(field_type);
    m
}

/// [A7] `get_priority` as a spec.
pub open spec fn spec_get_priority(m: Message) -> int {
    if m.priority != 0 { m.priority as int }
    else if m.deprecated_priority <= i64::MAX as u64 { m.deprecated_priority as int } else { i64::MAX as int }
}

fn get_priority(m: &Message) -> (r: i64)
    ensures r as int == spec_get_priority(*m),
{
    if m.priority != 0 {
        m.priority
    } else {
        // [port, T3] `i64::try_from(x).unwrap_or(i64::MAX)` spelled out
        if m.deprecated_priority <= i64::MAX as u64 { m.deprecated_priority as i64 } else { i64::MAX }
    }
}

/// Maps vote and pre_vote message types to their correspond responses.
pub fn vote_resp_msg_type(t: MessageType) -> (r: MessageType)
    requires t == MessageType::MsgRequestVote || t == MessageType::MsgRequestPreVote, // [0b-0] raft-rs aborts otherwise
    ensures t == MessageType::MsgRequestVote ==> r == MessageType::MsgRequestVoteResponse,
        t == MessageType::MsgRequestPreVote ==> r == MessageType::MsgRequestPreVoteResponse,
{
    match t {
        MessageType::MsgRequestVote => MessageType::MsgRequestVoteResponse,
        MessageType::MsgRequestPreVote => MessageType::MsgRequestPreVoteResponse,
        _ => panic!("Not a vote message: {t:?}"),
    }
}

impl<T: Storage> Raft<T> {
    /// [port, A2] Well-formedness of a raft node: the log and the progress
    /// tracker are well-formed, the term and the tick bounds leave room for
    /// the increments raft-rs performs, and a non-follower is promotable
    /// (its own id is tracked), which is what `become_leader` relies on.
    pub open spec fn wf(&self) -> bool {
        &&& self.wf_sans_promotable()
        &&& self.promotable_ok()
    }

    /// `wf` without `promotable_ok`: what holds inside `apply_conf_change` between the
    /// progress table's update and `post_conf_change`'s update of `promotable`.
    pub open spec fn wf_sans_promotable(&self) -> bool {
        &&& self.r.wf()
        &&& self.prs.wf()
        // [A9] a (pre-)candidate is promotable (`hup` campaigns only when promotable, and
        // no configuration entry is applied during a campaign: `gate_role`); a leader
        // need not be: it may have applied its own removal (raft-rs `post_conf_change`)
        &&& (self.r.state == StateRole::Candidate || self.r.state == StateRole::PreCandidate) ==> self.r.promotable
        // [A8] the read bookkeeping's shape (read_only.rs)
        &&& self.r.read_only.wf()
    }

    /// A promotable node is a voter of its configuration (either half) and so has a
    /// progress of its own (raft-rs sets `promotable` from the applied configuration:
    /// at construction and in `post_conf_change`). [A9-2] With learners inside the gate
    /// a progress alone no longer says "voter".
    pub open spec fn promotable_ok(&self) -> bool {
        self.r.promotable ==> self.prs.progress@.contains_key(self.r.id) && self.all_voters().contains(self.r.id)
    }

    /// [port, A2] Room for one more appended entry (`become_leader` appends
    /// an empty entry; a proposal appends `entries.len()`).
    pub open spec fn index_headroom(&self) -> bool {
        self.r.raft_log.spec_last_index() + 2 <= u64::MAX
    }

    /// [port, A2] Room for one more election: `become_candidate` bumps the
    /// term, `become_leader` appends one entry. raft-rs would wrap here
    /// (latent overflow, audit §5); the port surfaces it as a precondition
    /// on the election entry points (`step`, `tick`, `campaign`).
    pub open spec fn headroom(&self) -> bool {
        &&& self.r.term < u64::MAX - 1
        &&& self.index_headroom()
    }

    /// [A7 B26] raft-rs consumes the commit position a PreVote carries even when the
    /// request's term is above the node's: `maybe_commit_by_vote` runs in the refusal
    /// branch, and a PreVote never moves the term. The request reads as a CommitInfo
    /// at the asker's term (`term - 1`), and the spec's LLearnCommit is bounded by the
    /// node's term; the safety proof needs the bound: a commit inherited from a higher
    /// term is not necessarily in the log of a leader at a term between the node's and
    /// the committing one, so the stale-append shortcut (H4: prev below the commit
    /// index ⇒ answer match = commit index) would then claim a match that leader's log
    /// does not satisfy (`ResponsesAgree`). The certificate excludes the path: a PreVote
    /// from more than one term above whose commit position this node would adopt is
    /// dropped at the boundary (`valid_incoming`); recorded in findings.md.
    pub open spec fn would_commit_by_vote(&self, m: Message) -> bool {
        &&& m.commit != 0 && m.commit_term != 0
        &&& m.commit > self.r.raft_log.committed
        &&& self.r.state != StateRole::Leader
        &&& self.r.raft_log.spec_match_term(m.commit as int, m.commit_term as int)
    }

    /// [0b-0 B23] The log is persisted: nothing sits in the unstable window past
    /// what the host has acknowledged (raft-rs's `become_leader` asserts it).
    pub open spec fn log_persisted(&self) -> bool {
        self.r.raft_log.persisted == self.r.raft_log.spec_last_index()
    }

    /// [B45, R2' (P3)] What a leader's persisted index rests on: the commit index (a commit never counts the leader
    /// there), or its log (`persisted_ok_log`): the log at its election, or a covered certificate that agrees with
    /// the log on the entry there. M5 places the Raft+ flush that a commit counting the leader asks for on it.
    pub open spec fn persisted_rests(&self) -> bool {
        let p = self.r.raft_log.persisted;
        ||| p <= self.r.raft_log.committed
        ||| (p <= self.r.raft_log.spec_last_index()
            && crate::ports::raftrs::certs::persisted_ok_log(self.log@@, p, self.r.term as int, self.log_view()[p - 1].term))
    }

    /// [0b-0 B23] `log_persisted` where it matters for a campaign: a sole voter
    /// becomes leader on its own vote, without a persisted Ready in between.
    pub open spec fn singleton_persisted(&self) -> bool {
        self.voters().len() == 1 ==> self.log_persisted()
    }

    /// [port, A2] Precondition of `step`: what a message may ask of the node.
    /// The term must fit (a higher term is adopted verbatim), an election
    /// request needs `headroom` and a promotable node, a vote response may
    /// finish an election, a proposal appends its entries, an append must be
    /// well-formed (`append_msg_wf`). Everything else is unconditional.
    pub open spec fn step_pre(&self, m: Message) -> bool {
        &&& m.term < u64::MAX
        // [A3] the first-submission gate: types the host never delivers
        &&& !gated_msg_type_spec(m.msg_type)
        // [A3] a wire response is from a configured peer (RawNode::step's
        // own check, made a condition of the verified region's entry)
        &&& wire_response_msg_spec(m.msg_type) ==> self.prs.progress@.contains_key(m.from)
        // [A4 pre-audit B20] every modeled wire message is from a configured
        // voter: the composition theorem indexes packets by the sender's rank
        &&& modeled_msg_type(m.msg_type) ==> self.prs.progress@.contains_key(m.from)
        // [A8 B32] a read request names a non-empty context (raft-rs never answers an
        // empty one: its heartbeats carry it as "no context") and comes from a voter or
        // is local (its answer is addressed to the sender)
        &&& m.msg_type == MessageType::MsgReadIndex ==> (m.entries@.len() > 0 ==> m.entries@[0].data@.len() > 0) && m.term == 0
            && (m.from == INVALID_ID || self.prs.progress@.contains_key(m.from))   // [A9-2] a tracked node: a learner forwards reads too
        // [fix F9] a leader names fewer than 2^64 reads in a term (its request ids); B31,
        // the caller's fresh context, is deleted: the leader names its reads itself
        &&& (m.msg_type == MessageType::MsgReadIndex && self.r.state == StateRole::Leader)
            ==> self.r.read_only.next_id < u64::MAX
        // [0b-0 pre-audit B22] a heartbeat's commit does not run past this log: raft-rs's
        // `commit_to` aborts otherwise (a correct leader sends min(matched, committed))
        &&& m.msg_type == MessageType::MsgHeartbeat ==> m.commit <= self.r.raft_log.spec_last_index()
        // [A3] a wire message carries a term (raft-rs reads term 0 as a local
        // message and would skip the term check) and is not this node's own
        &&& modeled_msg_type(m.msg_type) ==> m.term > 0 && m.from != self.r.id && m.from != INVALID_ID
        // [A3] local messages carry no term (raft-rs's own convention)
        &&& (m.msg_type == MessageType::MsgHup || m.msg_type == MessageType::MsgBeat
            || m.msg_type == MessageType::MsgUnreachable || m.msg_type == MessageType::MsgCheckQuorum
            || m.msg_type == MessageType::MsgSnapStatus) ==> m.term == 0   // [A10] a snapshot status report is local
        // [A3] an append response asks for no snapshot (snapshots are gated)
        &&& m.msg_type == MessageType::MsgAppendResponse ==> m.request_snapshot == INVALID_INDEX
        // [A3] a proposal is one normal entry (what `RawNode::propose` builds;
        // the spec's LClientRequest is one entry)
        &&& m.msg_type == MessageType::MsgPropose ==> m.entries@.len() == 1
            && (m.entries@[0].entry_type == EntryType::EntryNormal
                // [A9] or one configuration entry of a gated shape: a simple change, an
                // entry into a joint configuration or a leave ([A9-2]; the nodes' membership
                // in the universe is the caller's: `propose_in_universe`)
                || gated_conf_payload(m.entries@[0].entry_type, m.entries@[0].data@))
            // and is a local message (raft-rs never attaches a term to one)
            && m.term == 0
        // [A10 B39] a campaign scans the log from the applied cursor (or from a pending
        // snapshot's end): a persisted but unapplied snapshot has compacted that away
        // and raft-rs's `hup` aborts (`snapshot_applied`)
        &&& m.msg_type == MessageType::MsgHup ==> self.headroom() && m.term < u64::MAX - 1   // [fix F7, F8] no `promotable`, no `snapshot_applied` (B36, B39 deleted)
        &&& m.msg_type == MessageType::MsgTimeoutNow ==> self.r.promotable ==> self.headroom() && m.term < u64::MAX - 1
        // [A7-4 B28] a transfer's messages carry a term at most this node's: the leader's
        // MsgTimeoutNow reaches a follower that matched its log (so at its term or above), a
        // forwarded MsgTransferLeader reaches the leader it was addressed to. Neither type is
        // modeled, so a term above the node's would step it down without a received packet
        &&& (m.msg_type == MessageType::MsgTimeoutNow || m.msg_type == MessageType::MsgTransferLeader) ==> m.term <= self.r.term
        // [A7-4 B29] a forwarded MsgTransferLeader (its term set) reaching a follower that knows a
        // leader would be forwarded again with its term set, which `send` aborts on ("term should
        // not be set"); it only ever reaches the leader it names, or a node past that term
        &&& (m.msg_type == MessageType::MsgTransferLeader && m.term != 0 && m.term == self.r.term
                && self.r.state == StateRole::Follower) ==> self.r.leader_id == INVALID_ID
        // [0b-0 B23] raft-rs's `become_leader` asserts `last_index == persisted`: a candidate's
        // log is persisted by the time a vote response arrives (the host sends the request
        // only after persisting its Ready), and a sole voter's log is persisted when it campaigns
        &&& (m.msg_type == MessageType::MsgRequestVoteResponse && self.r.state == StateRole::Candidate) ==> self.log_persisted()
        &&& (m.msg_type == MessageType::MsgHup || m.msg_type == MessageType::MsgTimeoutNow) ==> self.singleton_persisted()
        &&& m.msg_type == MessageType::MsgAppendResponse ==> m.index < u64::MAX && m.reject_hint < u64::MAX
            // [A3 pre-audit B4] a success response reports a position of this log
            // (raft-rs trusts the sender; the spec's LHandleAppendResponse needs it)
            && (!m.reject ==> m.index <= self.r.raft_log.spec_last_index())
        &&& (m.msg_type == MessageType::MsgRequestVoteResponse || m.msg_type == MessageType::MsgRequestPreVoteResponse)
            ==> self.index_headroom() && (self.r.state == StateRole::PreCandidate ==> self.r.term < u64::MAX - 1)
        // [A7 B24] a granted pre-vote answer carries no commit position (raft-rs builds it from a
        // default message); a pre-candidate that may win on this answer starts a real election
        // (headroom) and, as the sole voter, has its log persisted (B23)
        &&& (m.msg_type == MessageType::MsgRequestPreVoteResponse && !m.reject) ==> m.commit == 0 && m.commit_term == 0
        &&& (m.msg_type == MessageType::MsgRequestPreVoteResponse && self.r.state == StateRole::PreCandidate)
            ==> self.headroom() && self.singleton_persisted()
        // [fix F3] B25 deleted: a term-0 node does not send the refusal of a pre-vote (raft-rs #511)
        // [A7 B26] a PreVote asked from above this node's term carries no commit position
        // this node would adopt (its asker is at `m.term - 1`)
        &&& (m.msg_type == MessageType::MsgRequestPreVote && m.term > self.r.term + 1) ==> !self.would_commit_by_vote(m)
        &&& m.msg_type == MessageType::MsgPropose ==> self.r.raft_log.spec_last_index() + 1 + m.entries@.len() <= u64::MAX
        // [A10 B40] a snapshot is one the boundary admits (`snapshot_ok`): a real position
        // and term with a configuration (the wire half, decided here), its ghost prefix
        // describing it and its configuration the prefix's (the ghost half, the caller's:
        // the composition instantiates it from the sender's log)
        &&& m.msg_type == MessageType::MsgSnapshot ==> m.snapshot is Some
            && crate::ports::raftrs::coupling::snapshot_ok(self.universe(), self.c@, m.snapshot.unwrap())
        &&& m.msg_type == MessageType::MsgAppend ==> append_msg_wf(m)
            // [A3 pre-audit B10] a real term behind a non-zero prev (raft-rs's `term()`
            // answers 0 past the end, which would make a bogus prev "match" and then abort
            // in the append). [A7-5] B6 (one entry per message) is lifted: a k-entry append
            // is k spec steps (coupling.rs `ghost_accept_append`)
            && (m.index > 0 ==> m.log_term > 0)
            // [A3] and the dummy position 0 carries term 0 (what a leader sends;
            // raft-rs would reject a non-zero term there, the spec would not)
            && (m.index == 0 ==> m.log_term == 0)
            // [A10 B38] a prev at or beyond this node's commit index carries a term at least
            // the committed entry's (leader completeness): raft-rs's reject scan walks down
            // from prev while the terms exceed `log_term` and aborts if it walks into a
            // compacted position (a store keeps the term of its snapshot's position only)
            && (m.index >= self.r.raft_log.committed && self.r.raft_log.committed >= self.r.raft_log.spec_first_index()
                ==> self.r.raft_log.spec_term_at(self.r.raft_log.committed as int) <= m.log_term)
            // [fix F1 B50] an append overwrites nothing at or below the applied index (the applied
            // entries are committed, and a correct leader holds them); it binds only after a restart
            // with the applied index above the commit index, where the stale-append shortcut does
            // not cover the applied entries
            && (m.index >= self.r.raft_log.committed ==>
                forall|i: int| 0 <= i < m.entries@.len() && m.entries@[i].index <= self.r.raft_log.applied
                    ==> #[trigger] m.entries@[i].index <= self.r.raft_log.spec_last_index()
                        && self.r.raft_log.spec_match_term(m.entries@[i].index as int, m.entries@[i].term as int))
        // [fix F2] a read-index request without entries is dropped by the leader (its context is
        // the first entry): no condition
    }

    /// Creates a new raft for use on the node.
    // [port, A2 trusted] `new` stays external (`confchange::restore`, `?` on a
    // storage error). The contract records what the verified region relies on;
    // its assumptions: the stored hard state carries a term below u64::MAX and
    // `confchange::restore` leaves every progress well-formed.
    // [A3] The contract also records the start state the body establishes:
    // the log is the store's (empty unstable window), the node is a Follower,
    // and on a zero hard state with `applied == 0` the term, vote and commit
    // index are their initial values (`load_state` / `commit_apply` are
    // skipped). What `new_gated` in raw_node.rs turns into LInit.
    // [A11-2] Verified (trusted since A2): the restart path's aborts are discharged; the
    // pieces the body calls that would need a ghost coupling are the init-time variants
    // (`post_conf_change_at_start`, `applied_to_unchecked`, `reset_at_start`).
    #[allow(clippy::new_ret_no_self)]
    pub fn new(c: &Config, store: T, logger: &Logger) -> (r: Result<Self>)
        requires store.wf(), c.max_inflight_msgs <= usize::MAX / 2, c.applied < u64::MAX,
            c.election_tick <= usize::MAX / 2, // [A11-2] `max_election_tick` doubles it
            store.spec_first_index() - 1 == store.spec_snapshot_index(), // [A10] `RaftLog::new`
            // [A11] `load_state`'s abort: a stored commit index inside the stored log
            store.spec_hard_state() != (HardState { term: 0, vote: 0, commit: 0 }) ==>
                store.spec_first_index() - 1 <= store.spec_hard_state().commit <= store.spec_last_index(),
            store.spec_hard_state().term < u64::MAX,
        ensures r is Ok ==> {
            let n = r.unwrap();
            &&& n.wf()
            &&& n.r.id == c.id
            &&& n.r.state == StateRole::Follower
            &&& n.r.raft_log.store == store
            // [A11] a restart: the node starts from the stored hard state (`load_state`) and
            // the stored configuration (`confchange::restore`, as `restore_gated` says)
            &&& n.r.term == store.spec_hard_state().term
            &&& n.r.vote == store.spec_hard_state().vote
            &&& n.r.raft_log.committed == (if store.spec_hard_state() == (HardState { term: 0, vote: 0, commit: 0 }) { store.spec_first_index() - 1 } else { store.spec_hard_state().commit as int })
            &&& n.r.raft_log.persisted == store.spec_last_index()
            &&& n.prs.conf.voters.incoming_view() == store.spec_conf_state().voters@.to_set()
            &&& n.prs.conf.voters.outgoing_view() == store.spec_conf_state().voters_outgoing@.to_set()
            &&& n.prs.conf.learners@ == store.spec_conf_state().learners@.to_set()
            &&& n.prs.conf.learners_next@ == store.spec_conf_state().learners_next@.to_set()
            &&& n.prs.conf.auto_leave == store.spec_conf_state().auto_leave
            &&& n.prs.conf_shape_ok()
            &&& n.r.promotable == (store.spec_conf_state().voters@.to_set().contains(c.id) || store.spec_conf_state().voters_outgoing@.to_set().contains(c.id))
            &&& n.r.leader_id == INVALID_ID
            &&& n.prs.votes@ == Map::<u64, bool>::empty()
            &&& n.r.raft_log.unstable.entries.len() == 0
            &&& n.r.raft_log.unstable.snapshot is None
            &&& n.r.raft_log.spec_last_index() == store.spec_last_index()
            // [A10] `RaftLog::new`: the window starts after the store, the persisted position is its end
            &&& n.r.raft_log.unstable.offset == store.spec_last_index() + 1
            &&& n.r.raft_log.persisted == store.spec_last_index()
            &&& n.r.raft_log.max_apply_unpersisted_log_limit == 0 // [A11-2] the closing `become_follower` zeroes it (raft-rs applies it at a leader)
            // [A3] the literal's fixed fields and the config it copies
            &&& n.msgs@.len() == 0
            &&& n.r.read_states@.len() == 0 // [A13 F2]
            &&& n.r.pending_request_snapshot == INVALID_INDEX
            &&& n.r.lead_transferee is None
            &&& n.r.pre_vote == c.pre_vote
            &&& n.r.check_quorum == c.check_quorum
            &&& n.r.max_msg_size == c.max_size_per_msg
            &&& n.r.skip_bcast_commit == c.skip_bcast_commit
            &&& n.r.batch_append == c.batch_append
            &&& n.r.disable_proposal_forwarding == c.disable_proposal_forwarding
            // [A3] `confchange::restore` gives every configured id a fresh
            // progress (`Progress::new`: no snapshot request)
            &&& n.prs.progress@.dom() == n.prs.conf.voters.incoming_view()
                + n.prs.conf.voters.outgoing_view() + n.prs.conf.learners@
            &&& forall|id: u64| #[trigger] n.prs.progress@.contains_key(id) ==>
                n.prs.progress@[id].pending_request_snapshot == INVALID_INDEX
                && n.prs.progress@[id].pending_snapshot == 0
                && n.prs.progress@[id].state == ProgressState::Probe
            &&& !n.prs.group_commit
            // [A3] the ghost fields start empty (coupling.rs)
            &&& n.log@@ == Seq::<GhostEntry>::empty()
            &&& n.votes_g() == Set::<int>::empty()
            &&& n.match_g() == Map::<u64, u64>::empty()
            &&& n.next_g() == Map::<u64, u64>::empty()
            &&& n.served_g() == Set::<int>::empty()
            &&& n.conf_g() == 0 // [A9]
            // [A8] the read bookkeeping starts empty, in the configured mode
            &&& n.r.read_only.len() == 0
            &&& n.r.read_only.wf()
            &&& n.r.read_only.option == c.read_only_option
            &&& (store.spec_hard_state() == (HardState { term: 0, vote: 0, commit: 0 }) ==> {
                &&& n.r.term == 0
                &&& n.r.vote == INVALID_ID
                &&& n.r.raft_log.committed == store.spec_first_index() - 1
                &&& n.prs.votes@ == Map::<u64, bool>::empty()
            })
            // [0b-1] the applied index the body sets: `commit_apply_internal(c.applied, true)` skips
            // the range check, so `applied` follows the config even past `committed`
            &&& c.applied == 0 ==> n.r.raft_log.applied == store.spec_first_index() - 1
            &&& c.applied > 0 ==> n.r.raft_log.applied == c.applied
        },
    {
        // [port, T3] the constructor's two `?`s as matches
        match c.validate() { Ok(()) => {}, Err(e) => { return Err(e); } }
        let logger = logger.new(o!("raft_id" => c.id));
        let raft_state = match store.initial_state() { Ok(rs) => rs, Err(e) => { return Err(e); } };
        let conf_state = &raft_state.conf_state;
        let voters = &conf_state.voters;
        let learners = &conf_state.learners;

        let mut r = Raft {
            prs: ProgressTracker::with_capacity(voters.len(), learners.len(), c.max_inflight_msgs),
            msgs: Vec::new(), // [port, T3] the literal's default values spelled out (a derived `Default` has no contract)
            log: Tracked(crate::protocol::ghost_log_handle::GLog::new(LConstants { servers: Set::empty(), init_config: Set::empty(), my_id: 0 })), // [A21] rebound to the node's constants by `RawNode::new`
            c: Ghost(LConstants { servers: Set::empty(), init_config: Set::empty(), my_id: 0 }),
            universe: Ghost(Set::empty()),
            tv: TvTrack { term: 0, vote: 0, pending: None }, // [fix F10] (B45) no Ready yet
            r: RaftCore {
                id: c.id,
                read_states: Vec::new(),
                raft_log: RaftLog::new(store, Logger::default(), c), // [port, T3] the unit logger's clone
                max_inflight: c.max_inflight_msgs,
                max_msg_size: c.max_size_per_msg,
                pending_request_snapshot: INVALID_INDEX,
                state: StateRole::Follower,
                promotable: false,
                check_quorum: c.check_quorum,
                pre_vote: c.pre_vote,
                read_only: ReadOnly::new(c.read_only_option),
                heartbeat_timeout: c.heartbeat_tick,
                election_timeout: c.election_tick,
                leader_id: INVALID_ID, // [port, T3]
                lead_transferee: None,
                term: 0, // [port, T3]
                election_elapsed: 0, // [port, T3]
                pending_conf_index: 0, // [port, T3]
                vote: INVALID_ID, // [port, T3]
                heartbeat_elapsed: 0, // [port, T3]
                randomized_election_timeout: 0, // [port, T3]
                min_election_timeout: c.min_election_tick(),
                max_election_timeout: c.max_election_tick(),
                skip_bcast_commit: c.skip_bcast_commit,
                batch_append: c.batch_append,
                logger,
                priority: c.priority,
                uncommitted_state: UncommittedState {
                    max_uncommitted_size: c.max_uncommitted_size as usize,
                    uncommitted_size: 0,
                    last_log_tail_index: 0,
                },
                max_committed_size_per_ready: c.max_committed_size_per_ready,
                disable_proposal_forwarding: c.disable_proposal_forwarding,
            },
        };
        proof { crate::protocol::ghost_log_handle::GLog::<crate::protocol::Raft::ghost_log::RaftP>::lemma_spec_of(Seq::empty(), LConstants { servers: Set::empty(), init_config: Set::empty(), my_id: 0 }); } // [A21] the fresh handle holds no record
        // [A11-2] a malformed configuration in the store is refused up front (raft-rs's
        // changer would refuse it entry by entry: `restore_gated`'s contract needs the shape)
        if !crate::ports::raftrs::coupling::cs_shape_check(conf_state) {
            return Err(Error::StoreInvalid); // [port, T3] the changer's refusal, decided before the restore
        }
        // [port, T3] through the gated wrapper, at the interim next index `reset_at_start` sets anyway
        // (raft-rs hands `last_index`, a 0 on an empty store that `Progress::wf` forbids; nothing reads it before the reset)
        match confchange::restore_gated(&mut r.prs, r.r.raft_log.last_index() + 1, conf_state) {
            Ok(()) => {}
            Err(e) => { return Err(e); }
        }
        let new_cs = r.post_conf_change_at_start(); // [port, T3] the constructor's `post_conf_change`
        if !crate::ports::raftrs::shims::raft_proto::conf_state_eq(&new_cs, conf_state) {
            fatal!(
                r.logger,
                "invalid restore: {:?} != {:?}",
                conf_state,
                new_cs
            );
        }

        let hs = raft_state.hard_state;
        if hs.term != 0 || hs.vote != 0 || hs.commit != 0 { // [port, T3] `!= HardState::default()`
            r.load_state(&raft_state.hard_state);
        }
        if c.applied > 0 {
            // at initialize, it is possible that applied_index > committed_index,
            // so we should skip the check at `commit_apply`.
            r.r.raft_log.applied_to_unchecked(c.applied); // [port, T3] `commit_apply_internal(c.applied, true)`: the check-free apply (its automatic-leave hook is a leader's)
        }
        r.reset_at_start(); // [port, T3] `become_follower(r.term, INVALID_ID)` on a fresh node
        proof {
            let cs = store.spec_conf_state();
            assert(r.wf());
            assert(r.r.raft_log.store == store);
            assert(r.r.term == store.spec_hard_state().term);
            assert(r.r.vote == store.spec_hard_state().vote);
            assert(r.r.raft_log.committed == (if store.spec_hard_state() == (HardState { term: 0, vote: 0, commit: 0 }) { store.spec_first_index() - 1 } else { store.spec_hard_state().commit as int }));
            assert(r.r.raft_log.persisted == store.spec_last_index());
            assert(r.prs.conf.voters.incoming_view() == cs.voters@.to_set());
            assert(r.prs.conf.voters.outgoing_view() == cs.voters_outgoing@.to_set());
            assert(r.prs.conf.learners@ == cs.learners@.to_set());
            assert(r.prs.conf.learners_next@ == cs.learners_next@.to_set());
            assert(r.prs.conf_shape_ok());
            assert(r.r.promotable == (cs.voters@.to_set().contains(c.id) || cs.voters_outgoing@.to_set().contains(c.id)));
            assert(r.prs.votes@ == Map::<u64, bool>::empty());
            assert(r.r.raft_log.unstable.entries.len() == 0 && r.r.raft_log.unstable.snapshot is None);
            assert(r.r.raft_log.spec_last_index() == store.spec_last_index());
            assert(r.r.raft_log.unstable.offset == store.spec_last_index() + 1);
            assert(r.msgs@.len() == 0);
            assert(r.prs.progress@.dom() == r.prs.conf.voters.incoming_view() + r.prs.conf.voters.outgoing_view() + r.prs.conf.learners@);
            assert(forall|id: u64| #[trigger] r.prs.progress@.contains_key(id) ==>
                r.prs.progress@[id].pending_request_snapshot == INVALID_INDEX
                && r.prs.progress@[id].pending_snapshot == 0
                && r.prs.progress@[id].state == ProgressState::Probe);
            assert(!r.prs.group_commit);
            assert(r.r.read_only.len() == 0 && r.r.read_only.wf() && r.r.read_only.option == c.read_only_option);
            assert(c.applied == 0 ==> r.r.raft_log.applied == store.spec_first_index() - 1);
            assert(c.applied > 0 ==> r.r.raft_log.applied == c.applied);
        }

        info!(
            r.logger,
            "newRaft";
            "term" => r.term,
            "commit" => r.raft_log.committed,
            "applied" => r.raft_log.applied,
            "last index" => r.raft_log.last_index(),
            "last term" => r.raft_log.last_term(),
            "peers" => ?r.prs.conf().voters,
        );
        Ok(r)
    }

    /// Sets priority of node.
    pub fn set_priority(&mut self, priority: i64)
        requires old(self).wf(),
        ensures self.wf(), *self == (Raft { r: RaftCore { priority: priority, ..old(self).r }, ..*old(self) }),
    {
        self.r.priority = priority;
    }

    /// Creates a new raft for use on the node with the default logger.
    ///
    /// The default logger is an `slog` to `log` adapter.
    #[allow(clippy::new_ret_no_self)]
    #[cfg(feature = "default-logger")]
    #[verifier::external_body] // [A2 R1] body not yet verified
    pub fn with_default_logger(c: &Config, store: T) -> Result<Self> {
        Self::new(c, store, &crate::ports::raftrs::default_logger())
    }

    /// Grabs an immutable reference to the store.
    #[inline]
    pub fn store(&self) -> (out: &T)
        ensures *out == self.r.raft_log.store,
    {
        &self.raft_log.store
    }

    /// Grabs a mutable reference to the store.
    #[inline]
    #[verifier::external_body] // [A2 R1] body not yet verified
    pub fn mut_store(&mut self) -> &mut T
        requires old(self).wf(),
        ensures self.wf(),
    {
        &mut self.r.raft_log.store
    }

    /// Grabs a reference to the snapshot
    #[inline]
    pub fn snap(&self) -> Option<&Snapshot> {
        self.raft_log.unstable.snapshot.as_ref()
    }

    /// Returns the number of pending read-only messages.
    #[inline]
    pub fn pending_read_count(&self) -> usize {
        self.read_only.pending_read_count()
    }

    /// Returns how many read states exist.
    #[inline]
    pub fn ready_read_count(&self) -> usize {
        self.read_states.len()
    }

    /// Returns a value representing the softstate at the time of calling.
    pub fn soft_state(&self) -> SoftState {
        SoftState {
            leader_id: self.leader_id,
            raft_state: self.state,
        }
    }

    /// Returns a value representing the hardstate at the time of calling.
    pub fn hard_state(&self) -> (hs: HardState)
        ensures hs == self.spec_hard_state(),
    {
        let mut hs = HardState::default();
        hs.term = self.term;
        hs.vote = self.vote;
        hs.commit = self.raft_log.committed;
        hs
    }

    /// [0b-0] `hard_state()` as a spec (what `RawNode::advance_append` compares).
    pub open spec fn spec_hard_state(&self) -> HardState {
        HardState { term: self.r.term, vote: self.r.vote, commit: self.r.raft_log.committed }
    }

    /// Returns whether the current raft is in lease.
    pub fn in_lease(&self) -> bool {
        self.state == StateRole::Leader && self.check_quorum
    }

    /// For testing leader lease
    #[doc(hidden)]
    pub fn set_randomized_election_timeout(&mut self, t: usize)
        requires old(self).wf(),
            old(self).r.min_election_timeout <= t < old(self).r.max_election_timeout, // [0b-0] the assertion below
        ensures self.wf(),
    {
        assert!(self.min_election_timeout <= t && t < self.max_election_timeout);
        self.r.randomized_election_timeout = t;
    }

    /// Fetch the length of the election timeout.
    pub fn election_timeout(&self) -> usize {
        self.election_timeout
    }

    /// Fetch the length of the heartbeat timeout
    pub fn heartbeat_timeout(&self) -> usize {
        self.heartbeat_timeout
    }

    /// Fetch the number of ticks elapsed since last heartbeat.
    pub fn heartbeat_elapsed(&self) -> usize {
        self.heartbeat_elapsed
    }

    /// Return the length of the current randomized election timeout.
    pub fn randomized_election_timeout(&self) -> usize {
        self.randomized_election_timeout
    }

    /// Set whether skip broadcast empty commit messages at runtime.
    #[inline]
    pub fn skip_bcast_commit(&mut self, skip: bool)
        requires old(self).inv(),
        ensures self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */, self.inv(), // [A9+] the flag is not modeled: skipping a broadcast is sending less
            *self == (Raft { r: RaftCore { skip_bcast_commit: skip, ..old(self).r }, ..*old(self) }),
    {
        self.r.skip_bcast_commit = skip;
        proof { assert(self.state_view() == old(self).state_view()); }
    }

    /// Set whether batch append msg at runtime.
    #[inline]
    pub fn set_batch_append(&mut self, batch_append: bool)
        requires old(self).wf(),
        ensures self.wf(),
    {
        self.r.batch_append = batch_append;
    }

    /// Configures group commit.
    ///
    /// If group commit is enabled, only logs replicated to at least two
    /// different groups are committed.
    ///
    /// You should use `assign_commit_groups` to configure peer groups.
    // [A7-3] group commit is inside the gate: the switch changes no modeled state;
    // the commit it may trigger closes LAdvanceCommitIndex as usual (its quorum
    // witness holds with or without group commit, `committed_index`)
    pub fn enable_group_commit(&mut self, enable: bool)
        requires old(self).inv(),
        ensures self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        let ghost pre = *self;
        self.mut_prs().enable_group_commit(enable);
        proof {
            assert(self.prs.progress@ == pre.prs.progress@);
            assert(self.match_view() =~= pre.match_view());
            assert(self.inv());
        }
        if StateRole::Leader == self.state && !enable && self.maybe_commit() {
            self.bcast_append();
        }
    }

    /// Whether enable group commit.
    pub fn group_commit(&self) -> (r: bool)
        ensures r == self.prs.group_commit,
    {
        self.prs().group_commit()
    }

    /// Assigns groups to peers.
    ///
    /// The tuple is (`peer_id`, `group_id`). `group_id` should be larger than 0.
    ///
    /// The group information is only stored in memory. So you need to configure
    /// it every time a raft state machine is initialized or a snapshot is applied.
    // [A7-3] verified. raft-rs asserts `group_id > 0` on every pair: with `abort`
    // as `requires false` that is an input contract of the API (B27).
    pub fn assign_commit_groups(&mut self, ids: &[(u64, u64)])
        requires old(self).inv(),
            forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i]).1 > 0, // [A7-3 B27]
        ensures self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        let ghost g0 = *self;
        // [port, T3] `for (peer_id, group_id) in ids` with `if let Some(pr) = get_mut(..)
        // else continue` as an index loop with a key check (mutable borrows in an
        // `if let` have no vstd model); one assignment per configured peer, as before
        let mut k: usize = 0;
        while k < ids.len()
            invariant
                k <= ids.len(), self.inv(),
                self.r == g0.r, self.msgs == g0.msgs, self.log == g0.log, self.c == g0.c, self.universe == g0.universe, self.tv == g0.tv, // [fix F10] (B45)
                self.votes_g() == g0.votes_g(), self.match_g() == g0.match_g(), self.next_g() == g0.next_g(), self.conf_g() == g0.conf_g(),
                self.prs.progress@.dom() == g0.prs.progress@.dom(),
                self.prs == (ProgressTracker { progress: self.prs.progress, ..g0.prs }),
                forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i]).1 > 0,
            decreases ids.len() - k,
        {
            let (peer_id, group_id) = ids[k];
            k += 1;
            assert!(group_id > 0);
            if self.prs.progress.contains_key(&peer_id) {
                let ghost pre = *self;
                let pr = self.mut_prs().get_mut(peer_id).unwrap();
                pr.commit_group_id = group_id;
                proof { Self::lemma_inv_after_group_change(&pre, self, peer_id); }
            }
        }
        if StateRole::Leader == self.state && self.group_commit() && self.maybe_commit() {
            self.bcast_append();
        }
    }

    /// Removes all commit group configurations.
    // [A7-3] verified
    pub fn clear_commit_group(&mut self)
        requires old(self).inv(),
        ensures self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        // [port, T3] `for (_, pr) in self.mut_prs().iter_mut()` as a key-snapshot
        // loop with `get_mut` (mutable iteration has no vstd model)
        let ghost g0 = *self;
        let ids = crate::ports::raftrs::shims::keys_of(&self.prs.progress);
        for k in 0..ids.len()
            invariant
                self.inv(),
                self.r == g0.r, self.msgs == g0.msgs, self.log == g0.log, self.c == g0.c, self.universe == g0.universe, self.tv == g0.tv, // [fix F10] (B45)
                self.votes_g() == g0.votes_g(), self.match_g() == g0.match_g(), self.next_g() == g0.next_g(), self.conf_g() == g0.conf_g(),
                self.prs.progress@.dom() == g0.prs.progress@.dom(),
                self.prs == (ProgressTracker { progress: self.prs.progress, ..g0.prs }),
                ids@.to_set() == g0.prs.progress@.dom(),
        {
            let id = ids[k];
            proof { assert(ids@.contains(id)); assert(ids@.to_set().contains(id)); }
            let ghost pre = *self;
            let pr = self.mut_prs().get_mut(id).unwrap();
            pr.commit_group_id = 0;
            proof { Self::lemma_inv_after_group_change(&pre, self, id); }
        }
    }

    /// Checks whether the raft group is using group commit and consistent
    /// over group.
    ///
    /// If it can't get a correct answer, `None` is returned.
    // [A7-3] verified: a pure read (the tracker's `maximal_committed_index` leaves it as it is)
    pub fn check_group_commit_consistent(&mut self) -> Option<bool>
        requires old(self).inv(),
        ensures self.inv(), *self == *old(self),
    {
        if self.state != StateRole::Leader {
            return None;
        }
        // Previous leader may have reach consistency already.
        //
        // check applied_index instead of committed_index to avoid pending conf change.
        if !self.apply_to_current_term() {
            return None;
        }
        let (index, use_group_commit) = self.mut_prs().maximal_committed_index();
        debug!(
            self.logger,
            "check group commit consistent";
            "index" => index,
            "use_group_commit" => use_group_commit,
            "committed" => self.raft_log.committed
        );
        Some(use_group_commit && index == self.raft_log.committed)
    }

    /// Checks if logs are committed to its term.
    ///
    /// The check is useful usually when raft is leader.
    pub fn commit_to_current_term(&self) -> (r: bool)
        requires self.wf(),
        ensures
            // [A8] the committed entry is one of this term (LReadRequest's
            // `committed_at_current_term`; at commit 0 the dummy term 0 is compared)
            r == (if self.r.raft_log.committed == 0 { self.r.term == 0 }
                  else { self.r.raft_log.spec_term_at(self.r.raft_log.committed as int) == self.r.term as int }),
    {
        proof { self.r.raft_log.lemma_match_exact_from_commit(self.r.raft_log.committed as int); } // [A10]
        // [port, T3] `is_ok_and(closure)` as a match
        match self.raft_log.term(self.raft_log.committed) { Ok(t) => t == self.term, Err(_) => false }
    }

    /// Checks if logs are applied to current term.
    pub fn apply_to_current_term(&self) -> bool
        requires self.wf(),
    {
        // [port, T3] `is_ok_and(closure)` as a match
        match self.raft_log.term(self.raft_log.applied) { Ok(t) => t == self.term, Err(_) => false }
    }

    /// Set `max_committed_size_per_ready` to `size`.
    pub fn set_max_committed_size_per_ready(&mut self, size: u64)
        requires old(self).wf(),
        ensures self.wf(),
    {
        self.r.max_committed_size_per_ready = size;
    }

    /// Set whether or not `check_quorum`.
    pub fn set_check_quorum(&mut self, check_quorum: bool)
        requires old(self).wf(),
        ensures self.wf(),
    {
        self.r.check_quorum = check_quorum;
    }

    /// Set the maximum limit that applied index can be ahead of persisted index.
    // [A12 B48] the host sets it at a leader (raft-rs's scope: the library zeroes it on
    // demotion) with no snapshot pending (a leader has none: B23); `ready()`'s "has snapshot
    // but also has committed entries" assertion rests on it
    pub fn set_max_apply_unpersisted_log_limit(&mut self, limit: u64)
        requires old(self).inv(), old(self).r.state == StateRole::Leader, old(self).r.raft_log.unstable.snapshot is None,
        ensures self.inv(),
            *self == (Raft { r: RaftCore { raft_log: RaftLog { max_apply_unpersisted_log_limit: limit, ..old(self).r.raft_log }, ..old(self).r }, ..*old(self) }),
    {
        let ghost rl0 = self.r.raft_log;
        self.r.raft_log.max_apply_unpersisted_log_limit = limit;
        proof {
            assert(self.r.raft_log.log_view_over(self.base()) =~= rl0.log_view_over(self.base()));
            assert(self.state_view() == replay(self.log@@));
            assert(self.inv());
        }
    }
}

/// [A3] The first-submission gate for API entry points that no verified
/// caller reaches (see raw_node.rs `outside_gate`).
pub open spec fn outside_gate() -> bool {
    false
}

/// [port, A3] The (pre-)vote message types: `send` requires their term to be
/// set by the caller and attaches this node's term to every other type.
pub open spec fn is_vote_msg_type(t: MessageType) -> bool {
    ||| t == MessageType::MsgRequestVote
    ||| t == MessageType::MsgRequestPreVote
    ||| t == MessageType::MsgRequestVoteResponse
    ||| t == MessageType::MsgRequestPreVoteResponse
}

pub open spec fn is_vote_request_type(t: MessageType) -> bool {
    ||| t == MessageType::MsgRequestVote
    ||| t == MessageType::MsgRequestPreVote
}

impl<T: Storage> RaftCore<T> {
    /// [port, A3] What `send` queues for `m`: the sender and the term filled
    /// in the way raft-rs does, the priority attached to vote requests.
    pub open spec fn spec_sent(&self, m: Message) -> Message {
        Message {
            from: if m.from == INVALID_ID { self.id } else { m.from },
            term: if is_vote_msg_type(m.msg_type) || m.msg_type == MessageType::MsgPropose
                || m.msg_type == MessageType::MsgReadIndex { m.term } else { self.term },
            deprecated_priority: if is_vote_request_type(m.msg_type) && self.priority > 0 { self.priority as u64 } else { m.deprecated_priority },
            priority: if is_vote_request_type(m.msg_type) { self.priority } else { m.priority },
            ..m
        }
    }

    /// [port, A3] An append this leader may put on the wire: the spec's
    /// `LSendAppendEntries` read on α (prev at `index`, at most one entry, the
    /// entry right after prev, the leader's own commit).
    pub open spec fn append_send_ok(&self, m: Message, to: u64) -> bool {
        &&& m.msg_type == MessageType::MsgAppend
        &&& m.to == to
        &&& m.from == self.id
        &&& m.term == self.term
        &&& m.commit == self.raft_log.committed
        &&& m.index <= self.raft_log.spec_last_index()
        &&& m.log_term as int == (if m.index == 0 { 0int } else { self.raft_log.spec_term_at(m.index as int) })
        // [A14 H3] prev is a position whose term the leader knows (`term` answered), and the
        // entries are positions it holds (the read was served from its window)
        &&& m.index >= 1 ==> self.raft_log.term_known(m.index as int)
        &&& m.entries@.len() > 0 ==> m.index + 1 >= self.raft_log.spec_first_index()
        // [A7-5 BR1] the entries are the log's, contiguous from prev + 1 (any count)
        &&& m.index + m.entries@.len() <= self.raft_log.spec_last_index()
        &&& forall|i: int| 0 <= i < m.entries@.len() ==> (#[trigger] m.entries@[i]).index == m.index + 1 + i
        &&& forall|i: int| 0 <= i < m.entries@.len() ==> {
            &&& (#[trigger] m.entries@[i]).term as int == self.raft_log.spec_term_at(m.index + 1 + i)
            &&& m.entries@[i].data@ == self.raft_log.spec_data_at(m.index + 1 + i)
            &&& m.entries@[i].entry_type == self.raft_log.spec_type_at(m.index + 1 + i)
        }
        // an empty append is only ever sent at the end of the log
        &&& m.entries@.len() == 0 ==> m.index == self.raft_log.spec_last_index()
    }

    /// [port, A3] A heartbeat this leader may put on the wire: no entry, prev
    /// 0/0, the commit clamped to the follower's matched position.
    pub open spec fn heartbeat_send_ok(&self, m: Message, to: u64, matched: u64) -> bool {
        &&& m.msg_type == MessageType::MsgHeartbeat
        &&& m.to == to
        &&& m.from == self.id
        &&& m.term == self.term
        &&& m.commit == (if matched < self.raft_log.committed { matched } else { self.raft_log.committed })
        &&& m.index == 0
        &&& m.log_term == 0
        &&& m.entries@.len() == 0
    }

    // send persists state to stable storage and then sends to its mailbox.
    fn send(&mut self, mut m: Message, msgs: &mut Vec<Message>)
        requires
            // [0b-0] raft-rs's two `fatal!`s below: a (pre-)campaign message carries a
            // term, nothing else does
            is_vote_msg_type(m.msg_type) ==> m.term != 0,
            !is_vote_msg_type(m.msg_type) ==> m.term == 0,
        ensures
            *self == *old(self),
            msgs@ == old(msgs)@.push(self.spec_sent(m)),
    {
        debug!(
            self.logger,
            "Sending from {from} to {to}",
            from = self.id,
            to = m.to;
            "msg" => ?m,
        );
        if m.from == INVALID_ID {
            m.from = self.id;
        }
        if m.get_msg_type() == MessageType::MsgRequestVote
            || m.get_msg_type() == MessageType::MsgRequestPreVote
            || m.get_msg_type() == MessageType::MsgRequestVoteResponse
            || m.get_msg_type() == MessageType::MsgRequestPreVoteResponse
        {
            if m.term == 0 {
                // All {pre-,}campaign messages need to have the term set when
                // sending.
                // - MsgVote: m.Term is the term the node is campaigning for,
                //   non-zero as we increment the term when campaigning.
                // - MsgVoteResp: m.Term is the new r.Term if the MsgVote was
                //   granted, non-zero for the same reason MsgVote is
                // - MsgPreVote: m.Term is the term the node will campaign,
                //   non-zero as we use m.Term to indicate the next term we'll be
                //   campaigning for
                // - MsgPreVoteResp: m.Term is the term received in the original
                //   MsgPreVote if the pre-vote was granted, non-zero for the
                //   same reasons MsgPreVote is
                fatal!(
                    self.logger,
                    "term should be set when sending {:?}",
                    m.get_msg_type()
                );
            }
        } else {
            if m.term != 0 {
                fatal!(
                    self.logger,
                    "term should not be set when sending {:?} (was {})",
                    m.get_msg_type(),
                    m.term
                );
            }
            // do not attach term to MsgPropose, MsgReadIndex
            // proposals are a way to forward to the leader and
            // should be treated as local message.
            // MsgReadIndex is also forwarded to leader.
            if m.get_msg_type() != MessageType::MsgPropose
                && m.get_msg_type() != MessageType::MsgReadIndex
            {
                m.term = self.term;
            }
        }
        if m.get_msg_type() == MessageType::MsgRequestVote
            || m.get_msg_type() == MessageType::MsgRequestPreVote
        {
            if self.priority > 0 {
                m.deprecated_priority = self.priority as u64;
            }
            m.priority = self.priority;
        }
        msgs.push(m);
    }

    // [A10] Verified: the snapshot sent is this node's (`RaftLog::snapshot`, a
    // committed prefix of its log with its ghost prefix); the follower's progress
    // enters the snapshot state at its position. The message's type is set before
    // a refusal is decided (raft-rs), so a refused message is not restored.
    fn prepare_send_snapshot(&mut self, m: &mut Message, pr: &mut Progress, to: u64, Ghost(base): Ghost<Seq<LLogEntry>>) -> (r: bool) // [A14 H3] `base`: the replayed log, for the snapshot's ghost prefix
        requires old(self).wf(), old(pr).wf(),
            old(pr).pending_request_snapshot == INVALID_INDEX,
            old(self).store_hs_core_ok(),
            // the snapshot is at a real position: a pending one is, and the store's is
            // when the window starts above 1 (the store keeps its commit above the window's start)
            old(self).raft_log.unstable.snapshot is Some || old(self).raft_log.store.spec_first_index() >= 2,
        ensures *self == *old(self), pr.wf(),
            pr.matched == old(pr).matched, pr.next_idx == old(pr).next_idx,
            pr.pending_request_snapshot == old(pr).pending_request_snapshot,
            !r ==> *pr == *old(pr),
            r ==> {
                &&& m.msg_type == MessageType::MsgSnapshot
                &&& m.snapshot is Some
                &&& *m == (Message { msg_type: MessageType::MsgSnapshot, snapshot: m.snapshot, ..*old(m) })
                &&& pr.state == ProgressState::Snapshot
                &&& pr.pending_snapshot == m.snapshot.unwrap().spec_metadata().index
                &&& self.snapshot_payload_ok(m.snapshot.unwrap(), base)
            },
    {
        if !pr.recent_active {
            debug!(
                self.logger,
                "ignore sending snapshot to {} since it is not recently active",
                to;
            );
            return false;
        }

        m.set_msg_type(MessageType::MsgSnapshot);
        let snapshot_r = self.raft_log.snapshot(pr.pending_request_snapshot, to, Ghost(base));
        if let Err(e) = snapshot_r {
            if matches!(e, Error::Store(StorageError::SnapshotTemporarilyUnavailable)) { // [port, T3] `e == ..` (no spec for `Error`'s `==`)
                debug!(
                    self.logger,
                    "failed to send snapshot to {} because snapshot is temporarily \
                     unavailable",
                    to;
                );
                return false;
            }
            fatal!(self.logger, "unexpected error: {:?}", e);
        }
        let snapshot = snapshot_r.unwrap();
        if snapshot.get_metadata().index == 0 {
            fatal!(self.logger, "need non-empty snapshot");
        }
        let (sindex, sterm) = (snapshot.get_metadata().index, snapshot.get_metadata().term);
        m.set_snapshot(snapshot);
        debug!(
            self.logger,
            "[firstindex: {first_index}, commit: {committed}] sent snapshot[index: {snapshot_index}, term: {snapshot_term}] to {to}",
            first_index = self.raft_log.first_index(),
            committed = self.raft_log.committed,
            snapshot_index = sindex,
            snapshot_term = sterm,
            to = to;
            "progress" => ?pr,
        );
        pr.become_snapshot(sindex);
        debug!(
            self.logger,
            "paused sending replication messages to {}",
            to;
            "progress" => ?pr,
        );
        true
    }

    fn prepare_send_entries(
        &mut self,
        m: &mut Message,
        pr: &mut Progress,
        term: u64,
        ents: Vec<Entry>,
    )
        requires old(pr).wf(), ents.len() > 0 ==> ents@[ents.len() - 1].index < u64::MAX,
            // [0b-0] `Progress::update_state`'s contract (the caller has just seen `!is_paused()`)
            old(pr).state != ProgressState::Snapshot,
            old(pr).state == ProgressState::Replicate ==> !old(pr).ins.spec_full(),
        ensures
            *self == *old(self), pr.wf(),
            pr.matched == old(pr).matched,
            pr.pending_request_snapshot == old(pr).pending_request_snapshot,
            pr.pending_snapshot == old(pr).pending_snapshot,
            pr.state == old(pr).state,
            ents@.len() == 0 ==> *pr == *old(pr),
            ents@.len() > 0 ==> pr.next_idx == old(pr).next_idx || pr.next_idx == ents@.last().index + 1,
            *m == (Message {
                msg_type: MessageType::MsgAppend,
                index: (old(pr).next_idx - 1) as u64,
                log_term: term,
                entries: ents,
                commit: self.raft_log.committed,
                ..*old(m)
            }),
    {
        m.set_msg_type(MessageType::MsgAppend);
        m.index = pr.next_idx - 1;
        m.log_term = term;
        m.set_entries(ents); // [port, T2] `ents.into()`: already a Vec<Entry>
        m.commit = self.raft_log.committed;
        if !m.entries.is_empty() {
            let last = m.entries.last().unwrap().index;
            pr.update_state(last);
        }
    }

    #[verifier::external_body] // [A2 R1] body not yet verified
    // [port, T5] `msgs: &mut [Message]` as `&mut Vec<Message>` (the caller's type; no `&mut` slice coercion in Verus)
    fn try_batching(
        &mut self,
        to: u64,
        msgs: &mut Vec<Message>,
        pr: &mut Progress,
        ents: &mut Vec<Entry>,
    ) -> (r: bool)
        requires old(self).wf(), old(pr).wf(),
        ensures *self == *old(self), pr.wf(), !r ==> *ents == *old(ents),
    {
        // if MsgAppend for the receiver already exists, try_batching
        // will append the entries to the existing MsgAppend
        let mut is_batched = false;
        for msg in msgs {
            if msg.get_msg_type() == MessageType::MsgAppend && msg.to == to {
                if !ents.is_empty() {
                    if !util::is_continuous_ents(msg, ents) {
                        return is_batched;
                    }
                    let mut batched_entries: Vec<_> = msg.take_entries().into();
                    batched_entries.append(ents);
                    msg.set_entries(batched_entries.into());
                    let last_idx = msg.entries.last().unwrap().index;
                    pr.update_state(last_idx);
                }
                msg.commit = self.raft_log.committed;
                is_batched = true;
                break;
            }
        }
        is_batched
    }

    /// Sends an append RPC with new entries (if any) and the current commit index to the given
    /// peer.
    fn send_append(&mut self, to: u64, pr: &mut Progress, msgs: &mut Vec<Message>, Ghost(base): Ghost<Seq<LLogEntry>>)
        requires old(self).wf(), old(pr).wf(), old(self).send_pre(*old(pr)),
        ensures
            *self == *old(self), pr.wf(), self.send_post(*old(pr), *pr),
            msgs@.len() >= old(msgs)@.len(),
            msgs@.take(old(msgs)@.len() as int) == old(msgs)@,
            forall|i: int| old(msgs)@.len() <= i < msgs@.len() ==> (self.append_send_ok(#[trigger] msgs@[i], to) || self.snapshot_send_ok(msgs@[i], to, base)),
    {
        self.maybe_send_append(to, pr, true, msgs, Ghost(base));
        proof { assert(msgs@.take(old(msgs)@.len() as int) =~= old(msgs)@); }
    }

    /// [port, A3] What the append senders need of the leader and the
    /// follower's progress inside the gate.
    pub open spec fn send_pre(&self, pr: Progress) -> bool {
        &&& pr.pending_request_snapshot == INVALID_INDEX
        &&& pr.next_idx <= self.raft_log.spec_last_index() + 1
        &&& pr.pending_snapshot <= self.raft_log.spec_last_index()   // [A10]
        &&& !self.batch_append
        &&& self.store_hs_core_ok()   // [A10] what a snapshot send reads of the store
    }

    /// [port, A3] What they leave of it: the matched position is untouched,
    /// the next index stays inside the log; [A10] a snapshot sent is a
    /// committed position of the log (the store's snapshot).
    pub open spec fn send_post(&self, pr0: Progress, pr: Progress) -> bool {
        &&& pr.matched == pr0.matched
        &&& pr.pending_request_snapshot == INVALID_INDEX
        &&& pr.next_idx <= self.raft_log.spec_last_index() + 1
        &&& pr.pending_snapshot <= self.raft_log.spec_last_index()
    }

    /// [A10 B42] The store's persisted hard state is one this node handed out and
    /// the host persisted in Ready order: its commit is at most this node's, at
    /// most the store's last entry, below the unstable window (the entries up to
    /// it were persisted first), and at or above the store's snapshot and the
    /// window's start (the host compacts only up to what it applied, which it
    /// applied after persisting). What `RaftLog::snapshot` reads. A property of
    /// the host's writes: trusted, carried by the gate.
    pub open spec fn store_hs_core_ok(&self) -> bool {
        let rl = self.raft_log;
        let commit = rl.store.spec_hard_state().commit as int;
        &&& rl.store.spec_snapshot_index() <= commit
        &&& rl.store.spec_first_index() - 1 <= commit
        // [A13] the commit's entry is still stored, or is the snapshot's position (the host
        // compacts only up to what it applied): raft-rs's `snapshot` reads its term
        &&& (commit == rl.store.spec_snapshot_index() || rl.store.spec_first_index() <= commit)
        &&& commit <= rl.store.spec_last_index()
        &&& commit < rl.unstable.offset
        &&& commit <= rl.committed
    }

    /// [A10] A snapshot payload this node may send: at a real committed position
    /// of its log, with that entry's term, its ghost prefix the log up to it.
    /// [A14 H3] `base`: the replayed spec log (`Raft::base`), which the view reads at
    /// the compacted positions; the core has no ghost log, so the caller passes it.
    pub open spec fn snapshot_payload_ok(&self, s: Snapshot, base: Seq<LLogEntry>) -> bool {
        let index = s.spec_metadata().index as int;
        &&& s.prefix_ok()
        &&& 1 <= index <= self.raft_log.committed
        &&& index <= self.raft_log.spec_last_index()
        &&& s.spec_metadata().term as int == self.raft_log.spec_term_at(index)
        &&& s.prefix@ == self.raft_log.log_view_over(base).take(index)
    }

    /// [A10] A snapshot message this leader may put on the wire: the spec's
    /// `LSendSnapshot` read on α (`snapshot_payload_ok`).
    pub open spec fn snapshot_send_ok(&self, m: Message, to: u64, base: Seq<LLogEntry>) -> bool {
        &&& m.msg_type == MessageType::MsgSnapshot
        &&& m.to == to
        &&& m.from == self.id
        &&& m.term == self.term
        &&& m.snapshot is Some
        &&& self.snapshot_payload_ok(m.snapshot.unwrap(), base)
    }

    // [port, A2] termination of the send loop is not proved (it stops when the
    // follower's window is full or the log is exhausted; raft-rs relies on the same)
    #[verifier::exec_allows_no_decreases_clause]
    fn send_append_aggressively(&mut self, to: u64, pr: &mut Progress, msgs: &mut Vec<Message>, Ghost(base): Ghost<Seq<LLogEntry>>)
        requires old(self).wf(), old(pr).wf(), old(self).send_pre(*old(pr)),
        ensures
            *self == *old(self), pr.wf(), self.send_post(*old(pr), *pr),
            msgs@.len() >= old(msgs)@.len(),
            msgs@.take(old(msgs)@.len() as int) == old(msgs)@,
            forall|i: int| old(msgs)@.len() <= i < msgs@.len() ==> (self.append_send_ok(#[trigger] msgs@[i], to) || self.snapshot_send_ok(msgs@[i], to, base)),
    {
        // If we have more entries to send, send as many messages as we
        // can (without sending empty messages for the commit index)
        loop
            invariant
                self.wf(), pr.wf(), *self == *old(self), self.send_post(*old(pr), *pr), self.send_pre(*pr),
                msgs@.len() >= old(msgs)@.len(),
                msgs@.take(old(msgs)@.len() as int) == old(msgs)@,
                forall|i: int| old(msgs)@.len() <= i < msgs@.len() ==> (self.append_send_ok(#[trigger] msgs@[i], to) || self.snapshot_send_ok(msgs@[i], to, base)),
        {
            let ghost ms0 = msgs@;
            let sent = self.maybe_send_append(to, pr, false, msgs, Ghost(base));
            proof {
                assert(msgs@.take(old(msgs)@.len() as int) =~= old(msgs)@);
                assert forall|i: int| old(msgs)@.len() <= i < msgs@.len() implies (self.append_send_ok(#[trigger] msgs@[i], to) || self.snapshot_send_ok(msgs@[i], to, base)) by {
                    if i < ms0.len() {
                        assert(msgs@.take(ms0.len() as int)[i] == msgs@[i]);
                    }
                }
            }
            // [port, T3] `while cond {}` as `loop { if !cond { break } }`
            // (the ghost bookkeeping between the call and the test)
            if !sent {
                break;
            }
        }
    }

    /// Sends an append RPC with new entries to the given peer,
    /// if necessary. Returns true if a message was sent. The allow_empty
    /// argument controls whether messages with no entries will be sent
    /// ("empty" messages are useful to convey updated Commit indexes, but
    /// are undesirable when we're sending multiple messages in a batch).
    fn maybe_send_append(
        &mut self,
        to: u64,
        pr: &mut Progress,
        allow_empty: bool,
        msgs: &mut Vec<Message>,
        Ghost(base): Ghost<Seq<LLogEntry>>, // [A14 H3]
    ) -> (r: bool)
        requires old(self).wf(), old(pr).wf(), old(self).send_pre(*old(pr)),
        ensures
            *self == *old(self), pr.wf(), self.send_post(*old(pr), *pr),
            msgs@.len() == old(msgs)@.len() + (if r { 1int } else { 0int }),
            msgs@.take(old(msgs)@.len() as int) == old(msgs)@,
            r ==> (self.append_send_ok(msgs@.last(), to) || self.snapshot_send_ok(msgs@.last(), to, base)), // [A10]
    {
        if pr.is_paused() {
            trace!(
                self.logger,
                "Skipping sending to {to}, it's paused",
                to = to;
                "progress" => ?pr,
            );
            return false;
        }
        let mut m = Message::default();
        m.to = to;
        let ghost mut is_snap: bool = false; // [A10] which of the two sends this is
        if pr.pending_request_snapshot != INVALID_INDEX {
            // Check pending request snapshot first to avoid unnecessary loading entries.
            if !self.prepare_send_snapshot(&mut m, pr, to, Ghost(base)) {
                return false;
            }
            proof { is_snap = true; }
        } else {
            // [port, A3 T3] `entries(.., self.max_msg_size, ..)` through the
            // `Option`-typed twin, so the one-entry bound is in the contract
            let ents = self.raft_log.entries_opt(
                pr.next_idx,
                Some(self.max_msg_size),
                GetEntriesContext(GetEntriesFor::SendAppend {
                    to,
                    term: self.term,
                    aggressively: !allow_empty,
                }),
            );
            // [port, T3] `ents.as_ref().map_or(true, |e| e.is_empty())` as a match
            if !allow_empty && (match &ents { Ok(e) => e.is_empty(), Err(_) => true }) {
                return false;
            }
            let term = self.raft_log.term(pr.next_idx - 1);
            let ghost term_g = term;
            let ghost ents_g = ents;
            match (term, ents) {
                (Ok(term), Ok(mut ents)) => {
                    proof {
                        // [A10] the read was served, so the follower's next position sits inside
                        // the window: the term read for prev is the log's (or 0 at the dummy 0)
                        let idx = pr.next_idx - 1;
                        assert(self.raft_log.spec_first_index() <= idx + 1 || idx + 1 > self.raft_log.spec_last_index());
                        if idx >= 1 {
                            assert(self.raft_log.term_answered(idx));
                            assert(self.raft_log.term_known(idx));
                            assert(term as int == self.raft_log.spec_term_at(idx));
                        }
                    }
                    if self.batch_append && self.try_batching(to, msgs, pr, &mut ents) {
                        return true;
                    }
                    self.prepare_send_entries(&mut m, pr, term, ents)
                }
                (_, Err(Error::Store(StorageError::LogTemporarilyUnavailable))) => {
                    // wait for storage to fetch entries asynchronously
                    return false;
                }
                _ => {
                    // send snapshot if we failed to get term or entries.
                    proof {
                        // [A10] a failed read means the follower's next position was compacted
                        // away (the window starts above 1), so the store's commit is a real
                        // position: what `prepare_send_snapshot` needs (its "non-empty" abort)
                        self.raft_log.store.lemma_index_facts();
                        if term_g is Err {
                            assert(!self.raft_log.term_answered(old(pr).next_idx - 1));
                        }
                        assert(self.raft_log.unstable.snapshot is Some || self.raft_log.store.spec_first_index() >= 2);
                    }
                    if !self.prepare_send_snapshot(&mut m, pr, to, Ghost(base)) {
                        return false;
                    }
                    proof { is_snap = true; }
                }
            }
        }
        proof {
            if is_snap {
                assert(m.msg_type == MessageType::MsgSnapshot);
            } else {
                assert(m.msg_type == MessageType::MsgAppend);
                assert(m.index == old(pr).next_idx - 1);
                assert(m.entries@.len() == 0 ==> old(pr).next_idx > self.raft_log.spec_last_index());
            }
            assert(m.from == INVALID_ID);
            assert(m.term == 0);
            assert(m.to == to);
            if is_snap {
                assert(m.snapshot is Some);
                assert(self.snapshot_payload_ok(m.snapshot.unwrap(), base));
            }
        }
        self.send(m, msgs);
        proof {
            assert(msgs@.take(old(msgs)@.len() as int) =~= old(msgs)@);
            assert(msgs@.last() == self.spec_sent(m));
            assert(msgs@.last().from == self.id);
            assert(msgs@.last().term == self.term);
            assert(msgs@.last().entries@ == m.entries@);
            assert(msgs@.last().to == to);
            if is_snap {
                assert(msgs@.last().msg_type == MessageType::MsgSnapshot);
                assert(msgs@.last().snapshot == m.snapshot);
                assert(self.snapshot_send_ok(msgs@.last(), to, base));
            } else {
                assert(msgs@.last().msg_type == MessageType::MsgAppend);
                assert(self.append_send_ok(msgs@.last(), to));
            }
        }
        true
    }

    // send_heartbeat sends an empty MsgAppend
    fn send_heartbeat(
        &mut self,
        to: u64,
        pr: &Progress,
        ctx: Option<Vec<u8>>,
        msgs: &mut Vec<Message>,
    )
        ensures
            *self == *old(self),
            msgs@.len() == old(msgs)@.len() + 1,
            msgs@.take(old(msgs)@.len() as int) == old(msgs)@,
            self.heartbeat_send_ok(msgs@.last(), to, pr.matched),
            // [A8] the read context it carries
            msgs@.last().context@ == (match ctx { Some(c) => c@, None => Seq::<u8>::empty() }),
    {
        // Attach the commit as min(to.matched, self.raft_log.committed).
        // When the leader sends out heartbeat message,
        // the receiver(follower) might not be matched with the leader
        // or it might not have all the committed entries.
        // The leader MUST NOT forward the follower's commit to
        // an unmatched index.
        let mut m = Message::default();
        m.to = to;
        m.set_msg_type(MessageType::MsgHeartbeat);
        let commit = cmp::min(pr.matched, self.raft_log.committed);
        m.commit = commit;
        if let Some(context) = ctx {
            m.set_context(context); // [port, T3] `context.into()` (Arc::from has no vstd spec)
        }
        self.send(m, msgs);
        proof { assert(msgs@.take(old(msgs)@.len() as int) =~= old(msgs)@); }
    }
}

impl<T: Storage> Raft<T> {
    /// Get the inflight buffer size.
    #[verifier::external_body] // [A2 R1] body not yet verified
    pub fn inflight_buffers_size(&self) -> usize {
        let mut total_size = 0;
        for (_, pr) in self.prs().iter() {
            total_size += pr.ins.buffer_capacity() * std::mem::size_of::<u64>();
        }
        total_size
    }

    /// Sends an append RPC with new entries (if any) and the current commit index to the given
    /// peer.
    // [A3] The leader's sends are `LSendAppendEntries` segments of their own
    // (coupling.rs `ghost_emit`); the caller's invariant is kept.
    pub fn send_append(&mut self, to: u64)
        requires old(self).inv(), old(self).r.state == StateRole::Leader, old(self).prs.progress@.contains_key(to), to != old(self).r.id,
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), // [A19]
            self.inv(), self.r == old(self).r, self.prs.progress@.dom() == old(self).prs.progress@.dom(), self.prs.conf == old(self).prs.conf,
            Self::same_ghost(old(self), self), replay(self.log@@) == replay(old(self).log@@),
    {
        let ghost pre = *self;
        let pr = self.prs.get_mut(to).unwrap();
        let ghost base = replay(self.log@@).log; // (`self.base()`, spelled on the field: `pr` borrows `self.prs`)
        self.r.send_append(to, pr, &mut self.msgs, Ghost(base));
        proof {
            ProgressTracker::lemma_wf_insert(old(self).prs, self.prs, to, self.prs.progress@[to]);
            Self::lemma_after_send(&pre, self, to);
            assert(self.inv_but_wire());
            assert forall|i: int| pre.msgs@.len() <= i < self.msgs@.len() implies self.leader_send_ok(#[trigger] self.msgs@[i]) by {
                assert(self.r.append_send_ok(self.msgs@[i], to) || self.r.snapshot_send_ok(self.msgs@[i], to, self.base()));
            }
        }
        self.ghost_emit(Ghost(pre));
    }

    pub(super) fn send_append_aggressively(&mut self, to: u64)
        requires old(self).inv(), old(self).r.state == StateRole::Leader, old(self).prs.progress@.contains_key(to), to != old(self).r.id,
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), // [A19]
            self.inv(), self.r == old(self).r, self.prs.progress@.dom() == old(self).prs.progress@.dom(), self.prs.conf == old(self).prs.conf,
            Self::same_ghost(old(self), self), replay(self.log@@) == replay(old(self).log@@),
    {
        let ghost pre = *self;
        let pr = self.prs.get_mut(to).unwrap();
        let ghost base = replay(self.log@@).log; // (`self.base()`, spelled on the field: `pr` borrows `self.prs`)
        self.r.send_append_aggressively(to, pr, &mut self.msgs, Ghost(base));
        proof {
            ProgressTracker::lemma_wf_insert(old(self).prs, self.prs, to, self.prs.progress@[to]);
            Self::lemma_after_send(&pre, self, to);
            assert(self.inv_but_wire());
            assert forall|i: int| pre.msgs@.len() <= i < self.msgs@.len() implies self.leader_send_ok(#[trigger] self.msgs@[i]) by {
                assert(self.r.append_send_ok(self.msgs@[i], to) || self.r.snapshot_send_ok(self.msgs@[i], to, self.base()));
            }
        }
        self.ghost_emit(Ghost(pre));
    }

    /// Sends RPC, with entries to all peers that are not up-to-date
    /// according to the progress recorded in r.prs().
    pub fn bcast_append(&mut self)
        requires old(self).inv(), old(self).r.state == StateRole::Leader,
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.inv(), self.r == old(self).r, self.prs.progress@.dom() == old(self).prs.progress@.dom(), self.prs.conf == old(self).prs.conf,
            Self::same_ghost(old(self), self), replay(self.log@@) == replay(old(self).log@@),
    {
        let self_id = self.id;
        // [port, T3] `iter_mut().filter(..).for_each(..)` as a key-snapshot loop
        // with `get_mut` (mutable iteration has no vstd model)
        let ids = crate::ports::raftrs::shims::keys_of(&self.prs.progress);
        for k in 0..ids.len()
            invariant
                self.inv(),
                self.r == old(self).r,
                self.r.state == StateRole::Leader,
                self_id == self.r.id,
                self.prs.progress@.dom() == old(self).prs.progress@.dom(),
                self.prs.conf == old(self).prs.conf,
                Self::same_ghost(old(self), self),
                replay(self.log@@) == replay(old(self).log@@),
                ids@.to_set() == old(self).prs.progress@.dom(),
                log_grows(old(self).log@@, self.log@@), // [A19]
                crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@),
        {
            let id = ids[k];
            if id != self_id {
                proof { assert(ids@.contains(id)); assert(self.prs.progress@.contains_key(id)); }
                let ghost prs0 = self.prs;
                let ghost pre = *self;
                let pr = self.prs.get_mut(id).unwrap();
                let ghost base = replay(self.log@@).log; // (`self.base()`, spelled on the field: `pr` borrows `self.prs`)
                self.r.send_append(id, pr, &mut self.msgs, Ghost(base));
                proof {
                    ProgressTracker::lemma_wf_insert(prs0, self.prs, id, self.prs.progress@[id]);
                    Self::lemma_after_send(&pre, self, id);
                    assert(self.inv_but_wire());
                    assert forall|i: int| pre.msgs@.len() <= i < self.msgs@.len() implies self.leader_send_ok(#[trigger] self.msgs@[i]) by {
                        assert(self.r.append_send_ok(self.msgs@[i], id) || self.r.snapshot_send_ok(self.msgs@[i], id, self.base()));
                    }
                }
                self.ghost_emit(Ghost(pre));
            }
        }
    }

    /// Broadcasts heartbeats to all the followers if it's leader.
    pub fn ping(&mut self)
        requires old(self).inv(),
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        if self.state == StateRole::Leader {
            self.bcast_heartbeat();
        }
    }

    /// Sends RPC, without entries to all the peers.
    pub fn bcast_heartbeat(&mut self)
        requires old(self).inv(), old(self).r.state == StateRole::Leader,
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */, self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        let ctx = self.read_only.last_pending_request_ctx();
        proof {
            // [A8] the newest pending read's context is pending (LSendAppendEntries's read_ctx guard)
            if ctx is Some {
                let n = self.r.read_only.len();
                assert(self.r.read_only.ctx_at(n - 1) == ctx.unwrap()@);
                assert(self.r.read_only.has_ctx(ctx.unwrap()@));
                self.lemma_reads_view_pos(ctx.unwrap()@);
            }
        }
        self.bcast_heartbeat_with_ctx(ctx)
    }

    // [A3] Each heartbeat is an `LSendAppendEntries` segment of its own
    // (`ghost_emit`, the heartbeat form: prev 0/0, commit clamped to matched).
    fn bcast_heartbeat_with_ctx(&mut self, ctx: Option<Vec<u8>>)
        requires old(self).inv(), old(self).r.state == StateRole::Leader,
            // [A8] a context the heartbeats carry is a pending read's (LSendAppendEntries's read_ctx)
            ctx is Some ==> read_ctxs(old(self).reads_view()).contains(ctx_view(ctx.unwrap()@)),
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.inv(), self.r == old(self).r, self.prs == old(self).prs, (self.c == old(self).c && self.universe == old(self).universe),
            self.served_g() == old(self).served_g(), self.conf_g() == old(self).conf_g(),
    {
        let self_id = self.id;
        // [port, T3] `iter_mut().filter(..).for_each(..)` as a key-snapshot loop
        // (read-only here: `send_heartbeat` takes `&Progress`)
        let ids = crate::ports::raftrs::shims::keys_of(&self.prs.progress);
        for k in 0..ids.len()
            invariant
                self.inv(),
                self.r == old(self).r,
                self.r.state == StateRole::Leader,
                self_id == self.r.id,
                self.prs == old(self).prs,
                self.served_g() == old(self).served_g(), self.conf_g() == old(self).conf_g(),
                self.c == old(self).c, self.universe == old(self).universe,
                ids@.to_set() == old(self).prs.progress@.dom(),
                ctx is Some ==> read_ctxs(self.reads_view()).contains(ctx_view(ctx.unwrap()@)),
                log_grows(old(self).log@@, self.log@@), // [A19]
                crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@),
        {
            let id = ids[k];
            if id != self_id {
                proof { assert(ids@.contains(id)); assert(self.prs.progress@.contains_key(id)); }
                let ghost pre = *self;
                let pr = self.prs.get(id).unwrap();
                self.r.send_heartbeat(id, pr, ctx.clone(), &mut self.msgs);
                proof {
                    let x = self.msgs@.last();
                    assert(self.r.heartbeat_send_ok(x, id, pre.prs.progress@[id].matched));
                    assert(x.to == id);
                    assert(self.prs.progress@.contains_key(x.to));
                    assert(self.leader_send_ok(x));
                    assert(self.inv_but_wire());
                    assert forall|i: int| pre.msgs@.len() <= i < self.msgs@.len() implies self.leader_send_ok(#[trigger] self.msgs@[i]) by {
                        assert(self.msgs@[i] == self.msgs@.last());
                    }
                }
                self.ghost_emit(Ghost(pre));
            }
        }
    }

    /// Attempts to advance the commit index. Returns true if the commit index
    /// changed (in which case the caller should call `r.bcast_append`).
    // [A3] Closes LAdvanceCommitIndex in a Tick group of its own when the
    // quorum position moves the commit index (Set CommitIndex); the group is
    // opened before the write is attempted and rolled back when it is not.
    pub fn maybe_commit(&mut self) -> (r: bool)
        requires old(self).inv(), old(self).r.state == StateRole::Leader,
        ensures
            log_grows(old(self).log@@, self.log@@), // [A19] the log only grows
            crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), // [A19] IOMatch's receive half
            self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r == (RaftCore { raft_log: self.r.raft_log, ..old(self).r }),
            self.r.raft_log == (RaftLog { committed: self.r.raft_log.committed, ..old(self).r.raft_log }),
            self.prs.progress@.dom() == old(self).prs.progress@.dom(),
            self.prs.conf == old(self).prs.conf,
            Self::same_ghost(old(self), self),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
            self.log_view() == old(self).log_view(), // [A14 H3] the commit moves no entry, and the replay's log stays (the view reads it)
            // [B45] the commit counts the leader only up to its persisted index (Raft+'s commit guard)
            r ==> crate::protocol::Raft::crash::commit_quorum_plus(replay(old(self).log@@), old(self).c@,
                self.r.raft_log.committed as int, old(self).r.raft_log.persisted as int),
            self.r.raft_log.persisted == old(self).r.raft_log.persisted,
    {
        let ghost l0 = self.log@@;
        let ghost s0 = replay(self.log@@);
        let mci = self.mut_prs().maximal_committed_index().0;
        self.open_tick();
        if self.r.raft_log.maybe_commit(mci, self.r.term) {
            proof {
                assert(self.log_view() =~= s0.log);
            }
            // [experiment] the permission before the write is recorded: AdvanceCommitIndex, its one write, no message
            let ghost perm = RPerm { label: ActionLabel::AdvanceCommitIndex { new_commit_index: mci as int },
                post: app(s0, true, LogField::CommitIndex, LogValue::VInt(mci as int)), sends: Seq::<LRaftMessage>::empty() };
            proof {
                self.lemma_commit_quorum(mci);
                assert(commit_quorum_ok(s0, self.c@, mci as int));
                assert(LAdvanceCommitIndex(s0, perm.post, self.c@, mci as int, perm.sends));
                lemma_pre(perm, s0, true, LogField::CommitIndex, LogValue::VInt(mci as int), no_sets());
                lemma_no_sets(perm.post);
                assert(perm.sends.take(0) =~= perm.sends);
                self.log.borrow_mut().certify_with(perm, wr(true, LogField::CommitIndex, LogValue::VInt(mci as int), no_sets()));
            }
            self.ghost_set(Ghost(LogField::CommitIndex), Ghost(LogValue::VInt(mci as int)));
            proof {
                // [A9-2] the tracker's witnesses for both halves: a quorum of the applied configuration
                self.lemma_commit_quorum(mci);
                assert(commit_quorum_ok(s0, self.c@, mci as int));
                self.lemma_commit_quorum_plus(mci); // [B45]
                assert(crate::protocol::Raft::crash::commit_quorum_plus(s0, self.c@, mci as int, old(self).r.raft_log.persisted as int));
                assert(LAdvanceCommitIndex(s0, replay(self.log@@), self.c@, mci as int, seg_sends(self.log@@)));
                // [B45, R2' (e)] the leader counted up to its persisted index, which rests on the log (`persisted-rests`)
                assert(old(self).persisted_rests());
                assert(s0.commit_index == old(self).r.raft_log.committed as int);
                assert(s0.current_term == old(self).r.term as int);
                assert(s0.log == old(self).log_view());
                assert(seg_state(self.log@@) == s0);
                assert(crate::ports::raftrs::certs::commit_witnessed(self.log@@, s0, self.c@, mci as int));
            }
            let ghost lc = self.log@@; // [B45, R2' (e)]
            self.close_seg_done(Ghost(perm));
            proof { crate::ports::raftrs::certs::lemma_commits_push_close(lc, self.c@, mci as int); }
            let (self_id, committed) = (self.id, self.raft_log.committed);
            let ghost prs0 = self.prs;
            let ghost pre = *self;
            // [A9 B35] the leader has a progress of its own: it is a voter (`gate_role`), i.e.
            // it has not applied its own removal (raft-rs aborts here otherwise, findings.md 6)
            proof { assert(self.prs.progress@.contains_key(self_id)); }
            self.mut_prs()
                .get_mut(self_id)
                .unwrap()
                .update_committed(committed);
            proof {
                ProgressTracker::lemma_wf_insert(prs0, self.prs, self_id, self.prs.progress@[self_id]);
                Self::lemma_after_send(&pre, self, self_id);
                assert(self.wire_ok());
                assert(self.inv());
                // [A14 H3] the replay's log is `s0`'s; the view over it is the old view
                assert(replay(self.log@@).log == s0.log);
                crate::ports::raftrs::raft_log::RaftLog::lemma_view_same(self.r.raft_log, old(self).r.raft_log, s0.log);
            }
            return true;
        }
        proof { assert(dangling_opener(self.log@@, l0)); }
        self.settle(Ghost(l0));
        false
    }

    /// Commit that the Raft peer has applied up to the given index.
    ///
    /// Registers the new applied index to the Raft log.
    ///
    /// # Hooks
    ///
    /// * Post: Checks to see if it's time to finalize a Joint Consensus state.
    #[inline]
    pub fn commit_apply(&mut self, applied: u64)
        requires
            old(self).inv(),
            // the automatic joint-config leave appends an entry (confchange gate)
            old(self).prs.conf.auto_leave && old(self).r.state == StateRole::Leader ==> old(self).index_headroom(),
            old(self).r.raft_log.applied <= applied, // [0b-0]
            applied <= old(self).r.raft_log.committed || applied == old(self).r.raft_log.applied, // [fix F1] a repeat is a no-op
            old(self).apply_ok(applied as int), // [A9]
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */, self.inv(), self.prs.conf == old(self).prs.conf, (self.c == old(self).c && self.universe == old(self).universe),
            crate::ports::raftrs::certs::marks_kept(old(self).log@@, self.log@@), // [A14 H2]
            self.r.raft_log.committed == old(self).r.raft_log.committed, self.r.raft_log.applied == (if applied == 0 { old(self).r.raft_log.applied } else { applied }), // [0b-0],
    {
        self.commit_apply_internal(applied, false)
    }

    /// Commit that the Raft peer has applied up to the given index.
    ///
    /// Registers the new applied index to the Raft log.
    /// if `skip_check` is true, will skip the applied_index check, this is only
    /// used at initialization.
    ///
    /// # Hooks
    ///
    /// * Post: Checks to see if it's time to finalize a Joint Consensus state.
    // [A3] The applied index is unmarked (not spec state); the automatic
    // joint leave is outside the gate (`!auto_leave`).
    fn commit_apply_internal(&mut self, applied: u64, skip_check: bool)
        requires
            old(self).inv(),
            old(self).prs.conf.auto_leave && old(self).r.state == StateRole::Leader ==> old(self).index_headroom(),
            skip_check ==> applied < u64::MAX,
            // [0b-0] raft-rs's two checks: a non-zero initial applied index, and otherwise a
            // monotone apply that never runs past commit
            skip_check ==> applied > 0,
            !skip_check ==> old(self).r.raft_log.applied <= applied
                && (applied <= old(self).r.raft_log.committed || applied == old(self).r.raft_log.applied), // [fix F1]
            // [A9] the init path (`Raft::new`, outside the gate's construction): a follower, inside the log
            // ([fix F1] possibly above the commit index: `Config::applied`)
            skip_check ==> old(self).r.state == StateRole::Follower && applied <= old(self).r.raft_log.spec_last_index(),
            old(self).apply_ok(applied as int), // [A9] every configuration entry up to `applied` was applied
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */, self.inv(), self.prs.conf == old(self).prs.conf, (self.c == old(self).c && self.universe == old(self).universe),
            crate::ports::raftrs::certs::marks_kept(old(self).log@@, self.log@@), // [A14 H2]
            self.r.raft_log.committed == old(self).r.raft_log.committed, !skip_check ==> self.r.raft_log.applied == (if applied == 0 { old(self).r.raft_log.applied } else { applied }), // [0b-0],
    {
        let ghost pre = *self;
        let old_applied = self.raft_log.applied;
        if !skip_check {
            #[allow(deprecated)]
            self.r.raft_log.applied_to(applied);
        } else {
            // skip applied_index check at initialization.
            assert!(applied > 0);
            self.r.raft_log.applied_to_unchecked(applied);
        }
        proof {
            assert(self.log_view() =~= pre.log_view());
            assert(self.state_view() == pre.state_view());
            // [A9] the applied cursor moved: the host applied every configuration entry up
            // to it (`apply_ok`); a candidate's (applied, committed] only shrank
            let log = self.log_view();
            let a1 = self.r.raft_log.applied as int;
            assert(log_conf_free(log, self.conf_g(), a1));
            // [A10] the floor moved up with the applied cursor (covered by `apply_ok`), or
            // stayed where it was (covered by the gate before)
            let fl0 = pre.conf_applied_floor();
            let fl1 = self.conf_applied_floor();
            assert(log_conf_free(log, self.conf_g(), fl0));
            if fl1 <= fl0 {
                lemma_log_conf_free_sub(log, self.conf_g(), fl0, self.conf_g(), fl1);
            } else {
                assert(fl1 == a1);
            }
            assert(log_conf_free(log, self.conf_g(), fl1));
            assert(self.gate_base());
            assert(self.gate_role());
            assert(self.inv());
        }

        // TODO: it may never auto_leave if leader steps down before enter joint is applied.
        if self.prs.conf().auto_leave
            && old_applied <= self.pending_conf_index
            && applied >= self.pending_conf_index
            && self.state == StateRole::Leader
        {
            // If the current (and most recent, at least for this leader's term)
            // configuration should be auto-left, initiate that now. We use a
            // nil Data which unmarshals into an empty ConfChangeV2 and has the
            // benefit that appendEntry can never refuse it based on its size
            // (which registers as zero).
            let mut entry = Entry::default();
            entry.set_entry_type(EntryType::EntryConfChangeV2);

            // [A9-2] the automatic leave is `LProposeConfChange(LeaveJoint)`: the empty payload
            // decodes to a leave, legal because `auto_leave` is only set in a joint
            // configuration (the gate), and every configuration entry is applied
            // (`applied >= pending_conf_index`). [port, T3] `pending_conf_index` is set to the
            // entry's index before the append (raft-rs sets it after; same value), which is
            // where the leader's clause of the gate wants it.
            proof {
                axiom_spec_cc_v2_empty();
                let u = self.universe();
                let v = payload_cc(EntryType::EntryConfChangeV2, Seq::<u8>::empty()).unwrap();
                assert(v.transition == ConfChangeTransition::Auto && v.changes.len() == 0);
                lemma_gated_shapes_exclusive(v);
                assert(gated_entry(u, EntryType::EntryConfChangeV2, Seq::<u8>::empty()));
                assert(change_view(u, EntryType::EntryConfChangeV2, Seq::<u8>::empty()) == LConfChange::LeaveJoint);
                self.lemma_stable_iff();
                assert(change_legal(self.config_view(), self.outgoing_view(), LConfChange::LeaveJoint));
                assert(self.r.pending_conf_index <= self.r.raft_log.applied);
                self.lemma_confs_applied(replay(self.log@@));
            }
            let ghost pre_pend = *self;
            self.r.pending_conf_index = self.raft_log.last_index() + 1;
            proof {
                lemma_log_conf_free_sub(self.log_view(), pre_pend.r.pending_conf_index as int, self.r.raft_log.spec_last_index(),
                    self.r.pending_conf_index as int, self.r.raft_log.spec_last_index());
                assert(self.gate_role());
                assert(self.inv());
            }

            // append_entry will never refuse an empty
            if !self.append_entry(&mut vec![entry]) { // [port, T5] `&mut [entry]` as a Vec
                panic!("appending an empty EntryConfChangeV2 should never be dropped")
            }
            self.r.pending_conf_index = self.raft_log.last_index();
            info!(self.logger, "initiating automatic transition out of joint configuration"; "config" => ?self.prs.conf());
        }
    }

    /// [experiment] What a segment's permission still expects after `reset(term)`, given what it expected before:
    /// the writes `reset` records, in the order it records them, taken off the front.
    pub open spec fn reset_held(pre: &Raft<T>, term: u64) -> crate::ports::raftrs::coupling::Held {
        let o0 = pre.log@.held();
        let o1 = if pre.r.term != term {
            held_after(held_after(held_after(o0, true, LogField::CurrentTerm, LogValue::VInt(term as int)),
                true, LogField::HasVoted, LogValue::VBool(false)), true, LogField::VotedFor, LogValue::VInt(0int))
        } else { o0 };
        let o2 = held_after(o1, pre.votes_g() != Set::<int>::empty(), LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()));
        let o3 = held_after(o2, pre.reads_view() != Seq::<LReadReq>::empty(), LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty()));
        held_after(o3, pre.served_g() != Set::<int>::empty(), LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty()))
    }

    /// Every write `reset(term)` records is the next one the held permission lists: what `reset` requires.
    pub open spec fn reset_can(pre: &Raft<T>, term: u64) -> bool {
        let o0 = pre.log@.held();
        let t1 = held_after(o0, true, LogField::CurrentTerm, LogValue::VInt(term as int));
        let t2 = held_after(t1, true, LogField::HasVoted, LogValue::VBool(false));
        let t3 = held_after(t2, true, LogField::VotedFor, LogValue::VInt(0int));
        let o1 = if pre.r.term != term { t3 } else { o0 };
        let o2 = held_after(o1, pre.votes_g() != Set::<int>::empty(), LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()));
        let o3 = held_after(o2, pre.reads_view() != Seq::<LReadReq>::empty(), LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty()));
        &&& pre.r.term != term ==> t1 is Some && t2 is Some && t3 is Some
        &&& can(o1, pre.votes_g() != Set::<int>::empty(), LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()))
        &&& can(o2, pre.reads_view() != Seq::<LReadReq>::empty(), LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty()))
        &&& can(o3, pre.served_g() != Set::<int>::empty(), LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty()))
    }

    /// `become_follower(term, _)`'s writes are the next ones the held permission lists.
    pub open spec fn bf_can(pre: &Raft<T>, term: u64) -> bool {
        &&& Self::reset_can(pre, term)
        &&& can(Self::reset_held(pre, term), role_view(pre.r.state) != LServerRole::Follower, LogField::Role, LogValue::VRole(LServerRole::Follower))
    }

    /// `become_candidate`'s writes are the next ones the held permission lists.
    pub open spec fn bc_can(pre: &Raft<T>) -> bool {
        let h0 = Self::reset_held(pre, (pre.r.term + 1) as u64);
        let h1 = held_after(h0, true, LogField::HasVoted, LogValue::VBool(true));
        let h2 = held_after(h1, true, LogField::VotedFor, LogValue::VInt(rank(pre.universe(), pre.r.id)));
        &&& Self::reset_can(pre, (pre.r.term + 1) as u64)
        &&& h1 is Some && h2 is Some && held_after(h2, true, LogField::Role, LogValue::VRole(LServerRole::Candidate)) is Some
    }

    /// [experiment] The writes `reset(term)` records, in its order, before the writes `rest`: what a permission
    /// given before a `reset` lists for it.
    pub open spec fn reset_sets(p0: &Raft<T>, term: u64, rest: Sets) -> Sets {
        let tc = p0.r.term != term;
        let w3 = wr(p0.served_g() != Set::<int>::empty(), LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty()), rest);
        let w2 = wr(p0.reads_view() != Seq::<LReadReq>::empty(), LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty()), w3);
        let w1 = wr(p0.votes_g() != Set::<int>::empty(), LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()), w2);
        wr(tc, LogField::CurrentTerm, LogValue::VInt(term as int), wr(tc, LogField::HasVoted, LogValue::VBool(false), wr(tc, LogField::VotedFor, LogValue::VInt(0int), w1)))
    }

    /// [experiment] The state those writes lead to from `s`.
    pub open spec fn reset_state(s: LState, p0: &Raft<T>, term: u64) -> LState {
        let tc = p0.r.term != term;
        let s3 = app(app(app(s, tc, LogField::CurrentTerm, LogValue::VInt(term as int)), tc, LogField::HasVoted, LogValue::VBool(false)), tc, LogField::VotedFor, LogValue::VInt(0int));
        let s4 = app(s3, p0.votes_g() != Set::<int>::empty(), LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()));
        let s5 = app(s4, p0.reads_view() != Seq::<LReadReq>::empty(), LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty()));
        app(s5, p0.served_g() != Set::<int>::empty(), LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty()))
    }

    /// [experiment] A permission that lists `reset_sets` holds `rest` after the `reset`, and the writes lead where
    /// `rest` leads from `reset_state`.
    pub proof fn lemma_reset_sets(p0: &Raft<T>, term: u64, perm: RPerm, s: LState, rest: Sets)
        ensures
            p0.log@.held() == Some((perm, Self::reset_sets(p0, term, rest))) ==> Self::reset_held(p0, term) == Some((perm, rest)) && Self::reset_can(p0, term),
            app_all(s, Self::reset_sets(p0, term, rest)) == app_all(Self::reset_state(s, p0, term), rest),
    {
        let tc = p0.r.term != term;
        let vg = p0.votes_g() != Set::<int>::empty();
        let rc = p0.reads_view() != Seq::<LReadReq>::empty();
        let sc = p0.served_g() != Set::<int>::empty();
        let w3 = wr(sc, LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty()), rest);
        let w2 = wr(rc, LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty()), w3);
        let w1 = wr(vg, LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()), w2);
        let wb = wr(tc, LogField::VotedFor, LogValue::VInt(0int), w1);
        let wa = wr(tc, LogField::HasVoted, LogValue::VBool(false), wb);
        let s1 = app(s, tc, LogField::CurrentTerm, LogValue::VInt(term as int));
        let s2 = app(s1, tc, LogField::HasVoted, LogValue::VBool(false));
        let s3 = app(s2, tc, LogField::VotedFor, LogValue::VInt(0int));
        let s4 = app(s3, vg, LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()));
        let s5 = app(s4, rc, LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty()));
        lemma_pre(perm, s, tc, LogField::CurrentTerm, LogValue::VInt(term as int), wa);
        lemma_pre(perm, s1, tc, LogField::HasVoted, LogValue::VBool(false), wb);
        lemma_pre(perm, s2, tc, LogField::VotedFor, LogValue::VInt(0int), w1);
        lemma_pre(perm, s3, vg, LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()), w2);
        lemma_pre(perm, s4, rc, LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty()), w3);
        lemma_pre(perm, s5, sc, LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty()), rest);
    }

    /// [experiment] The writes `become_follower(term, _)` records (`reset`'s, then the role when its view changes),
    /// before the writes `rest`.
    pub open spec fn bf_sets(p0: &Raft<T>, term: u64, rest: Sets) -> Sets {
        Self::reset_sets(p0, term, wr(role_view(p0.r.state) != LServerRole::Follower, LogField::Role, LogValue::VRole(LServerRole::Follower), rest))
    }

    /// [experiment] The state those writes lead to from `s`.
    pub open spec fn bf_state(s: LState, p0: &Raft<T>, term: u64) -> LState {
        app(Self::reset_state(s, p0, term), role_view(p0.r.state) != LServerRole::Follower, LogField::Role, LogValue::VRole(LServerRole::Follower))
    }

    /// [experiment] What a permission holds after `become_follower(term, _)`, given what it held before.
    pub open spec fn bf_held(p0: &Raft<T>, term: u64) -> Held {
        held_after(Self::reset_held(p0, term), role_view(p0.r.state) != LServerRole::Follower, LogField::Role, LogValue::VRole(LServerRole::Follower))
    }

    /// [experiment] A permission that lists `bf_sets` holds `rest` after `become_follower`, and the writes lead
    /// where `rest` leads from `bf_state`.
    pub proof fn lemma_bf_sets(p0: &Raft<T>, term: u64, perm: RPerm, s: LState, rest: Sets)
        ensures
            p0.log@.held() == Some((perm, Self::bf_sets(p0, term, rest))) ==> Self::bf_held(p0, term) == Some((perm, rest)) && Self::bf_can(p0, term),
            app_all(s, Self::bf_sets(p0, term, rest)) == app_all(Self::bf_state(s, p0, term), rest),
    {
        let rch = role_view(p0.r.state) != LServerRole::Follower;
        let wr0 = wr(rch, LogField::Role, LogValue::VRole(LServerRole::Follower), rest);
        Self::lemma_reset_sets(p0, term, perm, s, wr0);
        lemma_pre(perm, Self::reset_state(s, p0, term), rch, LogField::Role, LogValue::VRole(LServerRole::Follower), rest);
    }

    /// [experiment] The writes `become_candidate` records, in order, before `rest`.
    pub open spec fn bc_sets(p0: &Raft<T>, rest: Sets) -> Sets {
        Self::reset_sets(p0, (p0.r.term + 1) as u64, wr(true, LogField::HasVoted, LogValue::VBool(true),
            wr(true, LogField::VotedFor, LogValue::VInt(rank(p0.universe(), p0.r.id)),
            wr(true, LogField::Role, LogValue::VRole(LServerRole::Candidate), rest))))
    }

    /// [experiment] The state those writes lead to from `s`.
    pub open spec fn bc_state(s: LState, p0: &Raft<T>) -> LState {
        app(app(app(Self::reset_state(s, p0, (p0.r.term + 1) as u64), true, LogField::HasVoted, LogValue::VBool(true)),
            true, LogField::VotedFor, LogValue::VInt(rank(p0.universe(), p0.r.id))),
            true, LogField::Role, LogValue::VRole(LServerRole::Candidate))
    }

    /// [experiment] What a permission holds after `become_candidate`, given what it held before.
    pub open spec fn bc_held(p0: &Raft<T>) -> Held {
        held_after(held_after(held_after(Self::reset_held(p0, (p0.r.term + 1) as u64), true, LogField::HasVoted, LogValue::VBool(true)),
            true, LogField::VotedFor, LogValue::VInt(rank(p0.universe(), p0.r.id))),
            true, LogField::Role, LogValue::VRole(LServerRole::Candidate))
    }

    /// [experiment] A permission that lists `bc_sets` holds `rest` after `become_candidate`, and the writes lead
    /// where `rest` leads from `bc_state`.
    pub proof fn lemma_bc_sets(p0: &Raft<T>, perm: RPerm, s: LState, rest: Sets)
        ensures
            p0.log@.held() == Some((perm, Self::bc_sets(p0, rest))) ==> Self::bc_held(p0) == Some((perm, rest)) && Self::bc_can(p0),
            app_all(s, Self::bc_sets(p0, rest)) == app_all(Self::bc_state(s, p0), rest),
    {
        let t = (p0.r.term + 1) as u64;
        let hv = LogValue::VBool(true);
        let vf = LogValue::VInt(rank(p0.universe(), p0.r.id));
        let rv = LogValue::VRole(LServerRole::Candidate);
        let w3 = wr(true, LogField::Role, rv, rest);
        let w2 = wr(true, LogField::VotedFor, vf, w3);
        let w1 = wr(true, LogField::HasVoted, hv, w2);
        let s1 = Self::reset_state(s, p0, t);
        let s2 = app(s1, true, LogField::HasVoted, hv);
        let s3 = app(s2, true, LogField::VotedFor, vf);
        Self::lemma_reset_sets(p0, t, perm, s, w1);
        lemma_pre(perm, s1, true, LogField::HasVoted, hv, w2);
        lemma_pre(perm, s2, true, LogField::VotedFor, vf, w3);
        lemma_pre(perm, s3, true, LogField::Role, rv, rest);
    }

    /// [experiment] The candidate's own vote: the write `poll` records after `become_candidate`.
    pub open spec fn own_vote(p0: &Raft<T>) -> LogValue {
        LogValue::VIntSet(Set::<int>::empty().insert(rank(p0.universe(), p0.r.id)))
    }

    /// [experiment] The Timeout permission of the campaign that starts at `p0` (the tick is open, nothing is
    /// recorded yet): the state after `become_candidate`'s writes and the candidate's own vote, and the vote request.
    pub open spec fn timeout_perm(p0: &Raft<T>) -> RPerm {
        let me = rank(p0.universe(), p0.r.id);
        let last = p0.r.raft_log.spec_last_index();
        RPerm { label: ActionLabel::Timeout,
            post: app(Self::bc_state(replay(p0.log@@), p0), true, LogField::VotesGranted, Self::own_vote(p0)),
            sends: seq![LRaftMessage::RequestVote { term: p0.r.term + 1, candidate: me, last_log_index: last,
                last_log_term: if last == 0 { 0int } else { p0.r.raft_log.spec_term_at(last) } }] }
    }

    /// [experiment] The Timeout permission is a legal action from the state at the tick, and the writes
    /// `become_candidate` and `poll` will record lead to its state.
    pub proof fn lemma_timeout_perm(&self)
        requires self.inv_mid(), self.r.term < u64::MAX - 1, self.r.promotable, self.r.state != StateRole::Leader,
            log_conf_free(self.log_view(), self.conf_g(), self.r.raft_log.committed as int),
            seg_trigger(self.log@@) == Some(GEntry::Tick),
            seg_state(self.log@@) == replay(self.log@@),
        ensures
            certified(self.log@@, self.c@, Self::timeout_perm(self)),
            app_all(replay(self.log@@), Self::bc_sets(self, wr(true, LogField::VotesGranted, Self::own_vote(self), no_sets()))) == Self::timeout_perm(self).post,
    {
        let s0 = replay(self.log@@);
        let tp = Self::timeout_perm(self);
        Self::lemma_bc_sets(self, tp, s0, wr(true, LogField::VotesGranted, Self::own_vote(self), no_sets()));
        lemma_pre(tp, Self::bc_state(s0, self), true, LogField::VotesGranted, Self::own_vote(self), no_sets());
        lemma_no_sets(tp.post);
        assert(self.state_view() == s0);
        assert(s0.pending_reads == self.reads_view() && s0.served_ctxs == self.served_g());
        assert(s0.log.len() == self.r.raft_log.spec_last_index());
        if s0.log.len() > 0 {
            assert(s0.log[s0.log.len() - 1].term == self.r.raft_log.spec_term_at(self.r.raft_log.spec_last_index()));
        }
        assert(tp.post == (LState { current_term: s0.current_term + 1, role: LServerRole::Candidate, has_voted: true,
            voted_for: self.c@.my_id, votes_granted: Set::<int>::empty().insert(self.c@.my_id),
            pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), ..s0 }));
        assert(LTimeout(s0, tp.post, self.c@, tp.sends));
        assert(s0.config == self.config_view());
        assert(s0.outgoing == self.outgoing_view());
        assert(s0.log == self.log_view());
        assert(self.all_voters().contains(self.r.id));
        self.lemma_timeout_ok(s0);
    }

    /// Resets the current node to a given term.
    // [A3] Marked writes: term (Set CurrentTerm), vote (Set HasVoted /
    // VotedFor) when the term changes, the vote tally (Set VotesGranted, and
    // the V1 shadow). The progress reset is unmarked bookkeeping; its effect
    // on the V2 view (every follower at 0) is what `become_leader` reads.
    #[verifier::rlimit(240)] // [A8] the read reset; [A9] the configuration view reads the voters' ranks; the CommitInfo views (2026-09-24) // [A13] the read-output push lemma's case split per ghost push (from 60) // [A13] a near miss perturbed by the larger label_compatible (W2); reset closes nothing itself (from 120)
    // [A14 L3] The contract names the conjuncts the function touches: the exec
    // well-formedness, the gate, the coupling and the log's own invariants. The
    // wire rule, the certificates, the read-output witnesses and the constants'
    // binding it leaves alone; a caller derives them with `lemma_core_frame`.
    pub fn reset(&mut self, term: u64)
        requires
            old(self).wf(), old(self).gate_base(), old(self).coupled(), old(self).c_bound(),
            old(self).hlog_inv(), log_wf(old(self).log@@), routed(old(self).log@@),
            term < u64::MAX,
            Self::reset_can(old(self), term), // the writes are the next ones the segment's permission lists
        ensures
            self.tv == old(self).tv, // [fix F10] (B45) no Ready is marked
            crate::ports::raftrs::certs::no_sends_from(self.log@@, old(self).log@@.len() as int), // [B45, T1] and nothing is sent
            crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), // [A19] IOMatch's receive half
            self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */,
            self.wf(), self.gate_base(), self.coupled(),
            self.hlog_inv(), log_wf(self.log@@), routed(self.log@@),
            crate::ports::raftrs::certs::marks_kept(old(self).log@@, self.log@@),
            Self::seg_frame(old(self), self),
            self.r.term == term,
            self.log@.held() == Self::reset_held(old(self), term), // [experiment] the permission's writes, followed in order
            self.r.vote == (if old(self).r.term != term { INVALID_ID } else { old(self).r.vote }),
            self.r == (RaftCore {
                term: self.r.term, vote: self.r.vote, leader_id: self.r.leader_id,
                randomized_election_timeout: self.r.randomized_election_timeout,
                election_elapsed: 0, heartbeat_elapsed: 0, lead_transferee: None,
                pending_conf_index: 0, read_only: self.r.read_only, pending_request_snapshot: INVALID_INDEX,
                ..old(self).r
            }),
            self.prs.progress@.dom() == old(self).prs.progress@.dom(),
            self.prs.conf == old(self).prs.conf,
            self.prs.votes@ == Map::<u64, bool>::empty(),
            self.msgs == old(self).msgs,
            (self.c == old(self).c && self.universe == old(self).universe),
            self.votes_g() == Set::<int>::empty(),
            self.match_g() == old(self).match_g(),
            self.next_g() == old(self).next_g(), self.conf_g() == old(self).conf_g(),
            self.served_g() == Set::<int>::empty(), // [A8]
            self.r.read_only.len() == 0,
            log_grows(old(self).log@@, self.log@@),
            // [A7] nothing modeled changes, nothing is recorded (a pre-candidate stepping aside)
            (old(self).r.term == term && old(self).votes_g() == Set::<int>::empty()
                && old(self).r.read_only.len() == 0 && old(self).served_g() == Set::<int>::empty()) ==> self.log@@ == old(self).log@@,
            forall|id: u64| #[trigger] self.prs.progress@.contains_key(id) ==>
                (id != self.r.id ==> self.prs.progress@[id].matched == 0)
                && (id == self.r.id ==> self.prs.progress@[id].matched == self.r.raft_log.persisted)
                && self.prs.progress@[id].next_idx == self.r.raft_log.spec_last_index() + 1
                && self.prs.progress@[id].pending_snapshot == 0, // [A10] a fresh table awaits no snapshot
            replay(self.log@@) == (LState {
                current_term: term as int,
                has_voted: if old(self).r.term != term { false } else { replay(old(self).log@@).has_voted },
                voted_for: if old(self).r.term != term { 0int } else { replay(old(self).log@@).voted_for },
                votes_granted: Set::<int>::empty(),
                pending_reads: Seq::<LReadReq>::empty(), // [A8]
                served_ctxs: Set::<int>::empty(),
                ..replay(old(self).log@@)
            }),
    {
        broadcast use crate::ports::raftrs::certs::lemma_no_sends_from_push; // [B45, T1] only writes are recorded
        let ghost lg0 = self.log@@;
        proof { crate::ports::raftrs::certs::lemma_no_sends_from_here(lg0); }
        if self.term != term {
            self.r.term = term;
            let ghost lg1 = self.log@@;
            self.ghost_set(Ghost(LogField::CurrentTerm), Ghost(LogValue::VInt(term as int)));
            let ghost lg2 = self.log@@;
            self.r.vote = INVALID_ID;
            self.ghost_set(Ghost(LogField::HasVoted), Ghost(LogValue::VBool(false)));
            let ghost lg3 = self.log@@;
            self.ghost_set(Ghost(LogField::VotedFor), Ghost(LogValue::VInt(0int)));
            proof {
                lemma_log_grows_push(lg1, GEntry::Set(LogField::CurrentTerm, LogValue::VInt(term as int)));
                lemma_log_grows_push(lg2, GEntry::Set(LogField::HasVoted, LogValue::VBool(false)));
                lemma_log_grows_push(lg3, GEntry::Set(LogField::VotedFor, LogValue::VInt(0int)));
                lemma_log_grows_trans(lg1, lg2, lg3);
                lemma_log_grows_trans(lg1, lg3, self.log@@);
            }
        }
        proof { assert(log_grows(lg0, self.log@@)) by { if self.log@@ == lg0 { assert(lg0.take(lg0.len() as int) =~= lg0); } } }
        let ghost lg4 = self.log@@;
        // [experiment] the permission's writes so far
        let ghost ow0 = old(self).log@.held();
        let ghost ow1 = if old(self).r.term != term {
            held_after(held_after(held_after(ow0, true, LogField::CurrentTerm, LogValue::VInt(term as int)), true, LogField::HasVoted, LogValue::VBool(false)), true, LogField::VotedFor, LogValue::VInt(0int))
        } else { ow0 };
        proof { assert(self.log@.held() == ow1); assert(self.votes_g() == old(self).votes_g()); assert(self.reads_view() == old(self).reads_view()); assert(self.served_g() == old(self).served_g()); }
        self.r.leader_id = INVALID_ID;
        self.reset_randomized_election_timeout();
        self.r.election_elapsed = 0;
        self.r.heartbeat_elapsed = 0;

        self.abort_leader_transfer();

        self.prs.reset_votes();
        // [A7] a Set is recorded only when the modeled value changes (a pre-candidate,
        // whose tally is unmarked, must not leave an unclosable stutter segment)
        let ghost vg_changes = self.votes_g() != Set::<int>::empty();
        self.ghost_set_if(Ghost(vg_changes), Ghost(LogField::VotesGranted), Ghost(LogValue::VIntSet(Set::<int>::empty())));
        proof {
            if vg_changes {
                lemma_log_grows_push(lg4, GEntry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())));
            } else {
                assert(lg4.take(lg4.len() as int) =~= lg4);
            }
            lemma_log_grows_trans(lg0, lg4, self.log@@);
        }

        let ghost ow2 = held_after(ow1, old(self).votes_g() != Set::<int>::empty(), LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()));
        proof { assert(self.log@.held() == ow2); assert(self.reads_view() == old(self).reads_view()); assert(self.served_g() == old(self).served_g()); }
        self.r.pending_conf_index = 0;
        // [A8] the read bookkeeping is recreated: a Set is recorded for each modeled
        // field that changes (the queue, the answered contexts)
        let ghost lg5 = self.log@@;
        proof { if self.r.read_only.len() == 0 { assert(self.reads_view() =~= Seq::<LReadReq>::empty()); } }
        let ghost reads_change = self.reads_view() != Seq::<LReadReq>::empty();
        let ghost served_change = self.served_g() != Set::<int>::empty();
        self.r.read_only = ReadOnly::new(self.read_only.option);
        self.ghost_set_if(Ghost(reads_change), Ghost(LogField::PendingReads), Ghost(LogValue::VReads(Seq::<LReadReq>::empty())));
        let ghost lg6 = self.log@@;
        self.ghost_set_if(Ghost(served_change), Ghost(LogField::ServedCtxs), Ghost(LogValue::VIntSet(Set::<int>::empty())));
        proof {
            assert(self.reads_view() =~= Seq::<LReadReq>::empty());
            if reads_change {
                lemma_log_grows_push(lg5, GEntry::Set(LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty())));
            } else {
                assert(lg5.take(lg5.len() as int) =~= lg5);
            }
            if served_change {
                lemma_log_grows_push(lg6, GEntry::Set(LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty())));
            } else {
                assert(lg6.take(lg6.len() as int) =~= lg6);
            }
            lemma_log_grows_trans(lg5, lg6, self.log@@);
            lemma_log_grows_trans(lg0, lg5, self.log@@);
        }
        proof { assert(self.log@.held() == Self::reset_held(old(self), term)); } // [experiment]
        self.r.pending_request_snapshot = INVALID_INDEX;

        let last_index = self.raft_log.last_index();
        let committed = self.raft_log.committed;
        let persisted = self.raft_log.persisted;
        let self_id = self.id;
        // [port, T3] `for (&id, pr) in self.mut_prs().iter_mut()` as a
        // key-snapshot loop with `get_mut` (mutable iteration has no vstd model)
        let ghost r0 = self.r;
        let ghost g0 = *self;
        proof {
            assert(g0.gate_base());
            assert(g0.c_bound());
        }
        let ids = crate::ports::raftrs::shims::keys_of(&self.prs.progress);
        for k in 0..ids.len()
            invariant
                self.wf(),
                self.r == r0,
                self.prs.progress@.dom() == old(self).prs.progress@.dom(),
                self.prs.conf == g0.prs.conf,
                self.prs.votes@ == g0.prs.votes@,
                self.prs.group_commit == g0.prs.group_commit,
                self.msgs == g0.msgs, self.log == g0.log, self.c == g0.c, self.universe == g0.universe, self.tv == g0.tv, // [fix F10] (B45)
                self.votes_g() == g0.votes_g(), self.match_g() == g0.match_g(), self.next_g() == g0.next_g(),
                self.served_g() == g0.served_g(), self.conf_g() == g0.conf_g(), // [A8]
                ids@.to_set() == old(self).prs.progress@.dom(),
                ids@.no_duplicates(),
                last_index < u64::MAX,
                persisted < u64::MAX,
                last_index == self.r.raft_log.spec_last_index(),
                forall|j: int| 0 <= j < k ==> {
                    let id = #[trigger] ids@[j];
                    &&& self.prs.progress@.contains_key(id)
                    &&& (id != self_id ==> self.prs.progress@[id].matched == 0)
                    &&& (id == self_id ==> self.prs.progress@[id].matched == persisted)
                    &&& self.prs.progress@[id].next_idx == last_index + 1
                    &&& self.prs.progress@[id].pending_request_snapshot == INVALID_INDEX
                    &&& self.prs.progress@[id].pending_snapshot == 0
                    &&& self.prs.progress@[id].state != ProgressState::Snapshot
                },
                forall|id: u64| #[trigger] self.prs.progress@.contains_key(id) && !ids@.take(k as int).contains(id) ==>
                    self.prs.progress@[id] == g0.prs.progress@[id],
        {
            let id = ids[k];
            proof { assert(ids@.contains(id)); }
            let ghost prs0 = self.prs;
            let pr = self.mut_prs().get_mut(id).unwrap();
            pr.reset(last_index + 1);
            if id == self_id {
                pr.matched = persisted;
                pr.committed_index = committed;
            }
            proof {
                ProgressTracker::lemma_wf_insert(prs0, self.prs, id, self.prs.progress@[id]);
                assert(ids@.take(k as int + 1) =~= ids@.take(k as int).push(id));
                assert(self.prs.progress@ == prs0.progress@.insert(id, self.prs.progress@[id]));
                assert forall|idx: u64| #[trigger] self.prs.progress@.contains_key(idx) && idx != id implies
                    self.prs.progress@[idx] == prs0.progress@[idx] by {}
                assert(ids@.take(k as int + 1)[k as int] == id);
                assert forall|idx: u64| #[trigger] self.prs.progress@.contains_key(idx) && !ids@.take(k as int + 1).contains(idx) implies
                    self.prs.progress@[idx] == g0.prs.progress@[idx] by {
                    assert(idx != id);
                    if ids@.take(k as int).contains(idx) {
                        let j = choose|j: int| 0 <= j < k && ids@.take(k as int)[j] == idx;
                        assert(ids@.take(k as int + 1)[j] == idx);
                    }
                }
                assert forall|j: int| 0 <= j < k + 1 implies {
                    let idj = #[trigger] ids@[j];
                    &&& self.prs.progress@.contains_key(idj)
                    &&& (idj != self_id ==> self.prs.progress@[idj].matched == 0)
                    &&& (idj == self_id ==> self.prs.progress@[idj].matched == persisted)
                    &&& self.prs.progress@[idj].next_idx == last_index + 1
                    &&& self.prs.progress@[idj].pending_request_snapshot == INVALID_INDEX
                    &&& self.prs.progress@[idj].pending_snapshot == 0
                    &&& self.prs.progress@[idj].state != ProgressState::Snapshot
                } by {
                    if j < k { assert(ids@[j] != id); }
                }
            }
        }
        proof {
            assert(ids@.take(ids@.len() as int) =~= ids@);
            assert forall|id: u64| #[trigger] self.prs.progress@.contains_key(id) implies
                (id != self.r.id ==> self.prs.progress@[id].matched == 0)
                && (id == self.r.id ==> self.prs.progress@[id].matched == self.r.raft_log.persisted)
                && self.prs.progress@[id].next_idx == self.r.raft_log.spec_last_index() + 1
                && self.prs.progress@[id].pending_request_snapshot == INVALID_INDEX
                && self.prs.progress@[id].pending_snapshot == 0
                && self.prs.progress@[id].state != ProgressState::Snapshot by {
                assert(ids@.to_set().contains(id));
                let j = choose|j: int| 0 <= j < ids@.len() && ids@[j] == id;
            }
            assert(self.state_view() == replay(self.log@@));
            assert(self.r.id != 0 && self.r.raft_log.spec_last_index() >= 0);
            assert(self.r.pending_request_snapshot == INVALID_INDEX);
            assert(!self.r.batch_append);
            // [A9-2] the configuration and the table's keys are untouched: the shape carries over
            crate::ports::raftrs::coupling::lemma_conf_shape_carry(&g0.prs, &self.prs);
            assert(self.prs.votes@.dom().subset_of(self.universe()));
            assert(self.gate_base());
        }
    }

    /// Appends a slice of entries to the log.
    /// The entries are updated to match the current index and term.
    /// Only called by leader currently
    #[must_use]
    // [port, T5] `es: &mut [Entry]` as `&mut Vec<Entry>` (element writes need a Vec)
    // [A3] The leader's one marked write here is the log (Set RaftLog):
    // one LClientRequest per call, in its own Tick group. One entry per call
    // inside the gate (`become_leader`'s empty entry, `RawNode::propose`).
    #[verifier::spinoff_prover] #[verifier::rlimit(80)] // [A21] the log is read through its handle
    pub fn append_entry(&mut self, es: &mut Vec<Entry>) -> (r: bool)
        requires
            old(self).inv(), old(self).r.state == StateRole::Leader,
            old(self).r.raft_log.spec_last_index() + 1 + es.len() <= u64::MAX,
            old(es).len() == 1,
            // [A9] a configuration entry: gated, admitted by `check_conf_change_proposals`
            // (every earlier change applied, `pending_conf_index` at its index)
            is_conf_type(old(es)@[0].entry_type) ==> {
                &&& gated_entry(old(self).universe(), old(es)@[0].entry_type, old(es)@[0].data@)
                &&& confs_applied(replay(old(self).log@@))
                &&& old(self).r.pending_conf_index == old(self).r.raft_log.spec_last_index() + 1
                // [A9-2] legal against the applied configuration (`check_conf_change_proposals`;
                // the automatic leave: `auto_leave` only in a joint configuration)
                &&& change_legal(old(self).config_view(), old(self).outgoing_view(),
                        change_view(old(self).universe(), old(es)@[0].entry_type, old(es)@[0].data@))
            },
        ensures
            log_grows(old(self).log@@, self.log@@), // [A19] the log only grows
            crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), // [A19] IOMatch's receive half
self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */,             self.inv(), self.r.state == StateRole::Leader,
            self.r == (RaftCore { raft_log: self.r.raft_log, uncommitted_state: self.r.uncommitted_state, ..old(self).r }),
            self.prs == old(self).prs,
            self.r.raft_log.spec_last_index() >= old(self).r.raft_log.spec_last_index(),
            !r ==> self.log@@ == old(self).log@@,
            crate::ports::raftrs::certs::marks_kept(old(self).log@@, self.log@@), // [A14 H2]
            (self.c == old(self).c && self.universe == old(self).universe),
            // [0b-0] "append_entry never refuses entries whose size is zero" (become_leader)
            (forall|i: int| 0 <= i < old(es)@.len() ==> #[trigger] old(es)@[i].data@.len() == 0) ==> r,
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed == old(self).r.raft_log.committed, // [0b-0],
            // [A26-4] the action closed is the handed entry's: its payload as the views read it
            r ==> crate::ports::raftrs::surface::bindings::prop_closed(self.log@@, self.universe(), old(es)@[0]),
    {
        if !self.maybe_increase_uncommitted_size(es) {
            return false;
        }

        let li = self.raft_log.last_index();
        // [port, T3] `iter_mut().enumerate()` as an index loop
        for i in 0..es.len()
            invariant
                es.len() == old(es).len(),
                li + 1 + es.len() <= u64::MAX,
                forall|j: int| 0 <= j < i ==> (#[trigger] es@[j]).index == li + 1 + j && es@[j].term == self.r.term,
                forall|j: int| 0 <= j < es.len() ==> (#[trigger] es@[j]).data == old(es)@[j].data && es@[j].entry_type == old(es)@[j].entry_type,
        {
            es[i].term = self.term;
            es[i].index = li + 1 + i as u64;
        }
        let ghost s0 = replay(self.log@@);
        let ghost pre = *self;
        let ghost u = self.universe();
        let ghost e0 = es@[0];
        let ghost is_conf = is_conf_type(e0.entry_type);
        let ghost value = entry_value_view(e0.entry_type, e0.data@);
        let ghost change = change_view(u, e0.entry_type, e0.data@);
        self.open_tick();
        self.r.raft_log.append(es);
        proof {
            assert(self.log_view() =~= s0.log.push(LLogEntry { term: s0.current_term, value: value, change: change }));
        }
        // [A9] a command closes LClientRequest, a configuration entry LProposeConfChange
        let ghost label = if is_conf { ActionLabel::ProposeConfChange { change } } else { ActionLabel::ClientRequest { value } };
        // [experiment] the permission before the write is recorded: the action, its one write (the log), no message
        let ghost lv1 = self.log_view();
        let ghost perm = RPerm { label: label, post: app(s0, true, LogField::RaftLog, LogValue::VLog(lv1)), sends: Seq::<LRaftMessage>::empty() };
        proof {
            lemma_change_view(u, e0.entry_type, e0.data@);
            if is_conf {
                let v = payload_cc(e0.entry_type, e0.data@).unwrap();
                assert(change == gated_cc_view(u, v));
                lemma_gated_shapes_exclusive(v);
                vstd::set_lib::lemma_int_range(0, u.len() as int);
                if simple_shape(v) {
                    let node_id = v.changes[0].node_id;
                    lemma_rank_bounds(u, node_id);
                    assert(self.c@.servers.contains(rank(u, node_id)));
                } else if enter_shape(v) {
                    lemma_ids_of_in(u, v.changes);
                    lemma_adds_removes_disjoint(v.changes);
                    crate::ports::raftrs::coupling::lemma_idx_view_in_config(u, adds_of(v.changes));
                }
                assert(s0.config == pre.config_view() && s0.outgoing == pre.outgoing_view());
                assert(change_legal(s0.config, s0.outgoing, change));
                assert(change_in_universe(self.c@, change));
                assert(LProposeConfChange(s0, perm.post, self.c@, change, perm.sends));
            } else {
                assert(change is NoChange);
                assert(value == value_view(e0.data@));
                assert(LClientRequest(s0, perm.post, self.c@, value, perm.sends));
            }
            lemma_pre(perm, s0, true, LogField::RaftLog, LogValue::VLog(lv1), no_sets());
            lemma_no_sets(perm.post);
            assert(perm.sends.take(0) =~= perm.sends);
            self.log.borrow_mut().certify_with(perm, wr(true, LogField::RaftLog, LogValue::VLog(lv1), no_sets()));
        }
        self.ghost_set(Ghost(LogField::RaftLog), Ghost(LogValue::VLog(self.log_view())));
        proof {
            // [A14 H3] the view over the written view is the written view
            crate::ports::raftrs::raft_log::RaftLog::lemma_view_idem(self.r.raft_log, s0.log);
            assert(self.log_view() == s0.log.push(LLogEntry { term: s0.current_term, value: value, change: change }));
            lemma_change_view(u, e0.entry_type, e0.data@);
            if is_conf { assert(!(change is NoChange)); } else { assert(change is NoChange); }
            self.lemma_seg_dsts_ok_no_sends(label);
            // the applied prefix is untouched (the gate's `apply_ok` clause)
            let log1 = self.log_view();
            let log0 = pre.log_view();
            assert forall|k: int| pre.conf_g() < k <= self.r.raft_log.applied && 1 <= k <= log1.len() implies k <= log0.len() && #[trigger] log1[k - 1] == log0[k - 1] by {}
            lemma_log_conf_free_agree(log0, log1, pre.conf_g(), self.r.raft_log.applied as int);
            // the leader's clause: (pending, last + 1] stays conf-free
            assert forall|k: int| self.r.pending_conf_index < k <= self.r.raft_log.spec_last_index() && 1 <= k <= log1.len()
                implies (#[trigger] log1[k - 1]).change is NoChange by {
                if k <= log0.len() {
                    assert(log1[k - 1] == log0[k - 1]);
                } else {
                    assert(k == log0.len() + 1);
                    assert(!is_conf);
                }
            }
            // [B45, R2' (P3)] the persisted index and the entry there stay: the log grew only at its end
            if !(self.r.raft_log.persisted <= self.r.raft_log.committed) {
                assert(self.r.raft_log.persisted == pre.r.raft_log.persisted);
                assert(log1[self.r.raft_log.persisted - 1] == log0[self.r.raft_log.persisted - 1]);
            }
            assert(self.gate_role());
        }
        self.close_seg_done(Ghost(perm));
        proof {
            // [A26-4] the close just written carries the handed entry's payload
            assert(e0.data == old(es)@[0].data && e0.entry_type == old(es)@[0].entry_type);
            assert(crate::ports::raftrs::surface::bindings::prop_closed(self.log@@, self.universe(), old(es)@[0])) by {
                reveal(crate::ports::raftrs::surface::bindings::prop_closed);
            }
        }

        // Not update self's pr.matched until on_persist_entries
        true
    }

    /// Notifies that these raft logs have been persisted.
    // [A3] Persistence is unmarked; a leader's own matched position moves
    // (self is outside the V2 view) and may advance the commit index
    // (`maybe_commit`, LAdvanceCommitIndex) and push (`bcast_append`).
    pub fn on_persist_entries(&mut self, index: u64, term: u64)
        requires old(self).inv(),
            // [B45, R2' (P3)] the Ready the host reported names this entry, and its mark is covered (`RawNode`'s
            // records and marks)
            index != 0 ==> crate::ports::raftrs::certs::persisted_witness(old(self).log@@, index, term as int),
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */, self.inv(), self.prs.conf == old(self).prs.conf, (self.c == old(self).c && self.universe == old(self).universe),
            // [0b-0] what `RawNode::advance_append` needs: role, term and vote are untouched, the
            // commit index only moves up, nothing is applied, and a non-leader sends nothing
            self.r.state == old(self).r.state, self.r.term == old(self).r.term, self.r.vote == old(self).r.vote,
            self.r.raft_log.committed >= old(self).r.raft_log.committed,
            self.r.raft_log.applied == old(self).r.raft_log.applied,
            old(self).r.state != StateRole::Leader ==> self.msgs == old(self).msgs,
            self.log_view() == old(self).log_view(), self.conf_g() == old(self).conf_g(), // [A9]
    {
        let ghost pre0 = *self;
        let update = self.r.raft_log.maybe_persist(index, term);
        proof {
            assert(self.log_view() =~= pre0.log_view());
            assert(self.state_view() == pre0.state_view());
            // [B45, R2' (P3)] a raise rests on the reported Ready: below a pending snapshot at the commit index, else
            // on the covered mark, whose entry there the term check found in the log
            if update {
                if pre0.r.raft_log.unstable.snapshot is None {
                    assert(self.r.raft_log.entry_view_at(self.base(), index as int).term == term as int);
                    assert(self.log_view()[index - 1] == self.r.raft_log.entry_view_at(self.base(), index as int));
                    reveal(crate::ports::raftrs::certs::persisted_ok_log);
                    assert(crate::ports::raftrs::certs::persisted_ok_log(self.log@@, index, self.r.term as int, self.log_view()[index - 1].term));
                }
                assert(self.persisted_rests());
            }
        }
        if update && self.state == StateRole::Leader {
            // Actually, if it is a leader and persisted index is updated, this term
            // must be equal to self.term because the persisted index must be equal to
            // the last index of entries from previous leader when it becomes leader
            // (see the comments in become_leader), namely, the new persisted entries
            // must come from this leader.
            if term != self.term {
                error!(
                    self.logger,
                    "leader's persisted index changed but the term {} is not the same as {}",
                    term,
                    self.term
                );
            }
            let self_id = self.id;
            let ghost prs0 = self.prs;
            let ghost pre = *self;
            // [A9 B35] a leader is a voter (`gate_role`): it has a progress of its own
            // (raft-rs aborts here after applying its own removal, findings.md 5)
            proof { assert(self.prs.progress@.contains_key(self_id)); }
            let pr = self.mut_prs().get_mut(self_id).unwrap();
            let updated = pr.maybe_update(index); // [port, T3] hoisted out of the `&&` chain (the `&mut` borrow must end before `maybe_commit`)
            proof {
                ProgressTracker::lemma_wf_insert(prs0, self.prs, self_id, self.prs.progress@[self_id]);
                Self::lemma_match_view_same(&pre, self);
                assert forall|idx: u64| #[trigger] self.prs.progress@.contains_key(idx) implies
                    self.prs.progress@[idx].matched <= self.r.raft_log.spec_last_index()
                    && self.prs.progress@[idx].next_idx <= self.r.raft_log.spec_last_index() + 1
                    && self.prs.progress@[idx].pending_request_snapshot == INVALID_INDEX
                    && self.prs.progress@[idx].pending_snapshot <= self.r.raft_log.spec_last_index() by {
                    if idx != self_id { assert(self.prs.progress@[idx] == pre.prs.progress@[idx]); }
                }
                // [B45] the leader's own progress reaches at most the index just persisted
                assert(self.prs.progress@[self_id].matched <= self.r.raft_log.persisted);
                assert(self.inv());
            }
            if updated && self.maybe_commit() && self.should_bcast_commit() {
                self.bcast_append();
            }
        }
    }

    /// Notifies that the snapshot have been persisted.
    // [A10] Verified against the invariant: only the persisted position moves, below
    // the window (no view reads it).
    pub fn on_persist_snap(&mut self, index: u64)
        requires old(self).inv(),
            index <= old(self).r.raft_log.committed, index < old(self).r.raft_log.unstable.offset, // [0b-0]
        ensures self.inv(), *self == (Raft { r: RaftCore { raft_log: self.r.raft_log, ..old(self).r }, ..*old(self) }),
            self.r.raft_log == (RaftLog { persisted: self.r.raft_log.persisted, ..old(self).r.raft_log }),
    {
        let ghost pre = *self;
        self.r.raft_log.maybe_persist_snap(index);
        proof {
            assert(self.log_view() =~= pre.log_view());
            assert(self.state_view() == pre.state_view());
            assert(self.gate_base());
            assert(self.inv());
        }
    }

    /// Returns true to indicate that there will probably be some readiness need to be handled.
    pub fn tick(&mut self) -> bool
        requires old(self).inv(), old(self).headroom(), old(self).singleton_persisted(), // [0b-0 B23]
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        match self.state {
            StateRole::Follower | StateRole::PreCandidate | StateRole::Candidate => {
                self.tick_election()
            }
            StateRole::Leader => self.tick_heartbeat(),
        }
    }

    // TODO: revoke pub when there is a better way to test.
    /// Run by followers and candidates after self.election_timeout.
    ///
    /// Returns true to indicate that there will probably be some readiness need to be handled.
    // [A3] The timer is unmarked; the election it fires is LTimeout, closed
    // in `poll` through the MsgHup self-step.
    pub fn tick_election(&mut self) -> bool
        requires old(self).inv(), old(self).headroom(), old(self).singleton_persisted(), // [0b-0 B23]
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        let ghost pre = *self;
        self.r.election_elapsed = self.r.election_elapsed.saturating_add(1); // [port, T3-LO] `+= 1` saturates
        proof { assert(self.state_view() == pre.state_view()); }
        if !self.pass_election_timeout() || !self.promotable {
            return false;
        }

        self.r.election_elapsed = 0;
        proof { assert(self.state_view() == pre.state_view()); }
        let m = new_message(INVALID_ID, MessageType::MsgHup, Some(self.id));
        proof { reveal(crate::ports::raftrs::coupling::propose_in_universe_of); } // [A9 B34] a local message
        let _ = self.step(m);
        true
    }

    // tick_heartbeat is run by leaders to send a MsgBeat after self.heartbeat_timeout.
    // Returns true to indicate that there will probably be some readiness need to be handled.
    // [A7-4] `check_quorum` is inside the gate: the MsgCheckQuorum self-step
    // closes LStepAside when the leader steps down.
    #[verifier::rlimit(40)] // [A21] the log is read through its handle
    fn tick_heartbeat(&mut self) -> bool
        requires old(self).inv(),
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        let ghost pre = *self;
        self.r.heartbeat_elapsed = self.r.heartbeat_elapsed.saturating_add(1); // [port, T3-LO] `+= 1` saturates
        self.r.election_elapsed = self.r.election_elapsed.saturating_add(1); // [port, T3-LO]
        proof { assert(self.state_view() == pre.state_view()); }

        let mut has_ready = false;
        if self.election_elapsed >= self.election_timeout {
            self.r.election_elapsed = 0;
            proof { assert(self.state_view() == pre.state_view()); }
            if self.check_quorum {
                let m = new_message(INVALID_ID, MessageType::MsgCheckQuorum, Some(self.id));
                has_ready = true;
                proof { assert(self.inv()); }
                proof { reveal(crate::ports::raftrs::coupling::propose_in_universe_of); } // [A9 B34] a local message
                let _ = self.step(m);
            }
            if self.state == StateRole::Leader && self.lead_transferee.is_some() {
                let ghost g1 = *self;
                self.abort_leader_transfer();
                proof { assert(self.state_view() == g1.state_view()); assert(self.inv()); }
            }
        }

        if self.state != StateRole::Leader {
            return has_ready;
        }

        if self.heartbeat_elapsed >= self.heartbeat_timeout {
            let ghost g2 = *self; // [A7-4] the quorum check above may have stepped this node down
            self.r.heartbeat_elapsed = 0;
            proof { assert(self.state_view() == g2.state_view()); assert(self.inv()); }
            has_ready = true;
            let m = new_message(INVALID_ID, MessageType::MsgBeat, Some(self.id));
            proof { reveal(crate::ports::raftrs::coupling::propose_in_universe_of); } // [A9 B34] a local message
            let _ = self.step(m);
        }
        has_ready
    }

    /// Converts this node to a follower.
    // [A3] Marked: reset's writes and the role (Set Role). Closes nothing:
    // the caller names the action (LStepDown at a new term, LStepAside at
    // the same one, or the follower half of an accept).
    pub fn become_follower(&mut self, term: u64, leader_id: u64)
        requires old(self).inv_core(), term < u64::MAX,
            Self::bf_can(old(self), term), // the writes are the next ones the segment's permission lists
        ensures
            crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), // [A19] IOMatch's receive half
            self.inv_mid(),
            Self::seg_frame(old(self), self),
            self.r.state == StateRole::Follower,
            self.r.term == term,
            self.r.id == old(self).r.id,
            self.r.promotable == old(self).r.promotable,
            self.r.raft_log == (RaftLog { max_apply_unpersisted_log_limit: 0, ..old(self).r.raft_log }),
            self.r.raft_log.spec_last_index() == old(self).r.raft_log.spec_last_index(),
            self.prs.progress@.dom() == old(self).prs.progress@.dom(),
            self.prs.conf == old(self).prs.conf,
            self.msgs == old(self).msgs,
            (self.c == old(self).c && self.universe == old(self).universe),
            self.match_g() == old(self).match_g(),
            self.next_g() == old(self).next_g(), self.conf_g() == old(self).conf_g(),
            log_grows(old(self).log@@, self.log@@),
            self.log@.held() == Self::bf_held(old(self), term), // [experiment] the permission's writes, followed in order
            // [A7] nothing modeled changes, nothing is recorded (a pre-candidate stepping aside)
            (old(self).r.term == term && old(self).votes_g() == Set::<int>::empty()
                && role_view(old(self).r.state) == LServerRole::Follower
                && old(self).r.read_only.len() == 0 && old(self).served_g() == Set::<int>::empty()) ==> self.log@@ == old(self).log@@,
            self.r.vote == (if old(self).r.term != term { INVALID_ID } else { old(self).r.vote }),
            self.served_g() == Set::<int>::empty(), self.r.read_only.len() == 0, // [A8]
            replay(self.log@@) == (LState {
                current_term: term as int,
                role: LServerRole::Follower,
                has_voted: if old(self).r.term != term { false } else { replay(old(self).log@@).has_voted },
                voted_for: if old(self).r.term != term { 0int } else { replay(old(self).log@@).voted_for },
                votes_granted: Set::<int>::empty(),
                pending_reads: Seq::<LReadReq>::empty(), // [A8]
                served_ctxs: Set::<int>::empty(),
                ..replay(old(self).log@@)
            }),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        let pending_request_snapshot = self.pending_request_snapshot;
        let ghost pre_reset = *self;
        self.reset(term);
        proof { Raft::<T>::lemma_core_frame(&pre_reset, self); } // [A14 L3]
        self.r.leader_id = leader_id;
        let from_role = self.state;
        // [A7] the role is recorded only when its view changes (a pre-candidate reads as a Follower)
        let ghost role_changes = role_view(from_role) != LServerRole::Follower;
        self.r.state = StateRole::Follower;
        let ghost lg_r = self.log@@;
        self.ghost_set_if(Ghost(role_changes), Ghost(LogField::Role), Ghost(LogValue::VRole(LServerRole::Follower)));
        proof {
            if role_changes {
                lemma_log_grows_push(lg_r, GEntry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower)));
            } else {
                assert(lg_r.take(lg_r.len() as int) =~= lg_r);
            }
            lemma_log_grows_trans(old(self).log@@, lg_r, self.log@@);
        }
        self.r.pending_request_snapshot = pending_request_snapshot;
        // TODO: In theory, it's better to let the user control this after
        // leadership changes, but because the user only know this info after
        // calling `ready()` but the committed entries is fetched within `ready()`,
        // so we hard code this logic here currently. We may need to remove
        // this hard code when we want to also support apply unpersisted log
        // on follower.
        let ghost rl0 = self.r.raft_log;
        self.r.raft_log.max_apply_unpersisted_log_limit = 0;
        proof {
            assert(self.r.raft_log.log_view_over(self.base()) =~= rl0.log_view_over(self.base()));
            assert(self.state_view() == replay(self.log@@));
        }
        info!(
            self.logger,
            "became follower at term {term}",
            term = self.term;
            "from_role" => ?from_role,
        );
    }

    // TODO: revoke pub when there is a better way to test.
    /// Converts this node to a candidate
    ///
    /// # Panics
    ///
    /// Panics if a leader already exists.
    // [A3] Marked: reset's writes, the self-vote (Set HasVoted / VotedFor)
    // and the role (Set Role). The LTimeout close happens in `poll`, once
    // the self-vote is tallied.
    pub fn become_candidate(&mut self)
        requires old(self).inv_core(), old(self).r.term < u64::MAX - 1, old(self).r.promotable,
            Self::bc_can(old(self)), // the writes are the next ones the segment's permission lists
            old(self).r.state != StateRole::Leader, // [0b-0] the assertion below
            log_conf_free(old(self).log_view(), old(self).conf_g(), old(self).r.raft_log.committed as int), // [A9]
        ensures
            log_grows(old(self).log@@, self.log@@), // [A19] the log only grows
            crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), // [A19] IOMatch's receive half
            self.inv_mid(),
            Self::seg_frame(old(self), self),
            self.r.state == StateRole::Candidate, self.r.term == old(self).r.term + 1,
            self.log@.held() == Self::bc_held(old(self)), // [experiment] the permission's writes, followed in order
            self.r.raft_log == old(self).r.raft_log, self.r.promotable, self.r.id == old(self).r.id,
            self.r.vote == self.r.id,
            self.prs.progress@.dom() == old(self).prs.progress@.dom(),
            self.prs.conf == old(self).prs.conf,
            self.prs.votes@ == Map::<u64, bool>::empty(),
            self.msgs == old(self).msgs,
            (self.c == old(self).c && self.universe == old(self).universe),
            self.match_g() == old(self).match_g(),
            self.next_g() == old(self).next_g(), self.conf_g() == old(self).conf_g(),
            replay(self.log@@) == (LState {
                current_term: old(self).r.term + 1,
                role: LServerRole::Candidate,
                has_voted: true,
                voted_for: rank(old(self).universe(), old(self).r.id),
                votes_granted: Set::<int>::empty(),
                pending_reads: Seq::<LReadReq>::empty(), // [A8]
                served_ctxs: Set::<int>::empty(),
                ..replay(old(self).log@@)
            }),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        assert_ne!(
            self.state,
            StateRole::Leader,
            "invalid transition [leader -> candidate]"
        ); // [0b-0] `requires old(self).r.state != Leader`
        let term = self.term + 1;
        let ghost pre_reset = *self;
        self.reset(term);
        proof { Raft::<T>::lemma_core_frame(&pre_reset, self); } // [A14 L3]
        let id = self.id;
        self.r.vote = id;
        self.ghost_set(Ghost(LogField::HasVoted), Ghost(LogValue::VBool(true)));
        self.ghost_set(Ghost(LogField::VotedFor), Ghost(LogValue::VInt(rank(self.universe(), id))));
        self.r.state = StateRole::Candidate;
        self.ghost_set(Ghost(LogField::Role), Ghost(LogValue::VRole(LServerRole::Candidate)));
        proof { self.lemma_votes_view_empty(); }
        info!(
            self.logger,
            "became candidate at term {term}",
            term = self.term;
        );
    }

    /// Converts this node to a pre-candidate
    ///
    /// # Panics
    ///
    /// Panics if a leader already exists.
    // [A7] A pre-candidate reads as a Follower (role_view): from a Follower this
    // changes no modeled state; from a Candidate it is LStepAside (the tally
    // clears, the vote stays), closed here in a Tick group of its own.
    pub fn become_pre_candidate(&mut self)
        requires old(self).inv(), old(self).r.promotable,
            old(self).r.state != StateRole::Leader, // [0b-0] the assertion below
            log_conf_free(old(self).log_view(), old(self).conf_g(), old(self).r.raft_log.committed as int), // [A9]
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.inv(), self.r.state == StateRole::PreCandidate, self.r.term == old(self).r.term,
            self.r.raft_log == old(self).r.raft_log, self.r.promotable, self.r.id == old(self).r.id,
            self.r.vote == old(self).r.vote, (self.c == old(self).c && self.universe == old(self).universe), self.prs.conf == old(self).prs.conf,
            self.msgs == old(self).msgs, self.prs.votes@ == Map::<u64, bool>::empty(),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed,
    {
        assert_ne!(
            self.state,
            StateRole::Leader,
            "invalid transition [leader -> pre-candidate]"
        );
        let ghost was_cand = self.r.state == StateRole::Candidate;
        let ghost s0 = replay(self.log@@);
        if self.state == StateRole::Candidate {
            self.open_tick();
        }
        // [experiment] a candidate's StepAside: the permission before the two writes are recorded
        let ghost fr = LogValue::VRole(LServerRole::Follower);
        let ghost ev = LogValue::VIntSet(Set::<int>::empty());
        let ghost aperm = RPerm { label: ActionLabel::StepAside, sends: Seq::<LRaftMessage>::empty(),
            post: app(app(s0, true, LogField::Role, fr), true, LogField::VotesGranted, ev) };
        proof { if was_cand {
            // [A8] a candidate's read state is empty (role_inv)
            assert(s0.pending_reads =~= Seq::<LReadReq>::empty());
            assert(s0.served_ctxs == Set::<int>::empty());
            assert(LStepAside(s0, aperm.post, self.c@, aperm.sends));
            lemma_pre(aperm, app(s0, true, LogField::Role, fr), was_cand, LogField::VotesGranted, ev, no_sets());
            lemma_pre(aperm, s0, was_cand, LogField::Role, fr, wr(was_cand, LogField::VotesGranted, ev, no_sets()));
            lemma_no_sets(aperm.post);
            assert(aperm.sends.take(0) =~= aperm.sends);
            self.log.borrow_mut().certify_with(aperm, wr(was_cand, LogField::Role, fr, wr(was_cand, LogField::VotesGranted, ev, no_sets())));
        } }
        // Becoming a pre-candidate changes our state.
        // but doesn't change anything else. In particular it does not increase
        // self.term or change self.vote.
        self.r.state = StateRole::PreCandidate;
        self.prs.reset_votes();
        self.ghost_set_if(Ghost(was_cand), Ghost(LogField::Role), Ghost(LogValue::VRole(LServerRole::Follower)));
        self.ghost_set_if(Ghost(was_cand), Ghost(LogField::VotesGranted), Ghost(LogValue::VIntSet(Set::<int>::empty())));
        // If a network partition happens, and leader is in minority partition,
        // it will step down, and become follower without notifying others.
        self.r.leader_id = INVALID_ID;
        proof {
            assert(self.state_view() == replay(self.log@@));
            if was_cand {
                self.lemma_seg_dsts_ok_no_sends(ActionLabel::StepAside);
            }
        }
        self.close_seg_done_if(Ghost(was_cand), Ghost(aperm));
        info!(
            self.logger,
            "became pre-candidate at term {term}",
            term = self.term;
        );
    }

    // TODO: revoke pub when there is a better way to test.
    /// Makes this raft the leader.
    ///
    /// # Panics
    ///
    /// Panics if this is a follower node.
    // [A3] Closes LBecomeLeader (the role, the V2/V3 shadows reset) and then,
    // through `append_entry`, LClientRequest for the empty entry. Enters
    // with the candidate's vote tally in the open segment (the caller,
    // `poll`, has just recorded the winning vote) and leaves fully closed.
    #[verifier::rlimit(120)] // was 60; [A21] the log is read through its handle
    pub fn become_leader(&mut self)
        requires
            old(self).inv_mid(), old(self).index_headroom(),
            old(self).r.state == StateRole::Candidate,
            old(self).at_boundary(),
            seg_trigger(old(self).log@@) is Some, old(self).no_read_answer_trigger(), // [A13] W2: a spontaneous close
            election_quorum_ok(replay(old(self).log@@)), // [A9] the tally's members of the configuration are a majority of it
            // [0b-0 B23] raft-rs's `assert_eq!(last_index, persisted)`: the log is persisted
            // when the winning vote arrives (a host contract, see `log_persisted`)
            old(self).log_persisted(),
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.inv(), self.r.state == StateRole::Leader, self.r.id == old(self).r.id,
            self.prs.progress@.dom() == old(self).prs.progress@.dom(),
            self.r.term == old(self).r.term, (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        trace!(self.logger, "ENTER become_leader");
        assert_ne!(
            self.state,
            StateRole::Follower,
            "invalid transition [follower -> leader]"
        );
        let ghost s0 = replay(self.log@@);
        proof { assert(election_quorum_ok(s0)); }
        let term = self.term;
        // [experiment] the permission, before anything is recorded: the action (BecomeLeader), the state it ends
        // in, and every write this function and `reset` will record, in their order
        let ghost vgc = self.votes_g() != Set::<int>::empty();
        let ghost rc = self.reads_view() != Seq::<LReadReq>::empty();
        let ghost sc = self.served_g() != Set::<int>::empty();
        let ghost w7 = Seq::<(LogField, LogValue)>::empty();
        let ghost w6 = wr(true, LogField::VotesGranted, LogValue::VIntSet(s0.votes_granted), w7);
        let ghost w5 = wr(true, LogField::NextIndex, LogValue::VU64Map(Map::<u64, u64>::empty()), w6);
        let ghost w4 = wr(true, LogField::MatchIndex, LogValue::VU64Map(Map::<u64, u64>::empty()), w5);
        let ghost w3 = wr(true, LogField::Role, LogValue::VRole(LServerRole::Leader), w4);
        let ghost w2 = wr(sc, LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty()), w3);
        let ghost w1 = wr(rc, LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty()), w2);
        let ghost w0 = wr(vgc, LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()), w1);
        let ghost post0 = LState { role: LServerRole::Leader, match_index: Map::<u64, u64>::empty(), next_index: Map::<u64, u64>::empty(),
            pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), ..s0 };
        let ghost perm0 = RPerm { label: ActionLabel::BecomeLeader, post: post0, sends: seg_sends(self.log@@) };
        let ghost t1 = if vgc { crate::protocol::Raft::ghost_log_fields::apply_set(s0, LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())) } else { s0 };
        let ghost t2 = if rc { crate::protocol::Raft::ghost_log_fields::apply_set(t1, LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty())) } else { t1 };
        let ghost t3 = if sc { crate::protocol::Raft::ghost_log_fields::apply_set(t2, LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty())) } else { t2 };
        let ghost t4 = crate::protocol::Raft::ghost_log_fields::apply_set(t3, LogField::Role, LogValue::VRole(LServerRole::Leader));
        let ghost t5 = crate::protocol::Raft::ghost_log_fields::apply_set(t4, LogField::MatchIndex, LogValue::VU64Map(Map::<u64, u64>::empty()));
        let ghost t6 = crate::protocol::Raft::ghost_log_fields::apply_set(t5, LogField::NextIndex, LogValue::VU64Map(Map::<u64, u64>::empty()));
        let ghost t7 = crate::protocol::Raft::ghost_log_fields::apply_set(t6, LogField::VotesGranted, LogValue::VIntSet(s0.votes_granted));
        proof {
            lemma_pre(perm0, s0, vgc, LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()), w1);
            lemma_pre(perm0, t1, rc, LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty()), w2);
            lemma_pre(perm0, t2, sc, LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty()), w3);
            lemma_pre(perm0, t3, true, LogField::Role, LogValue::VRole(LServerRole::Leader), w4);
            lemma_pre(perm0, t4, true, LogField::MatchIndex, LogValue::VU64Map(Map::<u64, u64>::empty()), w5);
            lemma_pre(perm0, t5, true, LogField::NextIndex, LogValue::VU64Map(Map::<u64, u64>::empty()), w6);
            lemma_pre(perm0, t6, true, LogField::VotesGranted, LogValue::VIntSet(s0.votes_granted), w7);
            assert(crate::protocol::ghost_log_handle::apply_all::<crate::protocol::Raft::ghost_log::RaftP>(t7, w7) == t7);
            assert(t7 == post0);
            assert(crate::protocol::ghost_log_handle::apply_all::<crate::protocol::Raft::ghost_log::RaftP>(s0, w0) == post0);
            assert(LBecomeLeader(s0, post0, self.c@, seg_sends(self.log@@)));
            assert(perm0.sends.take(seg_sends(self.log@@).len() as int) =~= seg_sends(self.log@@));
            self.log.borrow_mut().certify_with(perm0, w0);
        }
        let ghost pre_reset = *self;
        self.reset(term);
        proof { Raft::<T>::lemma_core_frame(&pre_reset, self); } // [A14 L3]
        proof { assert(self.log@.held() == Some((perm0, w3))); } // [experiment] `reset` recorded the permission's first writes
        self.r.leader_id = self.id;
        self.r.state = StateRole::Leader;
        self.ghost_set(Ghost(LogField::Role), Ghost(LogValue::VRole(LServerRole::Leader)));
        self.ghost_set(Ghost(LogField::MatchIndex), Ghost(LogValue::VU64Map(Map::<u64, u64>::empty())));
        self.ghost_set(Ghost(LogField::NextIndex), Ghost(LogValue::VU64Map(Map::<u64, u64>::empty())));
        // LBecomeLeader keeps votes_granted; the tally reset is re-recorded
        // as the spec's value (the V1 shadow is frozen outside Candidate)
        self.ghost_set(Ghost(LogField::VotesGranted), Ghost(LogValue::VIntSet(s0.votes_granted)));
        proof {
            assert(self.match_view() =~= Map::<u64, u64>::empty());
            // [experiment] every write of the permission is recorded: the state is the permission's, from the
            // handle's own invariant (the action was shown before the first write, not here)
            assert(self.log@.held() == Some((perm0, w7)));
            self.log.borrow().lemma_owed();
            assert(replay(self.log@@) == post0);
        }
        let ghost pre_close_log = self.log@@; // [B45, R2' (P3)]
        self.close_seg_done(Ghost(perm0));
        proof {
            // [B45, R2' (P3)] the leader's persisted index stands at its log at its election
            assert(self.r.raft_log.persisted == old(self).r.raft_log.persisted);
            assert(self.r.raft_log.spec_last_index() == old(self).r.raft_log.spec_last_index());
            assert(replay(self.log@@) == self.state_view());
            assert(self.state_view().log.len() == self.r.raft_log.spec_last_index());
            crate::ports::raftrs::certs::lemma_lead_witness_close(pre_close_log, self.r.raft_log.persisted, self.r.term as int);
            reveal(crate::ports::raftrs::certs::persisted_ok_log);
            assert(self.persisted_rests());
        }

        let last_index = self.raft_log.last_index();
        // If there is only one peer, it becomes leader after campaigning
        // so all logs must be persisted.
        // If not, it becomes leader after sending RequestVote msg.
        // Since all logs must be persisted before sending RequestVote
        // msg and logs can not be changed when it's (pre)candidate, the
        // last index is equal to persisted index when it becomes leader.
        assert_eq!(last_index, self.raft_log.persisted);

        // Update uncommitted state
        self.r.uncommitted_state.uncommitted_size = 0;
        self.r.uncommitted_state.last_log_tail_index = last_index;

        // Followers enter replicate mode when they've been successfully probed
        // (perhaps after having received a snapshot as a result). The leader is
        // trivially in this state. Note that r.reset() has initialized this
        // progress with the last index already.
        let id = self.id;
        let ghost prs0 = self.prs;
        let ghost pre = *self;
        self.mut_prs().get_mut(id).unwrap().become_replicate();
        proof {
            ProgressTracker::lemma_wf_insert(prs0, self.prs, id, self.prs.progress@[id]);
            assert forall|idx: u64| #[trigger] pre.prs.progress@.contains_key(idx) implies
                self.prs.progress@[idx].matched == pre.prs.progress@[idx].matched by {
                if idx != id { assert(self.prs.progress@[idx] == pre.prs.progress@[idx]); }
            }
            Self::lemma_match_view_same(&pre, self);
        }

        // Conservatively set the pending_conf_index to the last index in the
        // log. There may or may not be a pending config change, but it's
        // safe to delay any future proposals until we commit all our
        // pending log entries, and scanning the entire tail of the log
        // could be expensive.
        self.r.pending_conf_index = last_index;

        proof {
            assert forall|idx: u64| #[trigger] self.prs.progress@.contains_key(idx) implies
                self.prs.progress@[idx].matched <= self.r.raft_log.spec_last_index()
                && self.prs.progress@[idx].next_idx <= self.r.raft_log.spec_last_index() + 1
                && self.prs.progress@[idx].pending_request_snapshot == INVALID_INDEX
                && self.prs.progress@[idx].pending_snapshot <= self.r.raft_log.spec_last_index() by {
                if idx != id { assert(self.prs.progress@[idx] == pre.prs.progress@[idx]); }
            }
            assert(self.wf());
            assert(self.gate_base());
            assert(self.gate_role());
            assert(self.c_bound());
            assert(self.state_view() == pre.state_view());
            assert(self.coupled());
            assert(self.role_inv());
            assert(self.wire_ok());
            assert(self.inv());
        }
        // No need to check result because append_entry never refuse entries
        // which size is zero
        if !self.append_entry(&mut vec![Entry::default()]) { // [port, T5] `&mut [..]` as a Vec
            panic!("appending an empty entry should never be dropped")
        }

        info!(
            self.logger,
            "became leader at term {term}",
            term = self.term;
        );
        trace!(self.logger, "EXIT become_leader");
    }

    // Campaign to attempt to become a leader.
    //
    // If prevote is enabled, this is handled as well.
    #[doc(hidden)]
    // [port, T3] byte-string tags are outside the Verus subset: the verified
    // body takes `CampaignType`; this entry point keeps raft-rs's signature.
    #[verifier::external_body]
    pub fn campaign(&mut self, campaign_type: &'static [u8])
        requires old(self).wf(), old(self).headroom(), old(self).r.promotable,
        ensures self.wf(),
    {
        let kind = if campaign_type == CAMPAIGN_PRE_ELECTION {
            CampaignType::PreElection
        } else if campaign_type == CAMPAIGN_TRANSFER {
            CampaignType::Transfer
        } else {
            CampaignType::Election
        };
        self.campaign_kind(kind)
    }

    // [port, A2] `campaign` and `poll` recurse into each other (pre-vote won →
    // real election); the recursion is bounded by the PreCandidate → Candidate
    // transition, which is not expressed as a measure.
    #[verifier::exec_allows_no_decreases_clause]
    // [A3] LTimeout: a Tick group opened here, closed in `poll` once the
    // self-vote is tallied; the RequestVote copies sent below carry its one
    // semantic send (rule E1) and, as their second component, the CommitInfo
    // of an LShareCommit recorded here. A pre-vote copy is that CommitInfo
    // alone (the pre-vote round changes no modeled state).
    #[verifier::spinoff_prover] // [fix F10] (B45) the Readies' term-and-vote clause of `inv` tipped it over its limit
    pub fn campaign_kind(&mut self, campaign_type: CampaignType)
        requires old(self).inv(), old(self).headroom(), old(self).r.promotable,
            old(self).r.state != StateRole::Leader,
            // [A9] no committed configuration entry waits to be applied (`hup`'s scan)
            log_conf_free(old(self).log_view(), old(self).conf_g(), old(self).r.raft_log.committed as int),
            old(self).singleton_persisted(), // [0b-0 B23]
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.inv(), (self.c == old(self).c && self.universe == old(self).universe), self.r.id == old(self).r.id,
            self.r.term >= old(self).r.term,
            campaign_type != CampaignType::PreElection ==> self.r.state != StateRole::PreCandidate,
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        let ghost mut tp_c: RPerm = arbitrary();
        let (vote_msg, term) = if campaign_type == CampaignType::PreElection {
            self.become_pre_candidate();
            // Pre-vote RPCs are sent for next term before we've incremented self.term.
            (MessageType::MsgRequestPreVote, self.term + 1)
        } else {
            self.open_tick();
            // [experiment] the Timeout permission before `become_candidate` records anything: its writes, the
            // candidate's own vote (`poll`), then the vote request
            let ghost p0 = *self;
            proof {
                let tp = Self::timeout_perm(&p0);
                let rest = wr(true, LogField::VotesGranted, Self::own_vote(&p0), no_sets());
                p0.lemma_timeout_perm();
                assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
                assert(tp.sends.take(0) =~= seg_sends(self.log@@));
                self.log.borrow_mut().certify_with(tp, Self::bc_sets(&p0, rest));
                let p1 = *self;
                assert(Self::bc_sets(&p1, rest) == Self::bc_sets(&p0, rest));
                Self::lemma_bc_sets(&p1, tp, replay(p0.log@@), rest);
                assert(Self::bc_held(&p1) == Some((tp, rest)));
            }
            self.become_candidate();
            proof {
                assert(self.log@.held() == Some((Self::timeout_perm(&p0), wr(true, LogField::VotesGranted, Self::own_vote(&p0), no_sets()))));
                assert(Self::timeout_perm(&p0).sends =~= seq![self.rv_view()]);
                assert(Self::own_vote(&p0) == LogValue::VIntSet(self.votes_g().insert(rank(self.universe(), self.r.id))));
                tp_c = Self::timeout_perm(&p0);
            }
            (MessageType::MsgRequestVote, self.term)
        };
        let self_id = self.id;
        let ghost pre_poll = *self;
        let ghost pre_election = campaign_type == CampaignType::PreElection;
        proof {
            if pre_election { self.lemma_closed_at_boundary(); }
            // [A13] W2: an election's tally closes under the Tick group opened above
            if !pre_election {
                assert(seg_trigger(self.log@@) == Some(GEntry::Tick));
                assert(self.no_read_answer_trigger());
            }
        }
        if VoteResult::Won == self.poll(self_id, vote_msg, true, Ghost(true), Ghost(pre_poll.log@@), Ghost(tp_c)) {
            // We won the election after voting for ourselves (which must mean that
            // this is a single-node cluster).
            return;
        }
        // the semantic sends the copies below carry: the RequestVote of LTimeout
        // (recorded in `poll`; a pre-vote copy has none) and the CommitInfo of an
        // LShareCommit, recorded here in a Tick group of its own
        let ghost rv = if pre_election { pre_poll.share_view() } else { pre_poll.rv_view() };
        let ghost ci = pre_poll.share_view();
        let ghost l_poll = self.log@@;
        proof { assert(ci == self.share_view()); }
        self.open_tick();
        self.share_commit_seg(Ghost(0int), Ghost(true));
        let ghost k_ci = self.log@@.len() - 2;
        proof {
            assert(self.log@@[k_ci] == GEntry::Send(0int, ci));
            if !pre_election {
                // LTimeout's send, recorded in `poll`
                let k = choose|k: int| 0 <= k < l_poll.len() && l_poll[k] == GEntry::Send(0int, rv);
                assert(self.log@@[k] == GEntry::Send(0int, rv));
            }
        }
        proof { assert(exists|k: int| 0 <= k < self.log@@.len() && self.log@@[k] == GEntry::Send(0int, rv)); }
        proof { assert(exists|k: int| 0 <= k < self.log@@.len() && self.log@@[k] == GEntry::Send(0int, ci)); }

        let (commit, commit_term) = self.raft_log.commit_info();
        let mut voters = [0; 7];
        let mut voter_cnt = 0;

        // Only send vote request to voters.
        // [port, T3] `for id in ..ids().iter()` (a Vec in the port) as an index
        // loop; `continue` (unsupported in Verus for-loops) as an if-guard
        let ghost r0 = self.r;
        let ghost prs0 = self.prs;
        let ghost l0 = self.log@@;
        let ids = self.prs.conf().voters().ids().iter();
        for k in 0..ids.len()
            invariant self.inv(), self.r == r0, self.prs == prs0, voter_cnt <= 7,
                self.log@@ == l0,
                term == (if pre_election { self.r.term + 1 } else { self.r.term as int }), term > 0,
                vote_msg == (if pre_election { MessageType::MsgRequestPreVote } else { MessageType::MsgRequestVote }),
                self_id == self.r.id,
                commit == self.r.raft_log.committed,
                commit_term as int == (if self.r.raft_log.committed == 0 { 0int } else { self.r.raft_log.spec_term_at(self.r.raft_log.committed as int) }),
                exists|k: int| 0 <= k < self.log@@.len() && self.log@@[k] == GEntry::Send(0int, rv),
                exists|k: int| 0 <= k < self.log@@.len() && self.log@@[k] == GEntry::Send(0int, ci),
                rv == (if pre_election { self.share_view() } else { self.rv_view() }),
                ci == self.share_view(),
        {
            let id = ids[k];
            if id != self_id {
                if voter_cnt == voters.len() {
                    self.log_broadcast_vote(vote_msg, &voters);
                    voter_cnt = 0;
                }
                voters[voter_cnt] = id;
                voter_cnt += 1;
                let mut m = new_message(id, vote_msg, None);
                m.term = term;
                m.index = self.raft_log.last_index();
                m.log_term = self.raft_log.last_term();
                m.commit = commit;
                m.commit_term = commit_term;
                if campaign_type == CampaignType::Transfer {
                    m.context = campaign_transfer_context();
                }
                let ghost pre_send = *self;
                self.r.send(m, &mut self.msgs);
                proof {
                    let x = self.msgs@.last();
                    assert(x == self.r.spec_sent(m));
                    assert(msg_view(self.universe(), x) == rv);
                    assert(msg_view_at(self.universe(), x, 0) == rv);
                    assert(comp_recorded_in(self.log@@, self.universe(), x, 0));
                    assert(comps_recorded_in(self.log@@, self.universe(), x, 0));
                    assert(comps_recorded_in(self.log@@, self.universe(), x, 1));
                    if pre_election {
                        assert(msg_view_count(x) == 1);
                    } else {
                        // the copy's second component is the CommitInfo shared above
                        assert(msg_view_at(self.universe(), x, 1) == ci);
                        assert(comp_recorded_in(self.log@@, self.universe(), x, 1));
                        assert(comps_recorded_in(self.log@@, self.universe(), x, 2));
                        assert(msg_view_count(x) == 2);
                    }
                    assert(self.wire_recorded(x));
                    self.lemma_wire_ok_copy(pre_send, x);
                }
            }
        }
        if voter_cnt > 0 {
            self.log_broadcast_vote(vote_msg, &voters[0..voter_cnt]); // [port, T3] `[..n]` as `[0..n]`
        }
    }

    #[inline]
    fn log_broadcast_vote(&self, t: MessageType, ids: &[u64]) {
        info!(
            self.logger,
            "broadcasting vote request";
            "type" => ?t,
            "term" => self.term,
            "log_term" => self.raft_log.last_term(),
            "log_index" => self.raft_log.last_index(),
            "to" => ?ids,
        );
    }

    /// [port, A3] The network-boundary validator: decides `step_pre(m)` from
    /// the message and the node's own state, so that the host never has to
    /// establish it by trust. Every conjunct of `step_pre` is one check here.
    /// [A9] A configuration proposal's shape, decided at the boundary: the
    /// payload decodes to one change of a non-zero node, [A9-2] to a leave (the
    /// Auto transition, no changes), or to an entry into a joint configuration (any
    /// other transition, or several changes) of changes of non-zero nodes.
    pub fn conf_proposal_shape_ok(e: &Entry) -> (r: bool)
        ensures r == gated_conf_payload(e.entry_type, e.data@),
    {
        let cc = if e.get_entry_type() == EntryType::EntryConfChange {
            match parse_conf_change_v1(e.get_data()) {
                Some(v1) => conf_change_into_v2(v1),
                None => { return false; }
            }
        } else if e.get_entry_type() == EntryType::EntryConfChangeV2 {
            match parse_conf_change_v2(e.get_data()) {
                Some(cc) => cc,
                None => { return false; }
            }
        } else {
            return false;
        };
        let changes = cc.get_changes();
        let n = changes.len();
        let auto = cc.get_transition() == ConfChangeTransition::Auto;
        proof { lemma_gated_shapes_exclusive(cc_v2_view(cc)); }
        if auto && n == 0 {
            return true;   // a leave
        }
        if auto && n == 1 {   // a simple change ([A9-2] of any kind, learners included)
            return changes[0].get_node_id() != 0;
        }
        if n == 0 {
            proof {
                let v = cc_v2_view(cc);
                assert(v.changes.len() == 0 && v.transition != ConfChangeTransition::Auto);
                assert(!simple_shape(v) && !leave_shape(v) && !enter_shape(v));
            }
            return false;   // a transition with no changes: outside the gate
        }
        // an entry into a joint configuration: every single is a voter change of a non-zero node
        let mut k: usize = 0;
        while k < n
            invariant
                k <= n, n == changes@.len(), changes@ == cc_v2_view(cc).changes,
                payload_cc(e.entry_type, e.data@) == Some(cc_v2_view(cc)),
                cc_v2_view(cc).transition != ConfChangeTransition::Auto || n > 1, n >= 1,
                forall|j: int| 0 <= j < k ==> (#[trigger] changes@[j]).node_id != 0,
            decreases n - k,
        {
            if changes[k].get_node_id() == 0 {
                proof {
                    let v = cc_v2_view(cc);
                    assert(v.changes[k as int] == changes@[k as int]);
                    assert(!gated_singles(v.changes));
                    assert(!enter_shape(v) && !simple_shape(v) && !leave_shape(v));
                }
                return false;
            }
            k += 1;
        }
        true
    }

    /// [fix F1 B50] `step_pre`'s applied clause, decided: every entry of the append at or below
    /// the applied index is one this log holds, with the same term.
    fn append_keeps_applied(&self, m: &Message) -> (r: bool)
        requires self.inv(),
        ensures r ==> forall|i: int| 0 <= i < m.entries@.len() && m.entries@[i].index <= self.r.raft_log.applied
            ==> #[trigger] m.entries@[i].index <= self.r.raft_log.spec_last_index()
                && self.r.raft_log.spec_match_term(m.entries@[i].index as int, m.entries@[i].term as int),
    {
        let first = self.raft_log.first_index();
        let last = self.raft_log.last_index();
        let n = m.entries.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n, n == m.entries@.len(), self.inv(),
                first as int == self.r.raft_log.spec_first_index(), last as int == self.r.raft_log.spec_last_index(),
                forall|j: int| 0 <= j < i && m.entries@[j].index <= self.r.raft_log.applied
                    ==> #[trigger] m.entries@[j].index <= self.r.raft_log.spec_last_index()
                        && self.r.raft_log.spec_match_term(m.entries@[j].index as int, m.entries@[j].term as int),
            decreases n - i,
        {
            let e = &m.entries[i];
            if e.index <= self.raft_log.applied {
                if e.index < first || e.index > last {
                    return false;
                }
                match self.raft_log.term(e.index) {
                    Ok(t) => { if t != e.term { return false; } }
                    Err(_) => { return false; }
                }
            }
            i += 1;
        }
        true
    }

    pub fn valid_incoming(&self, m: &Message) -> (r: bool)
        requires
            self.inv(), // [A7] the B26 check reads the log under the gate
            // [A10 B40] a snapshot's ghost half is the caller's
            (m.msg_type == MessageType::MsgSnapshot && m.snapshot is Some)
                ==> crate::ports::raftrs::coupling::snapshot_ok_ghost(self.universe(), self.c@, m.snapshot.unwrap()),
        ensures r ==> self.step_pre(*m),
    {
        if m.term == u64::MAX {
            return false;
        }
        let t = m.get_msg_type();
        if crate::ports::raftrs::raw_node::RawNode::<T>::gated_msg_type(t) {
            return false;
        }
        // [port, A8] a read answer (MsgReadIndexResp) is a modeled wire message too
        if matches!(t, MessageType::MsgRequestVote | MessageType::MsgRequestVoteResponse
            | MessageType::MsgAppend | MessageType::MsgAppendResponse
            | MessageType::MsgHeartbeat | MessageType::MsgHeartbeatResponse
            | MessageType::MsgRequestPreVote | MessageType::MsgRequestPreVoteResponse | MessageType::MsgReadIndexResp | MessageType::MsgSnapshot)
            && self.prs.get(m.from).is_none()
        {
            return false;
        }
        // [port, A8] (as above)
        if matches!(t, MessageType::MsgRequestVote | MessageType::MsgRequestVoteResponse
            | MessageType::MsgAppend | MessageType::MsgAppendResponse
            | MessageType::MsgHeartbeat | MessageType::MsgHeartbeatResponse
            | MessageType::MsgRequestPreVote | MessageType::MsgRequestPreVoteResponse | MessageType::MsgReadIndexResp | MessageType::MsgSnapshot)
            && (m.term == 0 || m.from == self.id || m.from == INVALID_ID)
        {
            return false;
        }
        if matches!(t, MessageType::MsgHup | MessageType::MsgBeat | MessageType::MsgUnreachable | MessageType::MsgCheckQuorum | MessageType::MsgSnapStatus) && m.term != 0 {
            return false;
        }
        let last = self.raft_log.last_index();
        match m.get_msg_type() {
            MessageType::MsgHup =>
                self.term < u64::MAX - 1 && last <= u64::MAX - 2 && m.term < u64::MAX - 1   // [fix F7, F8] no `promotable`, no applied snapshot
                && (self.prs.conf.voters.incoming_len() != 1 || self.raft_log.persisted == last), // [0b-0 B23]
            MessageType::MsgTimeoutNow =>
                (!self.promotable || (self.term < u64::MAX - 1 && last <= u64::MAX - 2 && m.term < u64::MAX - 1)) // [fix F8] no applied snapshot
                && (self.prs.conf.voters.incoming_len() != 1 || self.raft_log.persisted == last) // [0b-0 B23]
                && m.term <= self.term, // [A7-4 B28]
            // [A7-4 B28 / B29]
            MessageType::MsgTransferLeader => m.term <= self.term
                && (m.term == 0 || m.term != self.term || self.state != StateRole::Follower || self.leader_id == INVALID_ID),
            MessageType::MsgAppendResponse =>
                m.index < u64::MAX && m.reject_hint < u64::MAX && (m.reject || m.index <= last)
                && m.request_snapshot == INVALID_INDEX,
            MessageType::MsgRequestVoteResponse | MessageType::MsgRequestPreVoteResponse =>
                last <= u64::MAX - 2 && (self.state != StateRole::PreCandidate || self.term < u64::MAX - 1)
                && (self.state != StateRole::Candidate || self.raft_log.persisted == last) // [0b-0 B23]
                && (t != MessageType::MsgRequestPreVoteResponse || m.reject || (m.commit == 0 && m.commit_term == 0)) // [A7 B24]
                && (t != MessageType::MsgRequestPreVoteResponse || self.state != StateRole::PreCandidate
                    || self.prs.conf.voters.incoming_len() != 1 || self.raft_log.persisted == last), // [A7 B23]
            MessageType::MsgPropose =>
                (m.entries.len() as u64) <= u64::MAX - 1 - last
                && m.entries.len() == 1 && m.term == 0
                && (m.entries[0].get_entry_type() == EntryType::EntryNormal || Self::conf_proposal_shape_ok(&m.entries[0])), // [A9]
            MessageType::MsgAppend =>
                append_msg_ok(m) && (m.index == 0 || m.log_term > 0) && (m.index != 0 || m.log_term == 0)
                // [A10 B38] the committed entry's term is at most the prev's (or prev is below commit)
                && (m.index < self.raft_log.committed || self.raft_log.committed < self.raft_log.first_index()
                    || (match self.raft_log.term(self.raft_log.committed) { Ok(t) => t <= m.log_term, Err(_) => false }))
                && (m.index < self.raft_log.committed || self.append_keeps_applied(m)), // [fix F1 B50]
            // [A8 B32] (B31, the context's freshness, is the caller's: `requires`)
            MessageType::MsgReadIndex => (m.entries.len() == 0 || m.entries[0].get_data().len() > 0) && m.term == 0 // [fix F2] no entries: dropped by the leader
                && (self.state != StateRole::Leader || self.read_only.next_id < u64::MAX) // [fix F9] // [port, T3] `.len()` through the `Arc` has no spec
                && (m.from == INVALID_ID || self.prs.progress.contains_key(&m.from)),
            // [A7 B26] asked from above this node's term, only one whose commit position this
            // node would not adopt ([fix F3] B25 deleted)
            MessageType::MsgRequestPreVote =>
                (m.term - 1 <= self.term
                    || !(m.commit != 0 && m.commit_term != 0 && m.commit > self.raft_log.committed
                        && self.state != StateRole::Leader && self.raft_log.match_term(m.commit, m.commit_term))),
            MessageType::MsgHeartbeat => m.commit <= last,
            // [A10 B40] the wire half of `snapshot_ok`
            MessageType::MsgSnapshot => m.has_snapshot() && {
                let meta = m.get_snapshot().get_metadata();
                meta.index >= 1 && meta.index < u64::MAX && meta.term >= 1 && meta.conf_state.is_some()
            },
            _ => true,
        }
    }

    /// [port, A3] `step` behind the validator: a message that does not
    /// satisfy `step_pre` is refused with `Error::StepInvalid` instead of
    /// being a precondition the caller has to discharge.
    pub fn step_checked(&mut self, m: Message) -> Result<()>
        requires old(self).inv(),
            old(self).propose_in_universe(m), // [A9 B34]
            // [A10 B40] a snapshot's ghost half is the caller's
            (m.msg_type == MessageType::MsgSnapshot && m.snapshot is Some)
                ==> crate::ports::raftrs::coupling::snapshot_ok_ghost(old(self).universe(), old(self).c@, m.snapshot.unwrap()),
        ensures self.inv(),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        if !self.valid_incoming(&m) {
            return Err(Error::StepInvalid);
        }
        self.step(m)
    }

    /// Steps the raft along via a message. This should be called everytime your raft receives a
    /// message from a peer.
    // [A3] The dispatcher. A wire message opens its Recv group here; a
    // higher term closes LStepDown first; the handlers below close the
    // message's own action(s) under the same trigger; `settle` rolls a
    // group back when nothing happened.
    #[verifier::rlimit(200)] // [A9+] 120 passed with the local (PyPI) z3 but not with the release z3 on CI
    #[verifier::spinoff_prover] // [fix F10] (B45) the Readies' term-and-vote clause of `inv` tipped it over its limit
    pub fn step(&mut self, m: Message) -> Result<()>
        requires old(self).inv(), old(self).step_pre(m), old(self).propose_in_universe(m), // [A9 B34]
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::recvs_of(old(self).universe(), old(self).log@@, self.log@@, m), self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        let ghost l_entry = self.log@@;
        // [A7-1] a Recv group opens only for a message with a component (`recv_modeled`):
        // an unmodeled wire message (forwarded proposal, transfer, ...) and a granted
        // pre-vote answer are zero-send messages the certificate does not see.
        let ghost wire = recv_modeled(m);
        self.open_recv_if(Ghost(wire), Ghost(rank(self.universe(), m.from)), Ghost(msg_view(self.universe(), m)));
        proof { reveal(crate::ports::raftrs::surface::bindings::recvs_of); assert(crate::ports::raftrs::surface::bindings::recvs_of(self.universe(), l_entry, self.log@@, m)); } // [A19] the receipt reads `m`
        // Handle the message term, which may result in our stepping down to a follower.
        if m.term == 0 {
            // local message
        } else if m.term > self.term {
            if m.get_msg_type() == MessageType::MsgRequestVote
                || m.get_msg_type() == MessageType::MsgRequestPreVote
            {
                let force = crate::ports::raftrs::shims::bytes_eq(m.context.as_slice(), campaign_transfer_context().as_slice()); // [port, T3] byte-slice `==`
                let in_lease = self.check_quorum
                    && self.leader_id != INVALID_ID
                    && self.election_elapsed < self.election_timeout;
                if !force && in_lease {
                    // if a server receives RequestVote request within the minimum election
                    // timeout of hearing from a current leader, it does not update its term
                    // or grant its vote
                    //
                    // This is included in the 3rd concern for Joint Consensus, where if another
                    // peer is removed from the cluster it may try to hold elections and disrupt
                    // stability.
                    info!(
                        self.logger,
                        "[logterm: {log_term}, index: {log_index}, vote: {vote}] ignored vote from \
                         {from} [logterm: {msg_term}, index: {msg_index}]: lease is not expired",
                        log_term = self.raft_log.last_term(),
                        log_index = self.raft_log.last_index(),
                        vote = self.vote,
                        from = m.from,
                        msg_term = m.log_term,
                        msg_index = m.index;
                        "term" => self.term,
                        "remaining ticks" => self.election_timeout - self.election_elapsed,
                        "msg type" => ?m.get_msg_type(),
                        "leader_id" => self.leader_id,
                    );

                    // [A7-4] the vote is ignored under the lease: nothing happened, the
                    // message's group is rolled back
                    self.settle(Ghost(l_entry));
                    return Ok(());
                }
            }

            if m.get_msg_type() == MessageType::MsgRequestPreVote
                || (m.get_msg_type() == MessageType::MsgRequestPreVoteResponse && !m.reject)
            {
                // For a pre-vote request:
                // Never change our term in response to a pre-vote request.
                //
                // For a pre-vote response with pre-vote granted:
                // We send pre-vote requests with a term in our future. If the
                // pre-vote is granted, we will increment our term when we get a
                // quorum. If it is not, the term comes from the node that
                // rejected our vote so we should become a follower at the new
                // term.
            } else {
                info!(
                    self.logger,
                    "received a message with higher term from {from}",
                    from = m.from;
                    "term" => self.term,
                    "message_term" => m.term,
                    "msg type" => ?m.get_msg_type(),
                );
                let ghost s_entry = replay(self.log@@);
                // [A7-4] only a modeled message carries a term above this node's (the local
                // types carry none, the transfer types at most this node's: B28), and it
                // opened a group (a pre-vote request or grant never reaches this branch)
                proof { assert(recv_modeled(m)); }
                // [experiment] StepDown: the permission before `become_follower` records anything
                let ghost dperm = RPerm { label: ActionLabel::StepDown { new_term: m.term as int }, sends: Seq::<LRaftMessage>::empty(),
                    post: LState { current_term: m.term as int, role: LServerRole::Follower, has_voted: false, voted_for: 0int,
                        votes_granted: Set::<int>::empty(), pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), ..s_entry } };
                proof {
                    let p0 = *self;
                    Self::lemma_bf_sets(&p0, m.term, dperm, s_entry, no_sets());
                    lemma_no_sets(Self::bf_state(s_entry, &p0, m.term));
                    assert(Self::bf_state(s_entry, &p0, m.term) == dperm.post);
                    assert(LStepDown(s_entry, dperm.post, self.c@, m.term as int, dperm.sends));
                    assert(dperm.sends.take(0) =~= dperm.sends);
                    self.log.borrow_mut().certify_with(dperm, Self::bf_sets(&p0, m.term, no_sets()));
                    let p1 = *self;
                    assert(Self::bf_sets(&p1, m.term, no_sets()) == Self::bf_sets(&p0, m.term, no_sets()));
                    Self::lemma_bf_sets(&p1, m.term, dperm, s_entry, no_sets());
                }
                if m.get_msg_type() == MessageType::MsgAppend
                    || m.get_msg_type() == MessageType::MsgHeartbeat
                    || m.get_msg_type() == MessageType::MsgSnapshot
                {
                    self.become_follower(m.term, m.from);
                } else {
                    self.become_follower(m.term, INVALID_ID);
                }
                proof {
                    self.lemma_seg_dsts_ok_no_sends(ActionLabel::StepDown { new_term: m.term as int });
                }
                self.close_seg_done(Ghost(dperm));
            }
        } else if m.term < self.term {
            if (self.check_quorum || self.pre_vote)
                && (m.get_msg_type() == MessageType::MsgHeartbeat
                    || m.get_msg_type() == MessageType::MsgAppend)
            {
                // We have received messages from a leader at a lower term. It is possible
                // that these messages were simply delayed in the network, but this could
                // also mean that this node has advanced its term number during a network
                // partition, and it is now unable to either win an election or to rejoin
                // the majority on the old term. If checkQuorum is false, this will be
                // handled by incrementing term numbers in response to MsgVote with a higher
                // term, but if checkQuorum is true we may not advance the term on MsgVote and
                // must generate other messages to advance the term. The net result of these
                // two features is to minimize the disruption caused by nodes that have been
                // removed from the cluster's configuration: a removed node will send MsgVotes
                // which will be ignored, but it will not receive MsgApp or MsgHeartbeat, so it
                // will not create disruptive term increases, by notifying leader of this node's
                // activeness.
                // The above comments also true for Pre-Vote
                //
                // When follower gets isolated, it soon starts an election ending
                // up with a higher term than leader, although it won't receive enough
                // votes to win the election. When it regains connectivity, this response
                // with "pb.MsgAppResp" of higher term would force leader to step down.
                // However, this disruption is inevitable to free this stuck node with
                // fresh election. This can be prevented with Pre-Vote phase.
                let to_send = new_message(m.from, MessageType::MsgAppendResponse, None);
                let ghost pre_send = *self;
                // [A7] the answer to a stale leader claims nothing (index 0): the spec's
                // refusal LRejectAppendEntries (its first guard, `ae_term < current_term`)
                let ghost v = msg_view(self.universe(), m);
                let ghost lbl = ActionLabel::RejectAppendEntries {
                    ae_term: v->AppendEntries_term, ae_prev_index: v->AppendEntries_prev_index,
                    ae_prev_term: v->AppendEntries_prev_term, ae_has_entry: v->AppendEntries_has_entry,
                };
                // [SR] certified, then recorded, then handed out: the message the wrapper will queue is `spec_sent`'s
                let ghost sent = self.r.spec_sent(to_send);
                let ghost perm = RPerm { label: lbl, post: replay(self.log@@), sends: seq![msg_view(self.universe(), sent)] };
                proof {
                    assert(perm.sends =~= seq![LRaftMessage::AppendResponse {
                        term: self.r.term as int, success: false, match_index: 0int, follower: self.c@.my_id, read_ctx: 0int,
                    }]);
                    assert(replay(self.log@@) == seg_state(self.log@@));
                    assert(LRejectAppendEntries(seg_state(self.log@@), replay(self.log@@), self.c@,
                        v->AppendEntries_term, v->AppendEntries_prev_index, v->AppendEntries_prev_term,
                        v->AppendEntries_has_entry, perm.sends));
                    assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
                    assert(perm.sends.take(0) =~= seg_sends(self.log@@));
                    assert(certified(self.log@@, self.c@, perm));
                    // [experiment] the permission is the handle's before the send is recorded; it lists no write
                    lemma_no_sets(perm.post);
                    self.log.borrow_mut().certify_with(perm, no_sets());
                    assert(next_send(self.log@@, perm, msg_view(self.universe(), sent)));
                }
                self.ghost_send_perm(Ghost(rank(self.universe(), sent.to)), Ghost(msg_view(self.universe(), sent)), Ghost(perm));
                self.r.send(to_send, &mut self.msgs);
                proof {
                    assert(self.msgs@.last() == sent);
                    self.lemma_wire_ok_send(pre_send, self.msgs@.last());
                    assert(seg_sends(self.log@@) =~= seq![LRaftMessage::AppendResponse {
                        term: self.r.term as int, success: false, match_index: 0int, follower: self.c@.my_id, read_ctx: 0int,
                    }]);
                    assert(replay(self.log@@) == seg_state(self.log@@));
                    assert(LRejectAppendEntries(seg_state(self.log@@), replay(self.log@@), self.c@,
                        v->AppendEntries_term, v->AppendEntries_prev_index, v->AppendEntries_prev_term,
                        v->AppendEntries_has_entry, seg_sends(self.log@@)));
                    self.lemma_seg_dsts_ok_to(rank(self.universe(), m.from), lbl);
                }
                self.close_seg_done(Ghost(perm));
            } else if m.get_msg_type() == MessageType::MsgRequestPreVote {
                // Before pre_vote enable, there may be a receiving candidate with higher term,
                // but less log. After update to pre_vote, the cluster may deadlock if
                // we drop messages with a lower term.
                info!(
                    self.logger,
                    "{} [log_term: {}, index: {}, vote: {}] rejected {:?} from {} [log_term: {}, index: {}] at term {}",
                    self.id,
                    self.raft_log.last_term(),
                    self.raft_log.last_index(),
                    self.vote,
                    m.get_msg_type(),
                    m.from,
                    m.log_term,
                    m.index,
                    self.term,
                );

                let mut to_send = new_message(m.from, MessageType::MsgRequestPreVoteResponse, None);
                to_send.term = self.term;
                to_send.reject = true;
                let ghost pre_send = *self;
                let ghost s0 = seg_state(self.log@@);
                // [A7] the refusal carries no commit position: an empty share (LShareCommit
                // with 0/0) at this term, nothing changes
                // [SR] certified, then recorded, then handed out: the message the wrapper will queue is `spec_sent`'s
                let ghost sent = self.r.spec_sent(to_send);
                let ghost perm = RPerm { label: ActionLabel::ShareCommit { commit: 0int, commit_term: 0int }, post: replay(self.log@@), sends: seq![msg_view(self.universe(), sent)] };
                proof {
                    assert(perm.sends =~= seq![LRaftMessage::CommitInfo {
                        term: self.r.term as int, commit: 0int, commit_term: 0int,
                    }]);
                    assert(replay(self.log@@) == s0);
                    self.lemma_share_commit(s0, 0int, 0int, perm.sends);
                    assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
                    assert(perm.sends.take(0) =~= seg_sends(self.log@@));
                    assert(certified(self.log@@, self.c@, perm));
                    // [experiment] the permission is the handle's before the send is recorded; it lists no write
                    lemma_no_sets(perm.post);
                    self.log.borrow_mut().certify_with(perm, no_sets());
                    assert(next_send(self.log@@, perm, msg_view(self.universe(), sent)));
                }
                self.ghost_send_perm(Ghost(rank(self.universe(), sent.to)), Ghost(msg_view(self.universe(), sent)), Ghost(perm));
                self.r.send(to_send, &mut self.msgs);
                proof {
                    assert(self.msgs@.last() == sent);
                    self.lemma_wire_ok_send(pre_send, self.msgs@.last());
                    assert(seg_sends(self.log@@) =~= seq![LRaftMessage::CommitInfo {
                        term: self.r.term as int, commit: 0int, commit_term: 0int,
                    }]);
                    assert(replay(self.log@@) == s0);
                    self.lemma_share_commit(s0, 0int, 0int, seg_sends(self.log@@));
                    self.lemma_seg_dsts_ok_to(rank(self.universe(), m.from), ActionLabel::ShareCommit { commit: 0int, commit_term: 0int });
                }
                self.close_seg_done(Ghost(perm));
            } else {
                // ignore other cases
                info!(
                    self.logger,
                    "ignored a message with lower term from {from}",
                    from = m.from;
                    "term" => self.term,
                    "msg type" => ?m.get_msg_type(),
                    "msg term" => m.term
                );
            }
            self.settle(Ghost(l_entry));
            return Ok(());
        }

        #[cfg(feature = "failpoints")]
        fail_point!("before_step");

        let ghost l_mid = self.log@@;
        let ghost s_mid = replay(self.log@@);
        match m.get_msg_type() {
            MessageType::MsgHup => self.hup(false),
            MessageType::MsgRequestVote | MessageType::MsgRequestPreVote => {
                // [port, T3] the arm as a function of its own (the rolling release's rlimit, 2026-09-25)
                self.handle_vote_request(m, Ghost(l_mid));
            }
            _ => match self.state {
                StateRole::PreCandidate | StateRole::Candidate => self.step_candidate(m, Ghost(l_entry))?,
                StateRole::Follower => self.step_follower(m)?,
                StateRole::Leader => self.step_leader(m, Ghost(l_entry))?,
            },
        }
        proof {
            assert(log_inv(l_entry, self.c@));
            if !wire { assert(fully_closed(l_mid)); }
        }
        self.settle(Ghost(l_entry));
        Ok(())
    }

    /// [A3] The `MsgRequestVote` / `MsgRequestPreVote` arm of `step`, after the
    /// term prelude, in a function of its own to keep `step` inside the
    /// resource limit (2026-09-25: the arm's share segments took it past the
    /// rolling release's). A grant is LGrantVote, a refusal LRejectVote; each
    /// answer carries this node's commit position as an LShareCommit recorded
    /// first (a pre-vote grant carries nothing, a pre-vote refusal is the share
    /// alone), and a refusal then learns the request's position
    /// (`maybe_commit_by_vote`).
    #[verifier::rlimit(120)]
    fn handle_vote_request(&mut self, m: Message, Ghost(l_mid): Ghost<Seq<GEntry>>)
        requires
            old(self).inv_mid(), old(self).step_pre(m), old(self).at_boundary(),
            m.msg_type == MessageType::MsgRequestVote || m.msg_type == MessageType::MsgRequestPreVote,
            l_mid == old(self).log@@,
            seg_trigger(old(self).log@@) == Some(GEntry::Recv(rank(old(self).universe(), m.from), msg_view(old(self).universe(), m))),
            // the prelude aligned a vote request's term with this node's; a pre-vote
            // request is at or above it (a lower one was refused in the prelude)
            m.msg_type == MessageType::MsgRequestVote ==> m.term == old(self).r.term,
            m.msg_type == MessageType::MsgRequestPreVote ==> m.term >= old(self).r.term,
        ensures
            log_grows(old(self).log@@, self.log@@), // [A19] the log only grows
            crate::ports::raftrs::surface::bindings::recvs_of(old(self).universe(), old(self).log@@, self.log@@, m), // [A19] IOMatch's receive half
            self.inv_mid(),
            fully_closed(self.log@@) || self.log@@ == old(self).log@@,
            (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        let ghost s_mid = replay(self.log@@);
        // We can vote if this is a repeat of a vote we've already cast...
        let can_vote = (self.vote == m.from) ||
            // ...we haven't voted and we don't think there's a leader yet in this term...
            (self.vote == INVALID_ID && self.leader_id == INVALID_ID) ||
            // ...or this is a PreVote for a future term...
            (m.get_msg_type() == MessageType::MsgRequestPreVote && m.term > self.term);
        // ...and we believe the candidate is up to date.
        if can_vote
            && self.raft_log.is_up_to_date(m.index, m.log_term)
            && (m.index > self.raft_log.last_index() || self.priority <= get_priority(&m))
        {
            // When responding to Msg{Pre,}Vote messages we include the term
            // from the message, not the local term. To see why consider the
            // case where a single node was previously partitioned away and
            // it's local term is now of date. If we include the local term
            // (recall that for pre-votes we don't update the local term), the
            // (pre-)campaigning node on the other end will proceed to ignore
            // the message (it ignores all out of date messages).
            // The term in the original message and current local term are the
            // same in the case of regular votes, but different for pre-votes.
            self.log_vote_approve(&m);
            let mut to_send =
                new_message(m.from, vote_resp_msg_type(m.get_msg_type()), None);
            to_send.reject = false;
            to_send.term = m.term;
            // the grant carries an empty commit position (raft-rs builds it from a
            // default message): the answer's second component, an LShareCommit of
            // 0/0 recorded first; a pre-vote grant has no component at all (B24)
            if m.get_msg_type() == MessageType::MsgRequestVote {
                self.share_commit_seg(Ghost(rank(self.universe(), m.from)), Ghost(false));
            }
            let ghost pre_send = *self;
            let ghost k_share = self.log@@.len() - 2;
            // [SR] The grant is certified before its reply is recorded, and the reply is recorded before it is handed
            // out. The vote is written after the hand-out, so the permission names the state the action ends in.
            let ghost sent = self.r.spec_sent(to_send);
            let ghost gperm = RPerm {
                label: ActionLabel::GrantVote {
                    candidate_term: m.term as int,
                    candidate_last_log_term: m.log_term as int,
                    candidate_last_log_index: m.index as int,
                    candidate_id: rank(self.universe(), m.from),
                },
                post: LState { has_voted: true, voted_for: rank(self.universe(), m.from), ..replay(self.log@@) },
                sends: seq![msg_view(self.universe(), sent)],
            };
            if m.get_msg_type() == MessageType::MsgRequestVote {
                proof {
                    assert(role_view(self.r.state) == LServerRole::Follower);
                    assert(self.state_view() == replay(self.log@@));
                    assert(gperm.sends =~= seq![LRaftMessage::VoteResponse {
                        term: m.term as int, granted: true, voter: self.c@.my_id,
                    }]);
                    assert(self.r.state != StateRole::Leader);
                    assert(s_mid.pending_reads == self.reads_view() && s_mid.served_ctxs == self.served_g());
                    assert(s_mid.pending_reads =~= Seq::<LReadReq>::empty());
                    self.lemma_grant_vote_at(s_mid, gperm.post, m, self.r.vote, gperm.sends);
                    assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
                    assert(gperm.sends.take(0) =~= seg_sends(self.log@@));
                    assert(certified(self.log@@, self.c@, gperm));
                    // [experiment] the permission is the handle's before anything is recorded: the reply, then the two writes of the vote
                    let hv = LogValue::VBool(true);
                    let vf = LogValue::VInt(rank(self.universe(), m.from));
                    let s_g = replay(self.log@@);
                    lemma_pre(gperm, app(s_g, true, LogField::HasVoted, hv), true, LogField::VotedFor, vf, no_sets());
                    lemma_pre(gperm, s_g, true, LogField::HasVoted, hv, wr(true, LogField::VotedFor, vf, no_sets()));
                    lemma_no_sets(gperm.post);
                    assert(app(app(s_g, true, LogField::HasVoted, hv), true, LogField::VotedFor, vf) == gperm.post);
                    self.log.borrow_mut().certify_with(gperm, wr(true, LogField::HasVoted, hv, wr(true, LogField::VotedFor, vf, no_sets())));
                    assert(next_send(self.log@@, gperm, msg_view(self.universe(), sent)));
                }
                self.ghost_send_perm(Ghost(rank(self.universe(), sent.to)), Ghost(msg_view(self.universe(), sent)), Ghost(gperm));
            }
            self.r.send(to_send, &mut self.msgs);
            proof { assert(self.msgs@.last() == sent); }
            if m.get_msg_type() == MessageType::MsgRequestVote {
                proof {
                    let x = self.msgs@.last();
                    assert(msg_view_at(self.universe(), x, 0) == msg_view(self.universe(), x));
                    assert(comp_recorded_in(self.log@@, self.universe(), x, 0));
                    let ci0 = LRaftMessage::CommitInfo { term: self.r.term as int, commit: 0int, commit_term: 0int };
                    assert(msg_view_at(self.universe(), x, 1) == ci0);
                    assert(pre_send.log@@[k_share] == GEntry::Send(rank(self.universe(), m.from), ci0));
                    assert(self.log@@[k_share] == GEntry::Send(rank(self.universe(), m.from), ci0));
                    assert(rank(self.universe(), m.from) == rank(self.universe(), x.to));
                    assert(comp_recorded_in(self.log@@, self.universe(), x, 1));
                    assert(pre_send.log@@.take(pre_send.log@@.len() as int) =~= pre_send.log@@);
                    assert(self.log@@.take(pre_send.log@@.len() as int) =~= pre_send.log@@);
                    self.lemma_wire_ok_send2(pre_send, x);
                }
            } else {
                proof {
                    let x = self.msgs@.last();
                    assert(msg_view_count(x) == 0);
                    assert(self.wire_recorded(x));
                    self.lemma_wire_ok_copy(pre_send, x);
                }
            }
            if m.get_msg_type() == MessageType::MsgRequestVote {
                // Only record real votes.
                self.r.election_elapsed = 0;
                self.r.vote = m.from;
                self.ghost_set(Ghost(LogField::HasVoted), Ghost(LogValue::VBool(true)));
                self.ghost_set(Ghost(LogField::VotedFor), Ghost(LogValue::VInt(rank(self.universe(), m.from))));
                proof {
                    // the grant: the vote was free (raft-rs is stricter than the
                    // spec here) and the candidate's log is up to date (α);
                    // [A7] a pre-candidate may grant too (it reads as a Follower)
                    assert(role_view(self.r.state) == LServerRole::Follower);
                    assert(self.state_view() == replay(self.log@@));
                    assert(seg_sends(self.log@@) =~= seq![LRaftMessage::VoteResponse {
                        term: m.term as int, granted: true, voter: self.c@.my_id,
                    }]);
                    // [A8] a non-leader's read state is empty (role_inv), and the
                    // grant's ghost sets do not touch it
                    assert(self.r.state != StateRole::Leader);
                    assert(s_mid.pending_reads == self.reads_view() && s_mid.served_ctxs == self.served_g());
                    assert(s_mid.pending_reads =~= Seq::<LReadReq>::empty());
                    self.lemma_grant_vote(s_mid, m, pre_send.r.vote, seg_sends(self.log@@));
                    self.lemma_seg_dsts_ok_to(rank(self.universe(), m.from), ActionLabel::GrantVote {
                        candidate_term: m.term as int,
                        candidate_last_log_term: m.log_term as int,
                        candidate_last_log_index: m.index as int,
                        candidate_id: rank(self.universe(), m.from),
                    });
                }
                self.close_seg_done(Ghost(gperm));   // [SR] the vote written and the reply recorded are the permission's
            }
            // [A7] a pre-vote grant changes nothing and records nothing: the
            // request's group is dropped by `settle` below
        } else {
            self.log_vote_reject(&m);
            // [fix F3] A node at term 0 has not joined a term: it has no term to refuse
            // with (term 0 marks a local message, and `send` aborts on it). Only a pre-vote
            // reaches here at term 0 (a vote request moves the term first), so the refusal
            // is not sent and the pre-candidate treats it as a lost reply. Such a node holds
            // no entry of a non-zero term, so it has no commit position to learn either.
            if self.term == 0 {
                return;
            }
            let mut to_send =
                new_message(m.from, vote_resp_msg_type(m.get_msg_type()), None);
            to_send.reject = true;
            to_send.term = self.term;
            let (commit, commit_term) = self.raft_log.commit_info();
            to_send.commit = commit;
            to_send.commit_term = commit_term;
            // the refusal carries this node's commit position: the answer's second
            // component, an LShareCommit recorded first; a pre-vote refusal is that
            // share alone
            if m.get_msg_type() == MessageType::MsgRequestVote {
                self.share_commit_seg(Ghost(rank(self.universe(), m.from)), Ghost(true));
            }
            let ghost pre_send = *self;
            let ghost k_share = self.log@@.len() - 2;
            // [SR] certified, then recorded, then handed out: a vote's refusal is LRejectVote, a pre-vote's refusal the
            // share of this node's commit position
            let ghost sent = self.r.spec_sent(to_send);
            let ghost is_rv = m.msg_type == MessageType::MsgRequestVote;
            let ghost rperm = RPerm {
                label: if is_rv {
                    ActionLabel::RejectVote {
                        candidate_term: m.term as int,
                        candidate_last_log_term: m.log_term as int,
                        candidate_last_log_index: m.index as int,
                        candidate_id: rank(self.universe(), m.from),
                    }
                } else {
                    ActionLabel::ShareCommit { commit: commit as int, commit_term: commit_term as int }
                },
                post: replay(self.log@@),
                sends: seq![msg_view(self.universe(), sent)],
            };
            proof {
                if is_rv {
                    assert(rperm.sends =~= seq![LRaftMessage::VoteResponse {
                        term: self.r.term as int, granted: false, voter: self.c@.my_id,
                    }]);
                    self.lemma_reject_vote(s_mid, m, rperm.sends);
                } else {
                    assert(rperm.sends =~= seq![LRaftMessage::CommitInfo {
                        term: self.r.term as int, commit: commit as int, commit_term: commit_term as int,
                    }]);
                    assert(replay(self.log@@) == s_mid);
                    self.lemma_share_commit(s_mid, commit as int, commit_term as int, rperm.sends);
                }
                assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
                assert(rperm.sends.take(0) =~= seg_sends(self.log@@));
                assert(certified(self.log@@, self.c@, rperm));
                // [experiment] the permission is the handle's before the reply is recorded; it lists no write
                lemma_no_sets(rperm.post);
                self.log.borrow_mut().certify_with(rperm, no_sets());
                assert(next_send(self.log@@, rperm, msg_view(self.universe(), sent)));
            }
            self.ghost_send_perm(Ghost(rank(self.universe(), sent.to)), Ghost(msg_view(self.universe(), sent)), Ghost(rperm));
            self.r.send(to_send, &mut self.msgs);
            proof { assert(self.msgs@.last() == sent); }
            if m.get_msg_type() == MessageType::MsgRequestVote {
                proof {
                    let x = self.msgs@.last();
                    assert(msg_view_at(self.universe(), x, 0) == msg_view(self.universe(), x));
                    assert(comp_recorded_in(self.log@@, self.universe(), x, 0));
                    let ci1 = pre_send.share_view();
                    assert(msg_view_at(self.universe(), x, 1) == ci1);
                    assert(pre_send.log@@[k_share] == GEntry::Send(rank(self.universe(), m.from), ci1));
                    assert(self.log@@[k_share] == GEntry::Send(rank(self.universe(), m.from), ci1));
                    assert(rank(self.universe(), m.from) == rank(self.universe(), x.to));
                    assert(comp_recorded_in(self.log@@, self.universe(), x, 1));
                    assert(self.log@@.take(pre_send.log@@.len() as int) =~= pre_send.log@@);
                    self.lemma_wire_ok_send2(pre_send, x);
                    assert(seg_sends(self.log@@) =~= seq![LRaftMessage::VoteResponse {
                        term: self.r.term as int, granted: false, voter: self.c@.my_id,
                    }]);
                    self.lemma_reject_vote(s_mid, m, seg_sends(self.log@@));
                    self.lemma_seg_dsts_ok_to(rank(self.universe(), m.from), ActionLabel::RejectVote {
                        candidate_term: m.term as int,
                        candidate_last_log_term: m.log_term as int,
                        candidate_last_log_index: m.index as int,
                        candidate_id: rank(self.universe(), m.from),
                    });
                }
                self.close_seg_done(Ghost(rperm));
            } else {
                // [A7] the pre-vote refusal is the share of this node's commit position
                proof {
                    self.lemma_wire_ok_send(pre_send, self.msgs@.last());
                    assert(seg_sends(self.log@@) =~= seq![LRaftMessage::CommitInfo {
                        term: self.r.term as int, commit: commit as int, commit_term: commit_term as int,
                    }]);
                    assert(replay(self.log@@) == s_mid);
                    self.lemma_share_commit(s_mid, commit as int, commit_term as int, seg_sends(self.log@@));
                    self.lemma_seg_dsts_ok_to(rank(self.universe(), m.from), ActionLabel::ShareCommit {
                        commit: commit as int, commit_term: commit_term as int,
                    });
                }
                self.close_seg_done(Ghost(rperm));
            }
            proof { self.lemma_closed_at_boundary(); }
            self.maybe_commit_by_vote(&m);
        }
    }

    fn hup(&mut self, transfer_leader: bool)
        requires   // [fix F8] no `snapshot_applied` (B39 deleted)
            old(self).inv(), old(self).headroom(),   // [fix F7] `promotable` is checked below, not required
            old(self).singleton_persisted(), // [0b-0 B23]
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        if self.state == StateRole::Leader {
            debug!(
                self.logger,
                "ignoring MsgHup because already leader";
            );
            return;
        }

        // [fix F7] a node that is not a voter of its configuration (e.g. one that applied its
        // own removal) does not campaign, as in etcd/raft; raft-rs checked this only in
        // `tick_election` and for `MsgTimeoutNow`, so a winner aborted in `become_leader`
        if !self.promotable {
            warn!(self.logger, "is unpromotable and can not campaign");
            return;
        }

        // Scan all unapplied committed entries to find a config change.
        // Paginate the scan, to avoid a potentially unlimited memory spike.
        //
        // If there is a pending snapshot, its index will be returned by
        // `maybe_first_index`. Note that snapshot updates configuration
        // already, so as long as pending entries don't contain conf change
        // it's safe to start campaign.
        //
        // [fix F8] Without a pending snapshot the scan starts at the applied cursor, but not
        // below the log's first index: a snapshot persisted and not yet applied has compacted
        // the entries in between, and its configuration is in effect already.
        let low = match self.raft_log.unstable.maybe_first_index() {
            Some(idx) => idx,
            None => cmp::max(self.raft_log.applied + 1, self.raft_log.first_index()), // [fix F8]
        };
        let high = self.raft_log.committed + 1;
        let ctx = GetEntriesContext(GetEntriesFor::TransferLeader);
        if self.has_unapplied_conf_changes(low, high, ctx) {
            warn!(
                self.logger,
                "cannot campaign at term {} since there are still pending configuration changes to apply", self.term
            );
            return;
        }
        proof {
            // [A9] the scan's negative answer at the spec's level: no committed
            // configuration entry waits to be applied (the election guard). [A10] The scan
            // starts at the applied cursor, or at a pending snapshot's end; below that the
            // gate says every configuration entry is applied (`conf_applied_floor`).
            let log = self.log_view();
            let a = self.r.raft_log.applied as int;
            let cmt = self.r.raft_log.committed as int;
            let fl = self.conf_applied_floor();
            let lo = low as int - 1;
            assert(lo <= fl);
            if a < cmt && lo < cmt {
                assert(high == cmt + 1);
                self.lemma_log_conf_free_of_types(lo, cmt);
                lemma_log_conf_free_sub(log, lo, cmt, fl, cmt);
            } else {
                assert(fl >= cmt);
                assert(log_conf_free(log, fl, cmt));
            }
            lemma_log_conf_free_join(log, self.conf_g(), fl, cmt);
        }

        info!(
            self.logger,
            "starting a new election";
            "term" => self.term,
        );
        if transfer_leader {
            self.campaign_kind(CampaignType::Transfer); // [port, T3] enum tag (see `CampaignType`)
        } else if self.pre_vote {
            self.campaign_kind(CampaignType::PreElection);
        } else {
            self.campaign_kind(CampaignType::Election);
        }
    }

    fn has_unapplied_conf_changes(&self, lo: u64, hi: u64, context: GetEntriesContext) -> (r: bool)
        requires self.wf(),
            // [0b-0] the scan's two `fatal!`s: a synchronous store answers every page of a
            // range inside its window with at least one entry ([A10] `lo` at or above the
            // window: raft-rs aborts on a scan into compacted positions; `hup` starts there since fix F8)
            self.r.raft_log.store.synchronous(),
            lo >= 1, lo >= self.r.raft_log.spec_first_index(), hi <= self.r.raft_log.spec_last_index() + 1,
        ensures
            // [A9] a negative answer: no configuration entry (by type) in [lo, hi)
            (!r && self.r.raft_log.applied < self.r.raft_log.committed) ==> self.r.raft_log.no_conf_typed_in(lo as int - 1, hi as int - 1),
    {
        if self.raft_log.applied >= self.raft_log.committed {
            // in fact applied == committed
            return false;
        }
        let mut found = false;
        // Reuse the max_committed_size_per_ready limit because it is used for
        // similar purposes (limiting the read of unapplied committed entries)
        // when raft sends entries via the Ready struct for application.
        // TODO(pavelkalinnikov): find a way to budget memory/bandwidth for this scan
        // outside the raft package.
        let page_size = self.max_committed_size_per_ready;
        // [port, T3] `raft_log.scan(lo, hi, page_size, context, |ents| ..)` with the
        // page loop spelled out (an `FnMut` callback is outside the subset); the
        // callback's `return false` (stop scanning) is the early `return found`,
        // and scan's two error exits are the two `fatal!`s.
        let ghost lo0 = lo;
        let mut lo = lo;
        while lo < hi
            invariant self.wf(), lo >= 1, hi <= self.r.raft_log.spec_last_index() + 1, lo0 <= lo,
                lo >= self.r.raft_log.spec_first_index(), self.r.raft_log.store.synchronous(),
                self.r.raft_log.no_conf_typed_in(lo0 as int - 1, lo as int - 1), // [A9] the pages scanned so far
            decreases hi - lo,
        {
            let ents = match self.raft_log.slice(lo, hi, page_size, context) {
                Ok(ents) => ents,
                Err(err) => fatal!(
                    self.logger,
                    "error scanning unapplied entries [{}, {}): {:?}",
                    lo,
                    hi,
                    err
                ),
            };
            if ents.is_empty() {
                fatal!(self.logger, "got 0 entries in [{}, {})", lo, hi);
            }
            let ghost lo_page = lo;
            lo += ents.len() as u64;
            for i in 0..ents.len()
                invariant
                    // [A9] the page's entries scanned so far are commands
                    forall|j: int| 0 <= j < ents@.len() ==> (#[trigger] ents@[j]).entry_type == self.r.raft_log.spec_type_at(lo_page + j),
                    forall|j: int| 0 <= j < i ==> !is_conf_type((#[trigger] ents@[j]).entry_type),
            {
                let e = &ents[i];
                if e.get_entry_type() == EntryType::EntryConfChange
                    || e.get_entry_type() == EntryType::EntryConfChangeV2
                {
                    found = true;
                    return found;
                }
            }
            proof {
                assert forall|k: int| lo0 as int - 1 < k <= lo as int - 1 && k <= self.r.raft_log.spec_last_index()
                    implies !is_conf_type(#[trigger] self.r.raft_log.spec_type_at(k)) by {
                    if k > lo_page as int - 1 { assert(ents@[k - lo_page].entry_type == self.r.raft_log.spec_type_at(k)); }
                }
            }
        }
        found
    }

    /// Records a share of this node's commit position as a segment of its
    /// own (LShareCommit): the CommitInfo a vote request or answer carries
    /// beside the vote, and all a pre-vote request carries. `full` selects
    /// `share_view` (a request, a refusal) over the empty 0/0 (a grant).
    fn share_commit_seg(&mut self, Ghost(dst): Ghost<int>, Ghost(full): Ghost<bool>)
        requires old(self).inv_mid(), old(self).at_boundary(), seg_trigger(old(self).log@@) is Some,
            old(self).no_read_answer_trigger(), // [A13] W2: ShareCommit is spontaneous
        ensures
            log_grows(old(self).log@@, self.log@@), // [A19] the log only grows
            crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), // [A19] IOMatch's receive half
self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */,             self.inv_mid(), self.at_boundary(), fully_closed(self.log@@),
            replay(self.log@@) == replay(old(self).log@@),
            seg_trigger(self.log@@) == seg_trigger(old(self).log@@),
            ghost_frame(old(self), self),
            self.log@@ == old(self).log@@
                .push(GEntry::Send(dst, if full { old(self).share_view() } else { LRaftMessage::CommitInfo { term: old(self).r.term as int, commit: 0int, commit_term: 0int } }))
                .push(GEntry::Close(if full { old(self).share_label() } else { ActionLabel::ShareCommit { commit: 0int, commit_term: 0int } })),
    {
        let ghost s0 = replay(self.log@@);
        let ghost committed = self.r.raft_log.committed as int;
        let ghost commit = if full { committed } else { 0int };
        let ghost commit_term = if full && committed > 0 { self.r.raft_log.spec_term_at(committed) } else { 0int };
        let ghost ci = LRaftMessage::CommitInfo { term: self.r.term as int, commit, commit_term };
        let ghost lbl = ActionLabel::ShareCommit { commit, commit_term };
        // [SR] the action is certified before its send is recorded
        let ghost perm = RPerm { label: lbl, post: replay(self.log@@), sends: seq![ci] };
        proof {
            assert(replay(self.log@@) == s0);
            self.lemma_share_commit(s0, commit, commit_term, perm.sends);
            assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
            assert(perm.sends.take(0) =~= seg_sends(self.log@@));
            assert(certified(self.log@@, self.c@, perm));
            // [experiment] the permission is the handle's before the send is recorded; it lists no write
            lemma_no_sets(perm.post);
            self.log.borrow_mut().certify_with(perm, no_sets());
            assert(next_send(self.log@@, perm, ci));
        }
        self.ghost_send_perm(Ghost(dst), Ghost(ci), Ghost(perm));
        proof {
            assert(seg_sends(self.log@@) =~= seq![ci]);
            assert(replay(self.log@@) == s0);
            self.lemma_seg_dsts_ok_to(dst, lbl);
        }
        self.close_seg_done(Ghost(perm));
    }

    fn log_vote_approve(&self, m: &Message) {
        info!(
            self.logger,
            "[logterm: {log_term}, index: {log_index}, vote: {vote}] cast vote for {from} [logterm: {msg_term}, index: {msg_index}] \
             at term {term}",
            log_term = self.raft_log.last_term(),
            log_index = self.raft_log.last_index(),
            vote = self.vote,
            from = m.from,
            msg_term = m.log_term,
            msg_index = m.index,
            term = self.term;
            "msg type" => ?m.get_msg_type(),
        );
    }

    fn log_vote_reject(&self, m: &Message) {
        info!(
            self.logger,
            "[logterm: {log_term}, index: {log_index}, vote: {vote}] rejected vote from {from} [logterm: {msg_term}, index: \
             {msg_index}] at term {term}",
            log_term = self.raft_log.last_term(),
            log_index = self.raft_log.last_index(),
            vote = self.vote,
            from = m.from,
            msg_term = m.log_term,
            msg_index = m.index,
            term = self.term;
            "msg type" => ?m.get_msg_type(),
        );
    }

    // [A3] The leader's bookkeeping on a response: a refusal that moves the
    // follower's next index is LHandleAppendReject (Set NextIndex, the V3
    // shadow); a fresh match is LHandleAppendResponse (Set MatchIndex /
    // NextIndex, the V2/V3 shadows); the pushes that follow are
    // LSendAppendEntries segments and the commit move LAdvanceCommitIndex.
    // [A10] The message enum gained a sequence payload (Snapshot); on the rolling release
    // this handler then sits on the default limit's cliff in the full-crate run only (it
    // verifies alone, and as its module, at the default; 2026-09-28).
    #[verifier::rlimit(20)]
    fn handle_append_response(&mut self, m: &Message)
        requires
            old(self).inv_mid(), old(self).at_boundary(),
            seg_trigger(old(self).log@@) == Some(GEntry::Recv(rank(old(self).universe(), m.from), msg_view(old(self).universe(), *m))),
            old(self).r.state == StateRole::Leader,
            m.msg_type == MessageType::MsgAppendResponse,
            m.term == old(self).r.term,
            old(self).prs.progress@.contains_key(m.from),
            m.from != old(self).r.id,
            m.index < u64::MAX, m.reject_hint < u64::MAX,
            !m.reject ==> m.index <= old(self).r.raft_log.spec_last_index(),
            m.request_snapshot == INVALID_INDEX,
        ensures
            log_grows(old(self).log@@, self.log@@), // [A19] the log only grows
            crate::ports::raftrs::surface::bindings::recvs_of(old(self).universe(), old(self).log@@, self.log@@, *m), // [A19] IOMatch's receive half
            self.inv_mid(),
            fully_closed(self.log@@) || self.log@@ == old(self).log@@,
            (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        let ghost pre = *self;
        let ghost s0 = replay(self.log@@);
        let mut next_probe_index: u64 = m.reject_hint;
        // pull out find_conflict_by_term for immutable borrow
        if m.reject && m.log_term > 0 {
            // If the follower has an uncommitted log tail, we would end up
            // probing one by one until we hit the common prefix.
            //
            // For example, if the leader has:
            //
            //   idx        1 2 3 4 5 6 7 8 9
            //              -----------------
            //   term (L)   1 3 3 3 5 5 5 5 5
            //   term (F)   1 1 1 1 2 2
            //
            // Then, after sending an append anchored at (idx=9,term=5) we
            // would receive a RejectHint of 6 and LogTerm of 2. Without the
            // code below, we would try an append at index 6, which would
            // fail again.
            //
            // However, looking only at what the leader knows about its own
            // log and the rejection hint, it is clear that a probe at index
            // 6, 5, 4, 3, and 2 must fail as well:
            //
            // For all of these indexes, the leader's log term is larger than
            // the rejection's log term. If a probe at one of these indexes
            // succeeded, its log term at that index would match the leader's,
            // i.e. 3 or 5 in this example. But the follower already told the
            // leader that it is still at term 2 at index 6, and since the
            // log term only ever goes up (within a log), this is a contradiction.
            //
            // At index 1, however, the leader can draw no such conclusion,
            // as its term 1 is not larger than the term 2 from the
            // follower's rejection. We thus probe at 1, which will succeed
            // in this example. In general, with this approach we probe at
            // most once per term found in the leader's log.
            //
            // There is a similar mechanism on the follower (implemented in
            // handleAppendEntries via a call to findConflictByTerm) that is
            // useful if the follower has a large divergent uncommitted log
            // tail[1], as in this example:
            //
            //   idx        1 2 3 4 5 6 7 8 9
            //              -----------------
            //   term (L)   1 3 3 3 3 3 3 3 7
            //   term (F)   1 3 3 4 4 5 5 5 6
            //
            // Naively, the leader would probe at idx=9, receive a rejection
            // revealing the log term of 6 at the follower. Since the leader's
            // term at the previous index is already smaller than 6, the leader-
            // side optimization discussed above is ineffective. The leader thus
            // probes at index 8 and, naively, receives a rejection for the same
            // index and log term 5. Again, the leader optimization does not improve
            // over linear probing as term 5 is above the leader's term 3 for that
            // and many preceding indexes; the leader would have to probe linearly
            // until it would finally hit index 3, where the probe would succeed.
            //
            // Instead, we apply a similar optimization on the follower. When the
            // follower receives the probe at index 8 (log term 3), it concludes
            // that all of the leader's log preceding that index has log terms of
            // 3 or below. The largest index in the follower's log with a log term
            // of 3 or below is index 3. The follower will thus return a rejection
            // for index=3, log term=3 instead. The leader's next probe will then
            // succeed at that index.
            //
            // [1]: more precisely, if the log terms in the large uncommitted
            // tail on the follower are larger than the leader's. At first,
            // it may seem unintuitive that a follower could even have such
            // a large tail, but it can happen:
            //
            // 1. Leader appends (but does not commit) entries 2 and 3, crashes.
            //   idx        1 2 3 4 5 6 7 8 9
            //              -----------------
            //   term (L)   1 2 2     [crashes]
            //   term (F)   1
            //   term (F)   1
            //
            // 2. a follower becomes leader and appends entries at term 3.
            //              -----------------
            //   term (x)   1 2 2     [down]
            //   term (F)   1 3 3 3 3
            //   term (F)   1
            //
            // 3. term 3 leader goes down, term 2 leader returns as term 4
            //    leader. It commits the log & entries at term 4.
            //
            //              -----------------
            //   term (L)   1 2 2 2
            //   term (x)   1 3 3 3 3 [down]
            //   term (F)   1
            //              -----------------
            //   term (L)   1 2 2 2 4 4 4
            //   term (F)   1 3 3 3 3 [gets probed]
            //   term (F)   1 2 2 2 4 4 4
            //
            // 4. the leader will now probe the returning follower at index
            //    7, the rejection points it at the end of the follower's log
            //    which is at a higher log term than the actually committed
            //    log.
            next_probe_index = self
                .raft_log
                .find_conflict_by_term(m.reject_hint, m.log_term)
                .0;
        }

        let pr = match self.prs.get_mut(m.from) {
            Some(pr) => pr,
            None => {
                debug!(
                    self.logger,
                    "no progress available for {}",
                    m.from;
                );
                return;
            }
        };
        pr.recent_active = true;

        // update followers committed index via append response
        pr.update_committed(m.commit);

        if m.reject {
            // RejectHint is the suggested next base entry for appending (i.e.
            // we try to append entry RejectHint+1 next), and LogTerm is the
            // term that the follower has at index RejectHint. Older versions
            // of this library did not populate LogTerm for rejections and it
            // is zero for followers with an empty log.
            //
            // Under normal circumstances, the leader's log is longer than the
            // follower's and the follower's log is a prefix of the leader's
            // (i.e. there is no divergent uncommitted suffix of the log on the
            // follower). In that case, the first probe reveals where the
            // follower's log ends (RejectHint=follower's last index) and the
            // subsequent probe succeeds.
            //
            // However, when networks are partitioned or systems overloaded,
            // large divergent log tails can occur. The naive attempt, probing
            // entry by entry in decreasing order, will be the product of the
            // length of the diverging tails and the network round-trip latency,
            // which can easily result in hours of time spent probing and can
            // even cause outright outages. The probes are thus optimized as
            // described below.
            debug!(
                self.r.logger,
                "received msgAppend rejection";
                "reject_hint_index" => m.reject_hint,
                "reject_hint_term" => m.log_term,
                "from" => m.from,
                "index" => m.index,
            );

            if pr.maybe_decr_to(m.index, next_probe_index, m.request_snapshot) {
                debug!(
                    self.r.logger,
                    "decreased progress of {}",
                    m.from;
                    "progress" => ?pr,
                );
                if pr.state == ProgressState::Replicate {
                    pr.become_probe();
                }
                let ghost nn = self.prs.progress@[m.from].next_idx;
                proof {
                    ProgressTracker::lemma_wf_insert(pre.prs, self.prs, m.from, self.prs.progress@[m.from]);
                    assert(pre.r.send_post(pre.prs.progress@[m.from], self.prs.progress@[m.from]));
                    Self::lemma_after_send(&pre, self, m.from);
                    assert(self.wire_ok());
                }
                let ghost fr = rank(self.universe(), m.from);
                proof { crate::ports::raftrs::coupling::lemma_rank_le_id(self.universe(), m.from); lemma_rank_bounds(self.universe(), m.from); }
                // [experiment] the permission before the write is recorded: HandleAppendReject, its one write, no message
                let ghost nv = LogValue::VU64Map(pre.next_g().insert(fr as u64, nn));
                let ghost jperm = RPerm { label: ActionLabel::HandleAppendReject {
                    resp_term: m.term as int, resp_success: false, resp_match_index: 0int,
                    resp_follower: fr, follower: fr as u64, new_next_index: nn,
                }, post: app(s0, true, LogField::NextIndex, nv), sends: Seq::<LRaftMessage>::empty() };
                proof {
                    lemma_rank_bounds(self.universe(), m.from);
                    crate::ports::raftrs::coupling::lemma_rank_le_id(self.universe(), m.from);
                    vstd::set_lib::lemma_int_range(0, self.voters().len() as int);
                    assert(LHandleAppendReject(s0, jperm.post, self.c@, m.term as int, false, 0int, fr,
                        fr as u64, nn, jperm.sends));
                    lemma_pre(jperm, s0, true, LogField::NextIndex, nv, no_sets());
                    lemma_no_sets(jperm.post);
                    assert(jperm.sends.take(0) =~= jperm.sends);
                    self.log.borrow_mut().certify_with(jperm, wr(true, LogField::NextIndex, nv, no_sets()));
                }
                self.ghost_set(Ghost(LogField::NextIndex), Ghost(nv));
                proof {
                    self.lemma_seg_dsts_ok_no_sends(ActionLabel::HandleAppendReject {
                        resp_term: m.term as int, resp_success: false, resp_match_index: 0int,
                        resp_follower: fr, follower: fr as u64, new_next_index: nn,
                    });
                }
                self.close_seg_done(Ghost(jperm));
                proof { assert(self.inv()); }
                self.send_append(m.from);
            } else {
                proof {
                    ProgressTracker::lemma_wf_insert(pre.prs, self.prs, m.from, self.prs.progress@[m.from]);
                    assert(pre.r.send_post(pre.prs.progress@[m.from], self.prs.progress@[m.from]));
                    Self::lemma_after_send(&pre, self, m.from);
                    assert(self.wire_ok());
                }
            }
            return;
        }

        let old_paused = pr.is_paused();
        if !pr.maybe_update(m.index) {
            proof {
                ProgressTracker::lemma_wf_insert(pre.prs, self.prs, m.from, self.prs.progress@[m.from]);
                assert(pre.r.send_post(pre.prs.progress@[m.from], self.prs.progress@[m.from]));
                Self::lemma_after_send(&pre, self, m.from);
                assert(self.wire_ok());
            }
            return;
        }

        match pr.state {
            ProgressState::Probe => pr.become_replicate(),
            ProgressState::Snapshot => {
                if pr.is_snapshot_caught_up() {
                    debug!(
                        self.r.logger,
                        "snapshot caught up, resumed sending replication messages to {from}",
                        from = m.from;
                        "progress" => ?pr,
                    );
                    pr.become_probe();
                }
            }
            ProgressState::Replicate => pr.ins.free_to(m.get_index()),
        }
        proof {
            ProgressTracker::lemma_wf_insert(pre.prs, self.prs, m.from, self.prs.progress@[m.from]);
            Self::lemma_match_view_update(&pre, self, m.from, m.index);
        }
        let ghost fr = rank(self.universe(), m.from);
        proof { crate::ports::raftrs::coupling::lemma_rank_le_id(self.universe(), m.from); lemma_rank_bounds(self.universe(), m.from); }
        // [experiment] the permission before the two writes are recorded: HandleAppendResponse, no message
        let ghost mv = LogValue::VU64Map(pre.match_g().insert(fr as u64, m.index));
        let ghost nv = LogValue::VU64Map(pre.next_g().insert(fr as u64, u64_inc(m.index)));
        let ghost aperm = RPerm { label: ActionLabel::HandleAppendResponse {
            resp_term: m.term as int, resp_success: true, resp_match_index: m.index as int,
            resp_follower: fr, follower: fr as u64, new_match_index: m.index,
        }, post: app(app(s0, true, LogField::MatchIndex, mv), true, LogField::NextIndex, nv), sends: Seq::<LRaftMessage>::empty() };
        proof {
            lemma_rank_bounds(self.universe(), m.from);
            crate::ports::raftrs::coupling::lemma_rank_le_id(self.universe(), m.from);
            vstd::set_lib::lemma_int_range(0, self.voters().len() as int);
            assert(LHandleAppendResponse(s0, aperm.post, self.c@, m.term as int, true, m.index as int,
                fr, fr as u64, m.index, aperm.sends));
            lemma_pre(aperm, app(s0, true, LogField::MatchIndex, mv), true, LogField::NextIndex, nv, no_sets());
            lemma_pre(aperm, s0, true, LogField::MatchIndex, mv, wr(true, LogField::NextIndex, nv, no_sets()));
            lemma_no_sets(aperm.post);
            assert(aperm.sends.take(0) =~= aperm.sends);
            self.log.borrow_mut().certify_with(aperm, wr(true, LogField::MatchIndex, mv, wr(true, LogField::NextIndex, nv, no_sets())));
        }
        self.ghost_set(Ghost(LogField::MatchIndex), Ghost(mv));
        self.ghost_set(Ghost(LogField::NextIndex), Ghost(nv));
        proof {
            self.lemma_seg_dsts_ok_no_sends(ActionLabel::HandleAppendResponse {
                resp_term: m.term as int, resp_success: true, resp_match_index: m.index as int,
                resp_follower: fr, follower: fr as u64, new_match_index: m.index,
            });
        }
        self.close_seg_done(Ghost(aperm));
        proof {
            assert forall|idx: u64| #[trigger] self.prs.progress@.contains_key(idx) implies
                self.prs.progress@[idx].matched <= self.r.raft_log.spec_last_index()
                && self.prs.progress@[idx].next_idx <= self.r.raft_log.spec_last_index() + 1
                && self.prs.progress@[idx].pending_request_snapshot == INVALID_INDEX
                && self.prs.progress@[idx].pending_snapshot <= self.r.raft_log.spec_last_index() by {
                if idx != m.from { assert(self.prs.progress@[idx] == pre.prs.progress@[idx]); }
            }
            assert(self.gate_role());
            assert(self.wire_ok());
            assert(self.inv());
        }

        if self.maybe_commit() {
            if self.should_bcast_commit() {
                self.bcast_append()
            }
        } else if old_paused {
            self.send_append(m.from);
        }

        // We've updated flow control information above, which may
        // allow us to send multiple (size-limited) in-flight messages
        // at once (such as when transitioning from probe to
        // replicate, or when freeTo() covers multiple messages). If
        // we have more entries to send, send as many messages as we
        // can (without sending empty messages for the commit index)
        self.send_append_aggressively(m.from);

        // Transfer leadership is in progress.
        if Some(m.from) == self.r.lead_transferee {
            let last_index = self.r.raft_log.last_index();
            // [port, T3] `get_mut(..).matched` read through the immutable getter (no write follows)
            let matched = self.prs().get(m.from).unwrap().matched;
            if matched == last_index {
                info!(
                    self.logger,
                    "sent MsgTimeoutNow to {from} after received MsgAppResp",
                    from = m.from;
                );
                self.send_timeout_now(m.from);
            }
        }
    }

    // [A3] Closable as is: the progress bookkeeping is unmarked, the append it
    // may trigger is an `LSendAppendEntries` segment (`ghost_emit`), and the
    // read-index tail is unreachable inside the gate (empty context).
    // [A8] A response carrying a read context is also an echo: received again in a
    // Recv group of its own, counted by LReadRecvAck, which answers the reads the
    // echo completes, or rolled back when the context is no longer pending.
    #[verifier::rlimit(20)] // [A9+] a pinned-release cliff when the gate lost its `skip_bcast_commit` clause
    fn handle_heartbeat_response(&mut self, m: &Message)
        requires
            old(self).inv(), old(self).r.state == StateRole::Leader,
            old(self).prs.progress@.contains_key(m.from), m.from != old(self).r.id,
            m.msg_type == MessageType::MsgHeartbeatResponse,
            m.term == old(self).r.term,
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::recvs_of(old(self).universe(), old(self).log@@, self.log@@, *m), self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */, self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r == (RaftCore { read_only: self.r.read_only, read_states: self.r.read_states, ..old(self).r }),
    {
        let ghost pre = *self;
        proof { self.lemma_closed_at_boundary(); }
        // Update the node. Drop the value explicitly since we'll check the qourum after.
        let pr = match self.prs.get_mut(m.from) {
            Some(pr) => pr,
            None => {
                debug!(
                    self.logger,
                    "no progress available for {}",
                    m.from;
                );
                return;
            }
        };
        // update followers committed index via heartbeat response
        pr.update_committed(m.commit);
        pr.recent_active = true;
        pr.resume();

        // free one slot for the full inflights window to allow progress.
        if pr.state == ProgressState::Replicate && pr.ins.full() {
            pr.ins.free_first_one();
        }
        // Does it request snapshot?
        if pr.matched < self.r.raft_log.last_index() || pr.pending_request_snapshot != INVALID_INDEX
        {
            let ghost base = replay(self.log@@).log; // (`self.base()`, spelled on the field: `pr` borrows `self.prs`)
            self.r.send_append(m.from, pr, &mut self.msgs, Ghost(base));
        }
        proof {
            ProgressTracker::lemma_wf_insert(old(self).prs, self.prs, m.from, self.prs.progress@[m.from]);
            Self::lemma_after_send(&pre, self, m.from);
            assert(self.inv_but_wire());
            assert(self.msgs@.take(pre.msgs@.len() as int) =~= pre.msgs@);
            assert forall|i: int| pre.msgs@.len() <= i < self.msgs@.len() implies self.leader_send_ok(#[trigger] self.msgs@[i]) by {
                assert(self.r.append_send_ok(self.msgs@[i], m.from) || self.r.snapshot_send_ok(self.msgs@[i], m.from, self.base()));
            }
        }
        self.ghost_emit(Ghost(pre));

        if self.read_only.option != ReadOnlyOption::Safe || m.context.is_empty() {
            return;
        }

        self.handle_read_ack(m);
    }

    /// [A8] The echo of a read probe (a heartbeat response carrying a context): the
    /// response received again, in a Recv group of its own, counted by LReadRecvAck. The context is acknowledged; when that
    /// completes a quorum the reads up to it are answered (one ReadIndexResp per
    /// forwarded read, in queue order) and retired; an echo of a context no longer
    /// pending is rolled back. A function of its own to keep the resource limit.
    #[verifier::rlimit(40)]
    fn handle_read_ack(&mut self, m: &Message)
        requires
            old(self).inv(), old(self).r.state == StateRole::Leader,
            old(self).prs.progress@.contains_key(m.from), m.from != old(self).r.id,
            m.msg_type == MessageType::MsgHeartbeatResponse,
            m.term == old(self).r.term,
            old(self).r.read_only.option == ReadOnlyOption::Safe,
            m.context@.len() > 0,
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::recvs_of(old(self).universe(), old(self).log@@, self.log@@, *m), self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */, self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r == (RaftCore { read_only: self.r.read_only, read_states: self.r.read_states, ..old(self).r }),
    {
        // [A8] the echo's own Recv group (the context makes it an echo: a non-zero read_ctx)
        let ghost voters = self.voters();
        let ghost u = self.universe();
        let ghost l_ack = self.log@@;
        let ghost ctx = m.context@;
        let ghost cv = ctx_view(ctx);
        let ghost voter = rank(u, m.from);
        let ghost term = self.r.term as int;
        let ghost label = ActionLabel::ReadRecvAck { ack_term: term, ctx: cv, voter };
        proof { crate::ports::raftrs::coupling::lemma_ctx_view_nonneg(ctx); }
        self.open_recv_if(Ghost(true), Ghost(voter), Ghost(msg_view(u, *m)));
        proof { reveal(crate::ports::raftrs::surface::bindings::recvs_of); assert(crate::ports::raftrs::surface::bindings::recvs_of(u, l_ack, self.log@@, *m)); } // [A19] the echo's receipt reads `m`
        let ghost s0 = replay(self.log@@);
        let ghost pre_ack = *self;
        // [port, T3] the guard's borrow bound to a local (the match-guard form loses `wf` in Verus)
        let acked = self.r.read_only.recv_ack(m.from, m.context.as_slice());
        if acked.is_none() {
            // not a pending context (an echo of a read answered already): nothing moves
            proof {
                assert(self.reads_view() =~= pre_ack.reads_view());
                assert(self.state_view() == pre_ack.state_view());
                assert(self.wf());
                self.lemma_reads_ok_same_queue(&pre_ack);
                assert(self.reads_ok());
                assert(self.gate_base());
                assert(self.gate());
                assert(self.coupled());
                assert(self.role_inv());
                assert(self.wire_ok());
                assert(self.inv_mid());
                assert(dangling_opener(self.log@@, l_ack));
            }
            self.settle(Ghost(l_ack));
            return;
        }
        let acks = acked.unwrap();
        let ghost k = pre_ack.r.read_only.pos_of(ctx);
        proof {
            pre_ack.lemma_reads_view_pos(ctx);
            self.lemma_reads_view_after_ack(&pre_ack, m.from, ctx);
        }
        // [experiment] the permission before the write is recorded: ReadRecvAck, its one write, no message
        let ghost reads_mid = self.reads_view();
        let ghost kperm = RPerm { label: label, post: app(s0, true, LogField::PendingReads, LogValue::VReads(reads_mid)), sends: Seq::<LRaftMessage>::empty() };
        proof {
            lemma_rank_bounds(u, m.from);
            assert(self.c@.servers.contains(voter));
            assert(s0.pending_reads == pre_ack.reads_view());
            assert(read_ctxs(s0.pending_reads).contains(cv));
            assert(reads_mid == read_acked(s0.pending_reads, cv, voter));
            assert(kperm.post == (LState { pending_reads: reads_mid, ..s0 }));
            assert(LReadRecvAck(s0, kperm.post, self.c@, term, cv, voter, kperm.sends));
            lemma_pre(kperm, s0, true, LogField::PendingReads, LogValue::VReads(reads_mid), no_sets());
            lemma_no_sets(kperm.post);
            assert(kperm.sends.take(0) =~= kperm.sends);
            self.log.borrow_mut().certify_with(kperm, wr(true, LogField::PendingReads, LogValue::VReads(reads_mid), no_sets()));
        }
        self.ghost_set(Ghost(LogField::PendingReads), Ghost(LogValue::VReads(self.reads_view())));
        proof {
            assert(replay(self.log@@) == (LState { pending_reads: reads_mid, ..s0 }));
            assert(seg_sends(self.log@@) == Seq::<LRaftMessage>::empty());
            self.lemma_seg_dsts_ok_no_sends(label);
        }
        self.close_seg_done(Ghost(kperm));
        // the echo may have completed a quorum: the answer is a segment of its own
        let quorum_acked = self.prs.has_quorum(&acks);
        proof {
            self.lemma_quorum_on_view(&pre_ack, acks@, ctx, quorum_acked);
            self.lemma_reads_view_pos(ctx);
        }
        if quorum_acked {
            self.answer_reads(m.context.as_slice());
        }
    }

    /// [port, T3] The answer of the reads up to `ctx` (raft-rs's `advance`
    /// loop, written once for the three places that run it: the echo that
    /// completes a quorum, the single server's immediate answer and the
    /// re-check after a configuration change). LReadAnswer in a Tick group of
    /// its own (a spontaneous action).
    #[verifier::rlimit(40)] // [A21] the log is read through its handle
    fn answer_reads(&mut self, ctx: &[u8])
        requires
            old(self).inv(), old(self).r.state == StateRole::Leader,
            old(self).r.read_only.option == ReadOnlyOption::Safe,
            old(self).r.read_only.has_ctx(ctx@),
            read_quorum_reached(old(self).reads_view(), ctx_view(ctx@), old(self).config_view(), old(self).outgoing_view()),
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */, self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r == (RaftCore { read_only: self.r.read_only, read_states: self.r.read_states, ..old(self).r }),
    {
        let ghost voters = self.voters();
        let ghost u = self.universe();
        let ghost cv = ctx_view(ctx@);
        let ghost term = self.r.term as int;
        let ghost label = ActionLabel::ReadAnswer { ctx: cv };
        // a spontaneous action: a Tick group of its own
        self.open_tick();
        let ghost s0 = replay(self.log@@);
        let ghost pre_adv = *self;
        let ghost k = pre_adv.r.read_only.pos_of(ctx@);
        let ghost reads0 = pre_adv.reads_view();
        proof { pre_adv.lemma_reads_view_pos(ctx@); }
        let mut rss = self.r.read_only.advance(ctx, &self.r.logger);
        let ghost popped = reads0.take(k + 1);
        proof {
            self.lemma_reads_view_after_advance(&pre_adv, ctx@);
        }
        let ghost served1 = self.served_g().union(read_ctxs(popped));
        // [experiment] the permission before anything is recorded: ReadAnswer, its two writes, then the answers
        let ghost prv = LogValue::VReads(self.reads_view());
        let ghost sdv = LogValue::VIntSet(served1);
        let ghost rperm = RPerm { label, post: app(app(s0, true, LogField::PendingReads, prv), true, LogField::ServedCtxs, sdv), sends: read_responses(term, popped) };
        proof {
            assert(pre_adv.state_view() == s0);
            assert(pre_adv.coupled());
            assert(pre_adv.served_g() == s0.served_ctxs);
            assert(s0.role is Leader);
            assert(term == s0.current_term);
            assert(s0.pending_reads == reads0);
            assert(read_ctxs(reads0).contains(cv));
            assert(read_quorum_reached(reads0, cv, s0.config, s0.outgoing));
            assert(read_pos(reads0, cv) == k);
            assert forall|x: int| 0 <= x <= k && (#[trigger] reads0[x]).has_origin implies self.c@.servers.contains(reads0[x].origin) by {
                assert(reads0[x] == pre_adv.read_req_view(x));
                let st = pre_adv.r.read_only.status_at(x);
                assert(st.req.from != INVALID_ID);
                assert(u.contains(st.req.from)); // a node of the universe (the gate)
                lemma_rank_bounds(u, st.req.from);
            }
            assert(self.reads_view() == reads0.skip(k + 1));
            assert(rperm.post == (LState {
                pending_reads: reads0.skip(k + 1),
                served_ctxs: s0.served_ctxs.union(read_ctxs(reads0.take(k + 1))),
                ..s0
            }));
            assert(rperm.sends == read_responses(s0.current_term, reads0.take(k + 1)));
            assert(read_answer_ok(s0, rperm.post, self.c@, cv, rperm.sends));
            assert(LReadAnswer(s0, rperm.post, self.c@, cv, rperm.sends));
            lemma_pre(rperm, app(s0, true, LogField::PendingReads, prv), true, LogField::ServedCtxs, sdv, no_sets());
            lemma_pre(rperm, s0, true, LogField::PendingReads, prv, wr(true, LogField::ServedCtxs, sdv, no_sets()));
            lemma_no_sets(rperm.post);
            assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
            assert(rperm.sends.take(0) =~= seg_sends(self.log@@));
            self.log.borrow_mut().certify_with(rperm, wr(true, LogField::PendingReads, prv, wr(true, LogField::ServedCtxs, sdv, no_sets())));
        }
        self.ghost_set(Ghost(LogField::PendingReads), Ghost(LogValue::VReads(self.reads_view())));
        self.ghost_set(Ghost(LogField::ServedCtxs), Ghost(LogValue::VIntSet(served1)));
        proof {
            // [fix F9] the contexts answered now name ids below the next one (the queue's)
            assert(self.r.read_only.next_id == pre_adv.r.read_only.next_id);
            assert forall|c: int| #[trigger] self.served_g().contains(c) implies
                exists|n: u64| #![trigger crate::ports::raftrs::read_only::id_bytes(n)] n < self.r.read_only.next_id && c == ctx_view(crate::ports::raftrs::read_only::id_bytes(n)) by {
                if pre_adv.served_g().contains(c) {
                    let n = choose|n: u64| #![trigger crate::ports::raftrs::read_only::id_bytes(n)] n < pre_adv.r.read_only.next_id && c == ctx_view(crate::ports::raftrs::read_only::id_bytes(n));
                } else {
                    assert(read_ctxs(popped).contains(c));
                    lemma_read_ctxs_contains(popped, c);
                    let x = choose|x: int| 0 <= x < popped.len() && (#[trigger] popped[x]).ctx == c;
                    assert(popped[x] == reads0[x]);
                    assert(reads0[x] == pre_adv.read_req_view(x));
                    assert(pre_adv.r.read_only.status_at(x).req.entries@.len() > 0);
                    let n = choose|n: u64| #![trigger crate::ports::raftrs::read_only::id_bytes(n)] n < pre_adv.r.read_only.next_id && pre_adv.r.read_only.ctx_at(x) == crate::ports::raftrs::read_only::id_bytes(n);
                    assert(c == ctx_view(crate::ports::raftrs::read_only::id_bytes(n)));
                }
            }
        }
        let ghost s_settled = replay(self.log@@);
        let ghost pre_loop = *self;
        let ghost n0 = pre_loop.r.read_states@.len();
        proof {
            assert(pre_loop.r.read_states@.take(n0 as int) =~= pre_loop.r.read_states@);
            crate::protocol::Raft::ghost_log::lemma_log_grows_refl(pre_loop.log@@);
            assert(pre_adv.wf());
            assert(pre_adv.gate_base());
            assert(pre_adv.reads_ok());
            assert(k < pre_adv.r.read_only.len());
            assert(pre_adv.state_view() == s0);
            assert(pre_adv.coupled());
            assert(pre_adv.served_g() == s0.served_ctxs);
        }
        // [SR] The read answer is certified before its first answer is recorded: the reads to answer are popped and
        // the state is written, so the action's end state and its answers, in order, are known here.
        proof {
            assert(rperm.post == replay(self.log@@));
            assert(s0.role is Leader);
            assert(term == s0.current_term);
            assert(s0.pending_reads == reads0);
            assert(read_ctxs(reads0).contains(cv));
            assert(read_quorum_reached(reads0, cv, s0.config, s0.outgoing));
            assert(read_pos(reads0, cv) == k);
            assert forall|x: int| 0 <= x <= k && (#[trigger] reads0[x]).has_origin implies self.c@.servers.contains(reads0[x].origin) by {
                assert(reads0[x] == pre_adv.read_req_view(x));
                let st = pre_adv.r.read_only.status_at(x);
                assert(st.req.from != INVALID_ID);
                assert(u.contains(st.req.from)); // a node of the universe (the gate)
                lemma_rank_bounds(u, st.req.from);
            }
            assert(replay(self.log@@).pending_reads == reads0.skip(k + 1));
            assert(replay(self.log@@).served_ctxs == s0.served_ctxs.union(read_ctxs(reads0.take(k + 1))));
            assert(replay(self.log@@) == (LState {
                pending_reads: reads0.skip(k + 1),
                served_ctxs: s0.served_ctxs.union(read_ctxs(reads0.take(k + 1))),
                ..s0
            }));
            assert(rperm.sends == read_responses(s0.current_term, reads0.take(k + 1)));
            assert(read_answer_ok(s0, replay(self.log@@), self.c@, cv, rperm.sends));
            assert(LReadAnswer(s0, replay(self.log@@), self.c@, cv, rperm.sends));
            assert(certified(self.log@@, self.c@, rperm));
        }
        // [port, T3] `for rs in <Vec>` as a loop that moves each status out in queue order
        let n = rss.len();
        let mut j: usize = 0;
        while j < n
            invariant
                certified(self.log@@, self.c@, rperm), rperm.sends == read_responses(term, popped), // [SR]
                self.log@.held() == Some((rperm, no_sets())), // [experiment] the permission stays the handle's; its writes are recorded
                // [A13 F2] the outputs pushed here are witnessed only once the segment closes
                self.inv_mid_no_outs(), self.r.state == StateRole::Leader,
                self.r.read_states@.len() >= n0, self.r.read_states@.take(n0 as int) == pre_loop.r.read_states@,
                forall|t: int| n0 <= t < self.r.read_states@.len() ==>
                    exists|j: int| 0 <= j < popped.len() && (#[trigger] popped[j]).tag == ctx_view((#[trigger] self.r.read_states@[t]).request_ctx@)
                        && popped[j].read_index == self.r.read_states@[t].index as int && !popped[j].has_origin,
                log_grows(pre_loop.log@@, self.log@@),
                crate::ports::raftrs::surface::bindings::no_recvs(pre_loop.log@@, self.log@@), // [A19]
                (self.c == pre_loop.c && self.universe == pre_loop.universe), self.voters() == voters, self.universe() == u, self.c@.my_id == rank(u, self.r.id),
                self.r == (RaftCore { read_states: self.r.read_states, ..pre_loop.r }),
                self.r.term as int == term,
                self.served_g() == pre_loop.served_g(), self.conf_g() == pre_loop.conf_g(), self.votes_g() == pre_loop.votes_g(), self.match_g() == pre_loop.match_g(), self.next_g() == pre_loop.next_g(),
                pre_adv.wf(), pre_adv.reads_ok(), k < pre_adv.r.read_only.len(), self.r.id == pre_adv.r.id, pre_adv.voters() == voters, pre_adv.universe() == self.universe(),
                n as int == k + 1, j <= n,
                rss@.len() == n - j,
                forall|t: int| 0 <= t < rss@.len() ==> #[trigger] rss@[t] == pre_adv.r.read_only.status_at(t + (j as int)),
                popped.len() == n,
                forall|t: int| 0 <= t < n ==> #[trigger] popped[t] == pre_adv.read_req_view(t),
                seg_state(self.log@@) == s0,
                seg_trigger(self.log@@) == seg_trigger(pre_adv.log@@),
                replay(self.log@@) == s_settled,
                // [A13 F2] what a local output's witness reads
                s0.pending_reads == reads0, popped == reads0.take(k + 1), reads0 == pre_adv.reads_view(), k + 1 <= reads0.len(),
                s_settled.served_ctxs == s0.served_ctxs.union(read_ctxs(popped)),
                seg_sends(self.log@@) == read_responses(term, popped.take(j as int)),
                self.hlog_inv(), log_wf(self.log@@), routed(self.log@@),
                forall|d: int| #[trigger] dst_ok(label, seg_trigger(self.log@@), d),
            decreases n - j,
        {
            let ghost rss_before = rss@;
            proof {
                assert(0 < rss@.len());
                assert(rss@[0] == pre_adv.r.read_only.status_at(0 + (j as int)));
                assert(rss_before[0] == pre_adv.r.read_only.status_at(j as int));
            }
            let rs = rss.remove(0);
            let ghost rv = popped[j as int];
            proof {
                assert(rs == rss_before[0]);
                assert(rs == pre_adv.r.read_only.status_at(j as int));
                assert(j < pre_adv.r.read_only.len());
                assert(rs.req.entries@.len() > 0);
                assert(rv == pre_adv.read_req_view(j as int));
                assert(rv.has_origin == (rs.req.from != INVALID_ID && rs.req.from != pre_adv.r.id));
                assert(popped.take(j as int + 1) =~= popped.take(j as int).push(rv));
                assert(popped.take(j as int + 1).drop_last() =~= popped.take(j as int));
            }
            let ghost pre_call = *self;
            let ghost req0 = rs.req;
            if let Some(msg) = self.handle_ready_read_index(rs.req, rs.index) {
                let ghost pre_send = *self;
                // [SR] recorded as the permission's next answer, then handed out
                let ghost sent = self.r.spec_sent(msg);
                proof {
                    assert(sent.msg_type == MessageType::MsgReadIndexResp);
                    assert(sent.term as int == term);
                    assert(sent.entries == rs.req.entries);
                    assert(sent.entries@.len() > 0);
                    assert(ctx_view(sent.entries@[0].data@) == rv.tag);   // [fix F9] the answer returns the tag
                    assert(sent.index as int == rv.read_index);
                    assert(sent.to == rs.req.from);
                    assert(pre_adv.voters() == voters && pre_adv.universe() == self.universe());
                    assert(rank(u, sent.to) == rv.origin);
                    assert(msg_view(u, sent) == (LRaftMessage::ReadIndexResp {
                        term: term, ctx: rv.tag, index: rv.read_index, origin: rv.origin }));
                    assert(rv.has_origin);
                    let pt = popped.take(j as int + 1);
                    assert(pt.len() == j + 1);
                    assert(pt.drop_last() == popped.take(j as int));
                    assert(pt.last() == rv);
                    assert(read_responses(term, pt) == read_responses(term, popped.take(j as int)).push(msg_view(u, sent)));
                    crate::ports::raftrs::coupling::lemma_read_responses_take(term, popped, j as int + 1);
                    let q = seg_sends(self.log@@);
                    assert(q == read_responses(term, popped.take(j as int)));
                    assert(rperm.sends.take(q.len() as int + 1) =~= q.push(msg_view(u, sent)));
                    assert(rperm.sends.take(q.len() as int) =~= q) by {
                        assert(rperm.sends.take(q.len() as int + 1).take(q.len() as int) =~= rperm.sends.take(q.len() as int));
                    }
                    assert(rperm.sends[q.len() as int] == rperm.sends.take(q.len() as int + 1)[q.len() as int]);
                    assert(next_send(self.log@@, rperm, msg_view(u, sent)));
                }
                self.ghost_send_perm(Ghost(rank(u, sent.to)), Ghost(msg_view(u, sent)), Ghost(rperm));
                self.r.send(msg, &mut self.msgs);
                proof {
                    assert(self.msgs@.last() == sent);
                    self.lemma_wire_ok_send(pre_send, self.msgs@.last());
                    // [A13 F2] the log grew by the send's record
                    lemma_log_grows_push(pre_send.log@@, self.log@@.last());
                    lemma_log_grows_trans(pre_loop.log@@, pre_send.log@@, self.log@@);
                    let sent = self.msgs@.last();
                    assert(sent == pre_send.r.spec_sent(msg));
                    assert(sent.msg_type == MessageType::MsgReadIndexResp);
                    assert(sent.term as int == term);
                    assert(sent.entries == rs.req.entries);
                    assert(sent.entries@.len() > 0);
                    assert(ctx_view(sent.entries@[0].data@) == rv.tag);   // [fix F9] the answer returns the tag
                    assert(sent.index as int == rv.read_index);
                    assert(sent.to == rs.req.from);
                    assert(pre_adv.voters() == voters && pre_adv.universe() == self.universe());
                    assert(rank(u, sent.to) == rv.origin);
                    assert(msg_view(u, self.msgs@.last()) == (LRaftMessage::ReadIndexResp {
                        term: term, ctx: rv.tag, index: rv.read_index, origin: rv.origin }));
                    assert(rv.has_origin);
                    let pt = popped.take(j as int + 1);
                    assert(pt.len() == j + 1);
                    assert(pt.drop_last() == popped.take(j as int));
                    assert(pt.last() == rv);
                    assert(read_responses(term, pt) == read_responses(term, popped.take(j as int)).push(LRaftMessage::ReadIndexResp {
                        term: term, ctx: rv.tag, index: rv.read_index, origin: rv.origin }));
                    assert(seg_sends(self.log@@) == seg_sends(pre_send.log@@).push(msg_view(u, self.msgs@.last())));
                    assert(seg_sends(self.log@@) =~= read_responses(term, popped.take(j as int + 1)));
                }
            } else {
                proof {
                    assert(rs.req.from == INVALID_ID || rs.req.from == pre_adv.r.id);
                    assert(!rv.has_origin);
                    // [A13 F2] the output is the local read `popped[j]` (witnessed at the close)
                    let out = self.r.read_states@.last();
                    assert(ctx_view(out.request_ctx@) == rv.tag);   // [fix F9]
                    assert(out.index as int == rv.read_index);
                    assert(self.r.read_states@ == pre_call.r.read_states@.push(out));
                    assert(self.r.read_states@.take(n0 as int) =~= pre_call.r.read_states@.take(n0 as int));
                    assert forall|t: int| n0 <= t < self.r.read_states@.len() implies
                        exists|j2: int| 0 <= j2 < popped.len() && (#[trigger] popped[j2]).tag == ctx_view((#[trigger] self.r.read_states@[t]).request_ctx@)
                            && popped[j2].read_index == self.r.read_states@[t].index as int && !popped[j2].has_origin by {
                        if t == self.r.read_states@.len() - 1 {
                            assert(popped[j as int] == rv);
                        } else {
                            assert(self.r.read_states@[t] == pre_call.r.read_states@[t]);
                        }
                    }
                    let pt = popped.take(j as int + 1);
                    assert(pt.len() == j + 1);
                    assert(pt.drop_last() == popped.take(j as int));
                    assert(pt.last() == rv);
                    assert(read_responses(term, pt) == read_responses(term, popped.take(j as int)));
                    assert(seg_sends(self.log@@) =~= read_responses(term, popped.take(j as int + 1)));
                }
            }
            j += 1;
        }
        proof {
            assert(popped.take(n as int) =~= popped);
            assert(seg_sends(self.log@@) == read_responses(term, popped));
            assert(s0.role is Leader);
            assert(term == s0.current_term);
            assert(s0.pending_reads == reads0);
            assert(read_ctxs(reads0).contains(cv));
            assert(read_quorum_reached(reads0, cv, s0.config, s0.outgoing));
            assert(read_pos(reads0, cv) == k);
            assert forall|x: int| 0 <= x <= k && (#[trigger] reads0[x]).has_origin implies self.c@.servers.contains(reads0[x].origin) by {
                assert(reads0[x] == pre_adv.read_req_view(x));
                let st = pre_adv.r.read_only.status_at(x);
                assert(st.req.from != INVALID_ID);
                assert(u.contains(st.req.from)); // a node of the universe (the gate)
                lemma_rank_bounds(u, st.req.from);
            }
            assert(replay(self.log@@).pending_reads == reads0.skip(k + 1));
            assert(replay(self.log@@).served_ctxs == s0.served_ctxs.union(read_ctxs(reads0.take(k + 1))));
            assert(replay(self.log@@) == (LState {
                pending_reads: reads0.skip(k + 1),
                served_ctxs: s0.served_ctxs.union(read_ctxs(reads0.take(k + 1))),
                ..s0
            }));
            assert(seg_sends(self.log@@) == read_responses(s0.current_term, reads0.take(k + 1)));
            assert(read_answer_ok(s0, replay(self.log@@), self.c@, cv, seg_sends(self.log@@)));
            assert(LReadAnswer(s0, replay(self.log@@), self.c@, cv, seg_sends(self.log@@)));
            self.lemma_seg_dsts_ok_free(label);
        }
        let ghost pre_close = *self;
        self.close_seg_done(Ghost(rperm));   // [SR] the state and the answers are the permission's
        // [A13 F2] the segment just closed witnesses every local read answered here; the
        // earlier outputs' witnesses survive the log's growth
        proof {
            let l = self.log@@;
            let rs = self.r.read_states@;
            assert(l.drop_last() =~= pre_close.log@@);
            assert(seg_state(pre_close.log@@) == s0);
            assert(s0.role is Leader);
            assert forall|t: int| n0 <= t < rs.len() implies crate::ports::raftrs::outputs::read_out_ok(l, #[trigger] rs[t]) by {
                let j = choose|j: int| 0 <= j < popped.len() && (#[trigger] popped[j]).tag == ctx_view(rs[t].request_ctx@)
                    && popped[j].read_index == rs[t].index as int && !popped[j].has_origin;
                assert(popped[j] == reads0[j]);
                assert(s0.pending_reads[j] == reads0[j]);
                lemma_read_ctxs_contains(popped, popped[j].ctx);
                assert(read_ctxs(popped).contains(popped[j].ctx));
                assert(replay(l).served_ctxs.contains(popped[j].ctx));
                crate::ports::raftrs::outputs::lemma_local_out_closed(l, rs[t], j);
            }
            assert(pre_loop.read_outs_ok());
            crate::protocol::Raft::ghost_log::lemma_log_grows_push(pre_close.log@@, l.last());
            crate::protocol::Raft::ghost_log::lemma_log_grows_trans(pre_loop.log@@, pre_close.log@@, l);
            crate::ports::raftrs::outputs::lemma_read_outs_grow(pre_loop.r.read_states@, pre_loop.log@@, l);
            crate::ports::raftrs::outputs::lemma_read_outs_extend(pre_loop.r.read_states@, rs, l);
            assert(self.read_outs_ok());
            self.lemma_inv_mid_split();
            assert(self.inv_mid());
        }
    }


    // [A7-4] verified: the transfer bookkeeping (`lead_transferee`, `election_elapsed`) is
    // outside every view; the sends are a MsgTimeoutNow (zero semantics, E1) or one
    // LSendAppendEntries through `send_append`
    fn handle_transfer_leader(&mut self, m: &Message)
        requires old(self).inv(), old(self).r.state == StateRole::Leader,
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::recvs_of(old(self).universe(), old(self).log@@, self.log@@, *m), self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        if self.prs().get(m.from).is_none() {
            debug!(
                self.logger,
                "no progress available for {}",
                m.from;
            );
            return;
        }

        let from = m.from;
        if self.prs.conf().learners.contains(&from) {
            debug!(
                self.logger,
                "ignored transferring leadership";
                "to" => from,
            );
            return;
        }
        let lead_transferee = from;
        if let Some(last_lead_transferee) = self.lead_transferee {
            if last_lead_transferee == lead_transferee {
                info!(
                    self.logger,
                    "[term {term}] transfer leadership to {lead_transferee} is in progress, ignores request \
                     to same node {lead_transferee}",
                    term = self.term,
                    lead_transferee = lead_transferee;
                );
                return;
            }
            self.abort_leader_transfer();
            info!(
                self.logger,
                "[term {term}] abort previous transferring leadership to {last_lead_transferee}",
                term = self.term,
                last_lead_transferee = last_lead_transferee;
            );
        }
        if lead_transferee == self.id {
            debug!(
                self.logger,
                "already leader; ignored transferring leadership to self";
            );
            return;
        }
        // Transfer leadership to third party.
        info!(
            self.logger,
            "[term {term}] starts to transfer leadership to {lead_transferee}",
            term = self.term,
            lead_transferee = lead_transferee;
        );
        // Transfer leadership should be finished in one electionTimeout
        // so reset r.electionElapsed.
        let ghost pre_t = *self;
        self.r.election_elapsed = 0;
        self.r.lead_transferee = Some(lead_transferee);
        proof { assert(self.state_view() == pre_t.state_view()); assert(self.inv()); }
        // [port, T3] `get_mut(from).matched` read through the immutable getter; the
        // append goes through `send_append(to)` (the same `RaftCore::send_append` on
        // the same progress)
        let matched = self.prs().get(from).unwrap().matched;
        if matched == self.raft_log.last_index() {
            self.send_timeout_now(lead_transferee);
            info!(
                self.logger,
                "sends MsgTimeoutNow to {lead_transferee} immediately as {lead_transferee} already has up-to-date log",
                lead_transferee = lead_transferee;
            );
        } else {
            // [port, T3] `RaftCore::send_append(to, pr, msgs)` through the `Raft` wrapper (same call, same progress)
            self.send_append(lead_transferee);
        }
    }

    // [A10] Verified: a progress-only update (the snapshot state, `pending_snapshot`,
    // the probe position); no view changes.
    fn handle_snapshot_status(&mut self, m: &Message)
        requires old(self).inv(), old(self).r.state == StateRole::Leader,
        ensures self.inv(), self.log@@ == old(self).log@@, (self.c == old(self).c && self.universe == old(self).universe),
            self.r == old(self).r, Self::same_ghost(old(self), self), self.prs.conf == old(self).prs.conf,
            self.prs.progress@.dom() == old(self).prs.progress@.dom(), self.msgs == old(self).msgs,
    {
        let ghost pre = *self;
        let pr = match self.prs.get_mut(m.from) {
            Some(pr) => pr,
            None => {
                debug!(
                    self.logger,
                    "no progress available for {}",
                    m.from;
                );
                return;
            }
        };
        if pr.state != ProgressState::Snapshot {
            // [A12] the progress is left as it was: the argument at the end, with nothing changed
            proof {
                assert(self.prs.progress@ =~= pre.prs.progress@);
                ProgressTracker::lemma_wf_insert(pre.prs, self.prs, m.from, self.prs.progress@[m.from]);
                Self::lemma_match_view_same(&pre, self);
                assert(self.state_view() == pre.state_view());
                assert(self.gate_base());
                assert(self.gate_role());
                assert(self.role_inv());
                assert(self.wf());
                assert(self.inv());
            }
            return;
        }
        if m.reject {
            pr.snapshot_failure();
            pr.become_probe();
            debug!(
                self.r.logger,
                "snapshot failed, resumed sending replication messages to {from}",
                from = m.from;
                "progress" => ?pr,
            );
        } else {
            pr.become_probe();
            debug!(
                self.r.logger,
                "snapshot succeeded, resumed sending replication messages to {from}",
                from = m.from;
                "progress" => ?pr,
            );
        }
        // If snapshot finish, wait for the msgAppResp from the remote node before sending
        // out the next msgAppend.
        // If snapshot failure, wait for a heartbeat interval before next try
        pr.pause();
        pr.pending_request_snapshot = INVALID_INDEX;
        // [A12] the proof after the last use of `pr` (Verus keeps the `&mut` borrow alive until it)
        proof {
            ProgressTracker::lemma_wf_insert(pre.prs, self.prs, m.from, self.prs.progress@[m.from]);
            Self::lemma_match_view_same(&pre, self);
            assert(self.state_view() == pre.state_view());
            assert forall|idx: u64| #[trigger] self.prs.progress@.contains_key(idx) implies
                self.prs.progress@[idx].matched <= self.r.raft_log.spec_last_index()
                && self.prs.progress@[idx].next_idx <= self.r.raft_log.spec_last_index() + 1
                && self.prs.progress@[idx].pending_request_snapshot == INVALID_INDEX
                && self.prs.progress@[idx].pending_snapshot <= self.r.raft_log.spec_last_index() by {
                if idx != m.from { assert(self.prs.progress@[idx] == pre.prs.progress@[idx]); }
            }
            assert(self.gate_base());
            assert(self.gate_role());
            assert(self.role_inv());
            assert(self.wf());
            assert(self.inv());
        }
    }

    // [A3] Unmarked bookkeeping (the probe reset stays inside the log bounds).
    fn handle_unreachable(&mut self, m: &Message)
        requires old(self).inv(), old(self).r.state == StateRole::Leader,
        ensures self.inv(), self.log@@ == old(self).log@@, (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        let ghost pre = *self;
        let pr = match self.prs.get_mut(m.from) {
            Some(pr) => pr,
            None => {
                debug!(
                    self.logger,
                    "no progress available for {}",
                    m.from;
                );
                return;
            }
        };
        // During optimistic replication, if the remote becomes unreachable,
        // there is huge probability that a MsgAppend is lost.
        if pr.state == ProgressState::Replicate {
            pr.become_probe();
        }
        debug!(
            self.r.logger,
            "failed to send message to {from} because it is unreachable",
            from = m.from;
            "progress" => ?pr,
        );
        proof {
            ProgressTracker::lemma_wf_insert(pre.prs, self.prs, m.from, self.prs.progress@[m.from]);
            assert(pre.r.send_post(pre.prs.progress@[m.from], self.prs.progress@[m.from]));
            Self::lemma_after_send(&pre, self, m.from);
            assert(self.wire_ok());
            assert(self.inv());
        }
    }

    /// [A8] The leader's read request (`step_leader`'s MsgReadIndex arm, in a
    /// function of its own to keep `step_leader` inside the resource limit).
    /// LReadRequest in a Tick group; the probes go out through `bcast_heartbeat_with_ctx`.
    fn step_leader_read_index(&mut self, m: Message)
        requires old(self).inv(), old(self).r.state == StateRole::Leader,
            m.msg_type == MessageType::MsgReadIndex, old(self).step_pre(m),
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::recvs_of(old(self).universe(), old(self).log@@, self.log@@, m), self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */, self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed,
    {
        // [fix F2] the context is the first entry: a request without entries is dropped
        if m.entries.len() == 0 {
            error!(
                self.logger,
                "invalid format of MsgReadIndex from {}",
                m.from;
                "entries count" => m.entries.len(),
            );
            return;
        }
        if !self.commit_to_current_term() {
            // Reject read only request when this leader has not committed any log entry
            // in its term.
            info!(
                self.logger,
                "leader has not yet committed in its term; dropping read index msg",
            );
            return;
        }

        // [A8] LReadRequest, in a Tick group (the request is a local or forwarded
        // message the model does not see): the read is queued with the leader's
        // own acknowledgement -- on a single-server cluster that is a quorum and
        // the read is answered at once
        let ghost voters = self.universe();
        let ghost cur_voters = self.prs.progress@.dom();   // [A9-2] a forwarder is a tracked node (a voter of either half, or a learner)
        // [fix F9] the read is named by the id the leader assigns (`cv`); the requester's
        // context is its tag (`tv`); a request whose context is pending is merged into
        // that read and records nothing (`dup`)
        let ghost tv = ctx_view(m.entries@[0].data@);
        let ghost mfrom = m.from;
        let ghost dup = self.r.read_only.has_tag(m.entries@[0].data@);
        let ghost idb = crate::ports::raftrs::read_only::id_bytes(self.r.read_only.next_id);
        let ghost cv = ctx_view(idb);
        let ghost has_origin = m.from != INVALID_ID && m.from != self.r.id;
        let ghost origin = rank(voters, m.from);
        let ghost label = ActionLabel::ReadRequest { ctx: cv, tag: tv, has_origin, origin };
        let ghost s0 = replay(self.log@@);
        let ghost req = LReadReq {
            ctx: cv, tag: tv, read_index: s0.commit_index, has_origin, origin,
            acks: Set::<int>::empty().insert(self.c@.my_id),
        };
        proof {
            assert(committed_at_current_term(s0));
            crate::ports::raftrs::coupling::lemma_ctx_view_nonneg(idb); // eight bytes: a non-zero context
            // [fix F9] the id is fresh: no pending read is filed under it (they are below
            // `next_id`) and no answered one was (`served_ids_ok`)
            assert(!self.r.read_only.has_ctx(idb)) by {
                if self.r.read_only.has_ctx(idb) {
                    let j = choose|j: int| 0 <= j < self.r.read_only.len() && #[trigger] self.r.read_only.ctx_at(j) == idb;
                    assert(self.r.read_only.status_at(j).req.entries@.len() > 0);
                    let n = choose|n: u64| #![trigger crate::ports::raftrs::read_only::id_bytes(n)]
                        n < self.r.read_only.next_id && self.r.read_only.ctx_at(j) == crate::ports::raftrs::read_only::id_bytes(n);
                    crate::ports::raftrs::read_only::lemma_id_bytes_injective(n, self.r.read_only.next_id);
                }
            }
            self.lemma_reads_view_absent(idb);
            assert(!self.served_g().contains(cv)) by {
                if self.served_g().contains(cv) {
                    let n = choose|n: u64| #![trigger crate::ports::raftrs::read_only::id_bytes(n)]
                        n < self.r.read_only.next_id && cv == ctx_view(crate::ports::raftrs::read_only::id_bytes(n));
                    crate::ports::raftrs::coupling::lemma_ctx_view_injective(crate::ports::raftrs::read_only::id_bytes(n), idb);
                    crate::ports::raftrs::read_only::lemma_id_bytes_injective(n, self.r.read_only.next_id);
                }
            }
        }
        self.open_tick_if(Ghost(!dup));

        // [port, T3] raft-rs answers a single server's read on the spot without
        // queueing it; here the read joins the queue first (LReadRequest) and the
        // single server's own acknowledgement, a quorum, answers it at once
        // (LReadAnswer): the same re-check as after a configuration change. The
        // observable effect is the same: the same answer, an empty queue after.
        // The heartbeats carry an id the leader assigns to the request, not
        // the user given context, which may repeat (see `add_request`).
        match self.read_only.option {
            ReadOnlyOption::Safe => {
                let ghost pre_q = *self;
                let ctx = self.r.read_only.add_request(self.r.raft_log.committed, m, self.r.id);
                proof {
                    if !dup {
                        self.lemma_reads_view_after_request(&pre_q, req, ctx@);
                        // the answered contexts stay below the (larger) next id
                        assert forall|c: int| #[trigger] self.served_g().contains(c) implies
                            exists|n: u64| #![trigger crate::ports::raftrs::read_only::id_bytes(n)]
                                n < self.r.read_only.next_id && c == ctx_view(crate::ports::raftrs::read_only::id_bytes(n)) by {
                            assert(pre_q.served_g().contains(c));
                            let n = choose|n: u64| #![trigger crate::ports::raftrs::read_only::id_bytes(n)]
                                n < pre_q.r.read_only.next_id && c == ctx_view(crate::ports::raftrs::read_only::id_bytes(n));
                        }
                    }
                }
                // [experiment] the permission before the write is recorded: ReadRequest, its one write, no message
                let ghost qv = LogValue::VReads(self.reads_view());
                let ghost qperm = RPerm { label: label, post: app(s0, true, LogField::PendingReads, qv), sends: Seq::<LRaftMessage>::empty() };
                proof {
                    if !dup {
                        assert(s0.pending_reads == pre_q.reads_view());
                        assert(!read_ctxs(s0.pending_reads).contains(cv));
                        assert(!s0.served_ctxs.contains(cv));
                        assert(self.reads_view() == s0.pending_reads.push(req));
                        assert(qperm.post == (LState { pending_reads: s0.pending_reads.push(req), ..s0 }));
                        if has_origin { assert(cur_voters.contains(mfrom)); assert(voters.contains(mfrom)); lemma_rank_bounds(voters, mfrom); assert(self.c@.servers.contains(origin)); }
                        assert(LReadRequest(s0, qperm.post, self.c@, cv, tv, has_origin, origin, qperm.sends));
                        lemma_pre(qperm, s0, !dup, LogField::PendingReads, qv, no_sets());
                        lemma_no_sets(qperm.post);
                        assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
                        assert(qperm.sends.take(0) =~= qperm.sends);
                        self.log.borrow_mut().certify_with(qperm, wr(!dup, LogField::PendingReads, qv, no_sets()));
                    }
                }
                self.ghost_set_if(Ghost(!dup), Ghost(LogField::PendingReads), Ghost(LogValue::VReads(self.reads_view())));
                proof {
                    if !dup {
                        assert(replay(self.log@@) == (LState { pending_reads: s0.pending_reads.push(req), ..s0 }));
                        assert(seg_sends(self.log@@) == Seq::<LRaftMessage>::empty());
                        self.lemma_seg_dsts_ok_no_sends(label);
                    }
                }
                self.close_seg_done_if(Ghost(!dup), Ghost(qperm));
                proof { self.lemma_reads_view_pos(ctx@); }
                if self.prs().is_singleton() {
                    // [port, T3] the single server's immediate answer (see above)
                    self.settle_reads(ctx);
                } else {
                    self.bcast_heartbeat_with_ctx(Some(ctx));
                }
            }
            ReadOnlyOption::LeaseBased => {
                // outside the gate (`reads_ok`: reads are answered by quorum)
                proof { assert(false); }
                let read_index = self.raft_log.committed;
                if let Some(m) = self.handle_ready_read_index(m, read_index) {
                    self.r.send(m, &mut self.msgs);
                }
            }
        }
        return;
    }

    // `l_entry` (ghost): the closed log before the message's group was
    // opened, for the handlers that close nothing under the message.
    fn step_leader(&mut self, mut m: Message, Ghost(l_entry): Ghost<Seq<GEntry>>) -> (r: Result<()>)
        requires
            old(self).inv_mid(), old(self).step_pre(m), old(self).propose_in_universe(m), old(self).r.state == StateRole::Leader,
            old(self).at_boundary(),
            recv_modeled(m) ==> seg_trigger(old(self).log@@) == Some(GEntry::Recv(rank(old(self).universe(), m.from), msg_view(old(self).universe(), m))),
            !recv_modeled(m) ==> fully_closed(old(self).log@@),
            term_prelude_msg(m) ==> m.term == old(self).r.term,
            log_inv(l_entry, old(self).c@), log_wf(l_entry), fully_closed(l_entry), routed(l_entry),
            dangling_opener(old(self).log@@, l_entry) || fully_closed(old(self).log@@),
        ensures
            // [A19] the log only grows: from before this message's group when it arrives open (`settle` may drop it)
            dangling_opener(old(self).log@@, l_entry) ==> log_grows(l_entry, self.log@@),
            !dangling_opener(old(self).log@@, l_entry) ==> log_grows(old(self).log@@, self.log@@),
            dangling_opener(old(self).log@@, l_entry) ==> crate::ports::raftrs::surface::bindings::recvs_of(old(self).universe(), l_entry, self.log@@, m), // [A19] IOMatch's receive half
            !dangling_opener(old(self).log@@, l_entry) ==> crate::ports::raftrs::surface::bindings::recvs_of(old(self).universe(), old(self).log@@, self.log@@, m),
            self.inv_mid(),
            fully_closed(self.log@@) || self.log@@ == old(self).log@@,
            r is Err ==> self.log@@ == old(self).log@@ && m.msg_type == MessageType::MsgPropose,
            (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        // [A19] an open carrying group is the receipt of `m` (a local message opens none): what the clause grows from
        proof {
            if dangling_opener(old(self).log@@, l_entry) {
                let op = old(self).log@@.last();
                assert(old(self).log@@ == l_entry.push(op));
                crate::protocol::Raft::ghost_log::lemma_last_boundary_push_non_close(l_entry, op);
                crate::protocol::Raft::ghost_log::lemma_seg_open(l_entry, op, old(self).c@);
                reveal(crate::ports::raftrs::surface::bindings::recvs_of);
                assert(crate::ports::raftrs::surface::bindings::recvs_of(old(self).universe(), l_entry, old(self).log@@, m));
            }
        }
        // These message types do not require any progress for m.From.
        match m.get_msg_type() {
            MessageType::MsgBeat => {
                self.bcast_heartbeat();
                return Ok(());
            }
            MessageType::MsgCheckQuorum => {
                // [A7-4] LStepAside: the leader steps down at its own term when fewer than a
                // quorum were active; a Tick group of its own (MsgCheckQuorum is local)
                if !self.check_quorum_active() {
                    warn!(
                        self.logger,
                        "stepped down to follower since quorum is not active";
                    );
                    let term = self.term;
                    self.open_tick();
                    let ghost s0 = replay(self.log@@);
                    // [experiment] the permission before `become_follower` records anything: StepAside, the writes it will record, no message
                    let ghost perm = RPerm { label: ActionLabel::StepAside, sends: Seq::<LRaftMessage>::empty(),
                        post: LState { role: LServerRole::Follower, votes_granted: Set::<int>::empty(), pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), ..s0 } };
                    proof {
                        let p0 = *self;
                        Self::lemma_bf_sets(&p0, term, perm, s0, no_sets());
                        lemma_no_sets(Self::bf_state(s0, &p0, term));
                        assert(Self::bf_state(s0, &p0, term) == perm.post);
                        assert(LStepAside(s0, perm.post, self.c@, perm.sends));
                        assert(perm.sends.take(0) =~= perm.sends);
                        self.log.borrow_mut().certify_with(perm, Self::bf_sets(&p0, term, no_sets()));
                        let p1 = *self;
                        assert(Self::bf_sets(&p1, term, no_sets()) == Self::bf_sets(&p0, term, no_sets()));
                        Self::lemma_bf_sets(&p1, term, perm, s0, no_sets());
                    }
                    self.become_follower(term, INVALID_ID);
                    proof {
                        self.lemma_seg_dsts_ok_no_sends(ActionLabel::StepAside);
                    }
                    self.close_seg_done(Ghost(perm));
                }
                return Ok(());
            }
            MessageType::MsgPropose => {
                if m.entries.is_empty() {
                    fatal!(self.logger, "stepped empty MsgProp");
                }
                if !self.prs.progress().contains_key(&self.id) {
                    // If we are not currently a member of the range (i.e. this node
                    // was removed from the configuration while serving as leader),
                    // drop any new proposals.
                    return Err(Error::ProposalDropped);
                }
                if self.lead_transferee.is_some() {
                    debug!(
                        self.logger,
                        "[term {term}] transfer leadership to {lead_transferee} is in progress; dropping \
                         proposal",
                        term = self.term,
                        lead_transferee = self.lead_transferee.unwrap();
                    );
                    return Err(Error::ProposalDropped);
                }

                // [A9] the conf-change inspection of the proposal (verified; the caller's
                // contract B34 unfolded here only)
                proof { reveal(crate::ports::raftrs::coupling::propose_in_universe_of); }
                self.check_conf_change_proposals(&mut m)?;
                if !self.append_entry(m.mut_entries()) {
                    // return ProposalDropped when uncommitted size limit is reached
                    debug!(
                        self.logger,
                        "entries are dropped due to overlimit of max uncommitted size, uncommitted_size: {}",
                        self.uncommitted_size()
                    );
                    return Err(Error::ProposalDropped);
                }
                self.bcast_append();
                return Ok(());
            }
            MessageType::MsgReadIndex => {
                self.step_leader_read_index(m);
                return Ok(());
            }
            _ => {}
        }

        match m.get_msg_type() {
            MessageType::MsgAppendResponse => {
                self.handle_append_response(&m);
            }
            MessageType::MsgHeartbeatResponse => {
                self.settle(Ghost(l_entry));
                self.handle_heartbeat_response(&m);
            }
            MessageType::MsgSnapStatus => {
                self.handle_snapshot_status(&m);
            }
            MessageType::MsgUnreachable => {
                self.handle_unreachable(&m);
            }
            MessageType::MsgTransferLeader => {
                self.handle_transfer_leader(&m);
            }
            _ => {
                if self.prs().get(m.from).is_none() {
                    debug!(
                        self.logger,
                        "no progress available for {}",
                        m.from;
                    );
                }
            }
        }

        Ok(())
    }

    /// [A9] The conf-change inspection of a proposal, from `step_leader`'s
    /// MsgPropose arm (verified; [port, T3] the loop over the proposal's
    /// entries is unrolled -- a proposal carries one entry (`step_pre`) -- and
    /// the log line's reason string is a flag). A configuration entry is
    /// admitted with `pending_conf_index` at the index it will get, or
    /// blanked to an empty command while a change is pending.
    fn check_conf_change_proposals(&mut self, m: &mut Message) -> (r: Result<()>)
        requires old(self).inv(), old(self).r.state == StateRole::Leader, old(self).index_headroom(),
            old(m).entries@.len() == 1,
            old(m).entries@[0].entry_type == EntryType::EntryNormal
                || gated_entry(old(self).universe(), old(m).entries@[0].entry_type, old(m).entries@[0].data@),
        ensures
self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */,             self.inv(), r is Ok,
            *self == (Raft { r: RaftCore { pending_conf_index: self.r.pending_conf_index, ..old(self).r }, ..*old(self) }),
            *m == (Message { entries: m.entries, ..*old(m) }),
            m.entries@.len() == 1,
            !is_conf_type(old(m).entries@[0].entry_type) ==>
                m.entries@ == old(m).entries@ && self.r.pending_conf_index == old(self).r.pending_conf_index,
            // [A9-2] a configuration entry is admitted when no change is pending and it is
            // legal against the applied configuration (a voter change or a joint entry in a
            // stable one, a leave in a joint one); otherwise it is blanked
            is_conf_type(old(m).entries@[0].entry_type) ==> ({
                let admitted = old(self).r.pending_conf_index <= old(self).r.raft_log.applied
                    && change_legal(old(self).config_view(), old(self).outgoing_view(),
                        change_view(old(self).universe(), old(m).entries@[0].entry_type, old(m).entries@[0].data@));
                &&& !admitted ==> m.entries@[0].entry_type == EntryType::EntryNormal && m.entries@[0].data@ == Seq::<u8>::empty()
                        && self.r.pending_conf_index == old(self).r.pending_conf_index
                &&& admitted ==> m.entries@ == old(m).entries@ && self.r.pending_conf_index == old(self).r.raft_log.spec_last_index() + 1
            }),
    {
        let i: usize = 0;
        let e_type = m.entries[i].get_entry_type();
        let cc: ConfChangeV2;
        if e_type == EntryType::EntryConfChange {
            match parse_conf_change_v1(m.entries[i].get_data()) {
                Some(cc_v1) => { cc = conf_change_into_v2(cc_v1); }
                None => {
                    error!(self.logger, "invalid confchange");
                    return Err(Error::ProposalDropped);
                }
            }
        } else if e_type == EntryType::EntryConfChangeV2 {
            match parse_conf_change_v2(m.entries[i].get_data()) {
                Some(cc_v2) => { cc = cc_v2; }
                None => {
                    error!(self.logger, "invalid confchangev2");
                    return Err(Error::ProposalDropped);
                }
            }
        } else {
            return Ok(());
        }

        let admit = if self.has_pending_conf() {
            false // "possible unapplied conf change"
        } else {
            let already_joint = joint_gated(self.prs.conf());
            let want_leave = cc.get_changes().len() == 0;
            if already_joint && !want_leave {
                false // "must transition out of joint config first"
            } else if !already_joint && want_leave {
                false // "not in joint state; refusing empty conf change"
            } else {
                true
            }
        };
        proof {
            // [A9-2] raft-rs's two checks are the spec's `change_legal`: a leave is legal exactly
            // in a joint configuration, any other gated change exactly in a stable one
            let u = self.universe();
            let ty = old(m).entries@[0].entry_type;
            let data = old(m).entries@[0].data@;
            let v = payload_cc(ty, data).unwrap();
            assert(cc_v2_view(cc) == v);
            lemma_gated_shapes_exclusive(v);
            self.lemma_stable_iff();
            let change = change_view(u, ty, data);
            assert(change == gated_cc_view(u, v));
            if leave_shape(v) {
                assert(change == LConfChange::LeaveJoint);
            } else if simple_shape(v) {
                assert(v.changes.len() == 1);
            } else {
                assert(v.changes.len() >= 1);
            }
            assert(admit == (old(self).r.pending_conf_index <= old(self).r.raft_log.applied
                && change_legal(self.config_view(), self.outgoing_view(), change)));
        }

        if admit {
            self.r.pending_conf_index = self.raft_log.last_index() + i as u64 + 1;
        } else {
            info!(
                self.logger,
                "ignoring conf change";
                "conf change" => ?cc,
                "config" => ?self.prs.conf(),
                "index" => self.pending_conf_index,
                "applied" => self.raft_log.applied,
            );
            let mut blank = Entry::default();
            blank.set_entry_type(EntryType::EntryNormal);
            m.entries.set(i, blank);
        }
        proof {
            assert(m.entries@.len() == 1);
            assert(self.gate_role()) by {
                // the leader's clause: (pending, last] stays conf-free (pending only grew: when
                // admitted it was at most `applied`, inside the log)
                assert(old(self).r.pending_conf_index <= self.r.pending_conf_index);
                lemma_log_conf_free_sub(self.log_view(), old(self).r.pending_conf_index as int, self.r.raft_log.spec_last_index(),
                    self.r.pending_conf_index as int, self.r.raft_log.spec_last_index());
            }
        }
        Ok(())
    }

    /// Commits the logs using commit info in vote message.
    // [A3] LLearnCommit (Set CommitIndex) when the message's commit position
    // checks out against the local log; a candidate that then finds an
    // unapplied configuration change abdicates (LStepAside). The position
    // is the message's CommitInfo component (`ci_view`), received here as a
    // group of its own: the vote's own group is done by now.
    #[verifier::spinoff_prover] // [fix F10] (B45) the Readies' term-and-vote clause of `inv` tipped it over its limit
    fn maybe_commit_by_vote(&mut self, m: &Message)
        requires
            old(self).inv_mid(),
            old(self).at_boundary(),
            // [A7] a message carrying no commit position returns at once (a granted pre-vote
            // answer, B24), and so does a leader; otherwise the log is closed and the
            // component is received here
            (m.commit == 0 || m.commit_term == 0) || old(self).r.state == StateRole::Leader || fully_closed(old(self).log@@),
            m.msg_type == MessageType::MsgRequestVote || m.msg_type == MessageType::MsgRequestVoteResponse
                || m.msg_type == MessageType::MsgRequestPreVote || m.msg_type == MessageType::MsgRequestPreVoteResponse,
            // the term prelude aligned the message's term with this node's (LLearnCommit's
            // bound); a pre-vote request has no prelude, and [A7 B26] bounds it instead
            term_prelude_msg(*m) ==> m.term <= old(self).r.term,
            (m.msg_type == MessageType::MsgRequestPreVote && m.term > old(self).r.term + 1) ==> !old(self).would_commit_by_vote(*m),
            // [A7 B24] a granted pre-vote answer carries no position
            (m.msg_type == MessageType::MsgRequestPreVoteResponse && !m.reject) ==> m.commit == 0 && m.commit_term == 0,
        ensures
            log_grows(old(self).log@@, self.log@@), // [A19] the log only grows
            crate::ports::raftrs::surface::bindings::recvs_of(old(self).universe(), old(self).log@@, self.log@@, *m), // [A19] IOMatch's receive half
            self.inv_mid(),
            self.at_boundary(),
            fully_closed(self.log@@) || self.log@@ == old(self).log@@,
            (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        if m.commit == 0 || m.commit_term == 0 {
            return;
        }
        let last_commit = self.raft_log.committed;
        if m.commit <= last_commit || self.state == StateRole::Leader {
            return;
        }
        // receive the message's commit position (its CommitInfo component)
        let ghost l0 = self.log@@;
        let ghost ci = ci_view(*m);
        let ghost info_term = ci->CommitInfo_term;
        self.reopen_recv_if(Ghost(true), Ghost(rank(self.universe(), m.from)), Ghost(ci));
        proof { reveal(crate::ports::raftrs::surface::bindings::recvs_of); assert(crate::ports::raftrs::surface::bindings::recvs_of(self.universe(), l0, self.log@@, *m)); } // [A19] the commit position's receipt reads `m`
        let ghost s0 = replay(self.log@@);
        proof {
            assert(self.coupled());
            assert(s0 == self.state_view());
            assert(s0.current_term == self.r.term as int);
        }
        if !self.r.raft_log.maybe_commit(m.commit, m.commit_term) {
            // nothing adopted: the receipt is rolled back
            self.settle(Ghost(l0));
            return;
        }
        proof {
            assert(self.log_view() =~= s0.log);
            // [A7 B26] the position was adopted, so a pre-vote request's asker is at most
            // at this node's term
            if m.msg_type == MessageType::MsgRequestPreVote && m.term > old(self).r.term + 1 {
                assert(old(self).would_commit_by_vote(*m));
                assert(false);
            }
            assert(s0.current_term == self.r.term as int);
            assert(self.r.term == old(self).r.term);
            if m.msg_type == MessageType::MsgRequestPreVote {
                assert(info_term == m.term - 1);
            } else {
                assert(term_prelude_msg(*m));
                assert(info_term == m.term as int);
            }
            assert(info_term <= s0.current_term);
        }
        // [experiment] the permission before the write is recorded: LearnCommit, its one write, no message
        let ghost lperm = RPerm { label: ActionLabel::LearnCommit { info_term, commit: m.commit as int, commit_term: m.commit_term as int },
            post: app(s0, true, LogField::CommitIndex, LogValue::VInt(m.commit as int)), sends: Seq::<LRaftMessage>::empty() };
        proof {
            assert(s0.log[m.commit - 1].term == m.commit_term as int);
            assert(LLearnCommit(s0, lperm.post, self.c@, info_term, m.commit as int, m.commit_term as int, lperm.sends));
            lemma_pre(lperm, s0, true, LogField::CommitIndex, LogValue::VInt(m.commit as int), no_sets());
            lemma_no_sets(lperm.post);
            assert(lperm.sends.take(0) =~= lperm.sends);
            self.log.borrow_mut().certify_with(lperm, wr(true, LogField::CommitIndex, LogValue::VInt(m.commit as int), no_sets()));
        }
        self.ghost_set(Ghost(LogField::CommitIndex), Ghost(LogValue::VInt(m.commit as int)));
        proof {
            self.lemma_seg_dsts_ok_no_sends(ActionLabel::LearnCommit { info_term, commit: m.commit as int, commit_term: m.commit_term as int });
        }
        self.close_seg_done(Ghost(lperm));

        let log = &self.r.raft_log; // [port, T3] `&mut` → `&`: the borrow only feeds the (no-op) log line
        info!(self.r.logger, "[commit: {}, lastindex: {}, lastterm: {}] fast-forwarded commit to vote request [index: {}, term: {}]",
                log.committed, log.last_index(), log.last_term(), m.commit, m.commit_term);

        if self.state != StateRole::Candidate && self.state != StateRole::PreCandidate {
            return;
        }

        // Scan all unapplied committed entries to find a config change.
        // Paginate the scan, to avoid a potentially unlimited memory spike.
        let low = last_commit + 1;
        let high = self.raft_log.committed + 1;
        let ctx = GetEntriesContext(GetEntriesFor::CommitByVote);
        if self.has_unapplied_conf_changes(low, high, ctx) {
            // The candidate doesn't have to step down in theory, here just for best
            // safety as we assume quorum won't change during election.
            let term = self.term;
            let ghost s_lose = replay(self.log@@);
            let ghost was_cand = self.r.state == StateRole::Candidate;
            // [experiment] a candidate's StepAside: the permission before `become_follower` records anything
            let ghost aperm = RPerm { label: ActionLabel::StepAside, sends: Seq::<LRaftMessage>::empty(),
                post: LState { role: LServerRole::Follower, votes_granted: Set::<int>::empty(), pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), ..s_lose } };
            proof { if was_cand {
                let p0 = *self;
                Self::lemma_bf_sets(&p0, term, aperm, s_lose, no_sets());
                lemma_no_sets(Self::bf_state(s_lose, &p0, term));
                assert(Self::bf_state(s_lose, &p0, term) == aperm.post);
                assert(LStepAside(s_lose, aperm.post, self.c@, aperm.sends));
                assert(aperm.sends.take(0) =~= aperm.sends);
                self.log.borrow_mut().certify_with(aperm, Self::bf_sets(&p0, term, no_sets()));
                let p1 = *self;
                assert(Self::bf_sets(&p1, term, no_sets()) == Self::bf_sets(&p0, term, no_sets()));
                Self::lemma_bf_sets(&p1, term, aperm, s_lose, no_sets());
            } else {
                // not a candidate: `become_follower` records nothing here, so it needs no permission
                let q = *self;
                assert(q.votes_g() == Set::<int>::empty());
                assert(q.reads_view() =~= Seq::<LReadReq>::empty());
                assert(q.served_g() == Set::<int>::empty());
                assert(role_view(q.r.state) == LServerRole::Follower);
                assert(Self::bf_can(&q, term));
            } }
            self.become_follower(term, INVALID_ID);
            self.close_seg_done_if(Ghost(was_cand), Ghost(aperm));
        } else {
            proof {
                // [A9] the candidate's guard survives the commit: nothing waited in
                // (applied, last_commit] (gate_role), nothing in (last_commit, committed] (the scan)
                let log = self.log_view();
                assert(log == old(self).log_view());
                if self.r.raft_log.applied < self.r.raft_log.committed {
                    self.lemma_log_conf_free_of_types(last_commit as int, self.r.raft_log.committed as int);
                    lemma_log_conf_free_join(log, self.conf_g(), last_commit as int, self.r.raft_log.committed as int);
                } else {
                    // [A10] nothing beyond the applied cursor is committed: the gate's floor covers it
                    lemma_log_conf_free_sub(log, self.conf_g(), self.conf_applied_floor(), self.conf_g(), self.r.raft_log.committed as int);
                }
                assert(self.gate_role());
            }
        }
    }

    // [A3] The vote tally. A newly recorded grant is Set VotesGranted (and the
    // V1 shadow); a campaign's self-vote closes LTimeout (with the RequestVote
    // as the segment's one semantic send), a peer's grant closes
    // LReceiveVoteGranted. Won closes LBecomeLeader (+ LClientRequest) in
    // `become_leader` and then broadcasts; Lost closes LStepAside.
    // `campaign` is a ghost parameter (erased): which of the two the caller is.
    #[verifier::exec_allows_no_decreases_clause] // see `campaign_kind`
    #[verifier::rlimit(120)] // [A7] the pre-candidate branches // [A13] W2's precondition handed to become_leader (from 60)
    fn poll(&mut self, from: u64, t: MessageType, vote: bool, Ghost(campaign): Ghost<bool>, Ghost(l0): Ghost<Seq<GEntry>>, Ghost(tp): Ghost<RPerm>) -> (res: VoteResult)
        requires
            old(self).inv_mid(),
            // [A13] W2: the tally of a candidate closes BecomeLeader / StepAside / ClientRequest in
            // its group (a pre-candidate's records nothing)
            old(self).r.state == StateRole::Candidate ==> old(self).no_read_answer_trigger(),
            old(self).index_headroom(),
            old(self).r.state == StateRole::Candidate || old(self).r.state == StateRole::PreCandidate,
            seg_sends(old(self).log@@) == Seq::<LRaftMessage>::empty(),
            // [A7] a pre-candidate's tally records no ghost state; a win drops the (empty)
            // group of the message or tick that carried it and runs the real election
            old(self).r.state == StateRole::PreCandidate ==> {
                &&& old(self).at_boundary()
                &&& log_inv(l0, old(self).c@) && log_wf(l0) && routed(l0) && fully_closed(l0)
                &&& dangling_opener(old(self).log@@, l0) || old(self).log@@ == l0
                &&& old(self).headroom() && old(self).r.promotable && old(self).singleton_persisted()
                &&& campaign ==> from == old(self).r.id && vote && old(self).prs.votes@ == Map::<u64, bool>::empty()
                    && old(self).log@@ == l0
            },
            (campaign && old(self).r.state == StateRole::Candidate) ==> {
                // [experiment] the campaign's Timeout permission is the handle's; it still lists the candidate's own vote
                &&& old(self).log@.held() == Some((tp, wr(true, LogField::VotesGranted,
                        LogValue::VIntSet(old(self).votes_g().insert(rank(old(self).universe(), from))), no_sets())))
                &&& tp.label == ActionLabel::Timeout && tp.sends == seq![old(self).rv_view()]
                &&& from == old(self).r.id && vote
                &&& seg_trigger(old(self).log@@) == Some(GEntry::Tick)
                &&& old(self).prs.votes@ == Map::<u64, bool>::empty()
                &&& (seg_state(old(self).log@@).role is Follower || seg_state(old(self).log@@).role is Candidate)
                &&& replay(old(self).log@@) == (LState {
                    current_term: seg_state(old(self).log@@).current_term + 1,
                    role: LServerRole::Candidate,
                    has_voted: true,
                    voted_for: rank(old(self).universe(), old(self).r.id),
                    votes_granted: Set::<int>::empty(),
                    pending_reads: Seq::<LReadReq>::empty(), // [A8]
                    served_ctxs: Set::<int>::empty(),
                    ..seg_state(old(self).log@@)
                })
            },
            !campaign ==> {
                &&& old(self).at_boundary()
                &&& old(self).r.state == StateRole::Candidate ==> vote_resp_trigger(old(self).log@@, old(self).r.term as int, vote, rank(old(self).universe(), from))
                &&& old(self).prs.progress@.contains_key(from)
                &&& from != old(self).r.id
            },
            // [0b-0 B23] `become_leader`'s persisted-log assumption, for the vote that can win:
            // a peer's response (sent after the host persisted the request's Ready), or this
            // node's own vote when it is the only voter
            (from != old(self).r.id && old(self).r.state == StateRole::Candidate) ==> old(self).log_persisted(),
            from == old(self).r.id ==> old(self).singleton_persisted(),
        ensures
            // [A19] the log only grows: from the entry for a candidate; for a pre-candidate from `l0`, the log before
            // the carrying group, which a win drops
            old(self).r.state == StateRole::Candidate ==> log_grows(old(self).log@@, self.log@@),
            old(self).r.state == StateRole::PreCandidate ==> log_grows(l0, self.log@@),
            old(self).r.state == StateRole::Candidate ==> crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), // [A19] IOMatch's receive half
            // (a pre-candidate adds no receipt to its entry log, or drops the carrying group and adds none to `l0`)
            old(self).r.state == StateRole::PreCandidate ==> ((log_grows(old(self).log@@, self.log@@) && crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@))
                || crate::ports::raftrs::surface::bindings::no_recvs(l0, self.log@@)),
            self.inv_mid(),
            self.at_boundary(),
            fully_closed(self.log@@) || self.log@@ == old(self).log@@,
            (old(self).r.state == StateRole::Candidate || res != VoteResult::Won) ==> self.r.term == old(self).r.term,
            self.r.id == old(self).r.id,
            res == VoteResult::Won ==> fully_closed(self.log@@)
                && (old(self).r.state == StateRole::Candidate ==> self.r.state == StateRole::Leader),
            self.r.state != StateRole::PreCandidate || (old(self).r.state == StateRole::PreCandidate && res != VoteResult::Won),
            self.r.term >= old(self).r.term,
            res != VoteResult::Won ==> self.rv_view() == old(self).rv_view() && self.r.state != StateRole::Leader
                && seg_trigger(self.log@@) == seg_trigger(old(self).log@@) && self.prs.conf == old(self).prs.conf,
            campaign ==> fully_closed(self.log@@),
            (campaign && res != VoteResult::Won && old(self).r.state == StateRole::Candidate) ==> exists|k: int| 0 <= k < self.log@@.len() && self.log@@[k] == GEntry::Send(0int, old(self).rv_view()),
            res != VoteResult::Won ==> self.share_view() == old(self).share_view(),
            // [A7] a pre-candidate's pending tally leaves everything as it was
            (old(self).r.state == StateRole::PreCandidate && res != VoteResult::Won) ==>
                self.log@@ == old(self).log@@ && self.r.state == (if res == VoteResult::Lost { StateRole::Follower } else { StateRole::PreCandidate }),
            (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        let ghost pre = *self;
        let ghost pre_cand = pre.r.state == StateRole::Candidate;
        let ghost camp_c = campaign && pre_cand;
        let ghost s_seg = seg_state(self.log@@);
        self.prs.record_vote(from, vote);
        // [A7] a pre-candidate's tally is unmarked (V1 freezes votes_granted outside Candidate)
        let ghost new_grant = pre_cand && vote && !pre.prs.votes@.contains_key(from);
        proof { Self::lemma_votes_view_record(&pre, self, from, vote); }
        // [experiment] a granted vote outside a campaign: the permission before the tally is recorded
        let ghost gv = LogValue::VIntSet(pre.votes_g().insert(rank(pre.universe(), from)));
        let ghost rvg = ActionLabel::ReceiveVoteGranted { vote_term: pre.r.term as int, vote_granted: vote, voter: rank(pre.universe(), from) };
        let ghost grant_close = !campaign && new_grant;
        let ghost gperm = RPerm { label: rvg, post: app(replay(pre.log@@), true, LogField::VotesGranted, gv), sends: Seq::<LRaftMessage>::empty() };
        proof {
            if grant_close {
                lemma_rank_bounds(self.universe(), from);
                assert(self.c@.servers.contains(rank(self.universe(), from)));
                assert(seg_state(self.log@@) == replay(self.log@@));
                assert(LReceiveVoteGranted(seg_state(self.log@@), gperm.post, self.c@, pre.r.term as int, vote, rank(self.universe(), from), gperm.sends));
                lemma_pre(gperm, replay(pre.log@@), true, LogField::VotesGranted, gv, no_sets());
                lemma_no_sets(gperm.post);
                assert(gperm.sends.take(0) =~= gperm.sends);
                self.log.borrow_mut().certify_with(gperm, wr(true, LogField::VotesGranted, gv, no_sets()));
            }
            if camp_c { lemma_pre(tp, replay(pre.log@@), true, LogField::VotesGranted, gv, no_sets()); }
        }
        self.ghost_set_if(Ghost(new_grant), Ghost(LogField::VotesGranted), Ghost(gv));
        proof {
            assert(self.state_view() == replay(self.log@@));
            assert(self.role_inv());
        }
        // LTimeout: the segment started before become_candidate; its one
        // semantic send is the RequestVote the caller then copies to every peer
        let ghost rv = pre.rv_view();
        proof {
            if campaign && pre_cand {
                assert(new_grant);
                assert(replay(self.log@@).votes_granted =~= Set::<int>::empty().insert(rank(pre.universe(), pre.r.id)));
            }
        }
        // (ghost) the campaign's RequestVote and the LTimeout close
        // [SR] the campaign is certified before its RequestVote is recorded (the caller copies it to the peers after)
        let ghost tperm = tp;
        proof {
            if campaign && pre_cand {
                assert(self.log@.held() == Some((tp, no_sets())));
                assert(s_seg.log.len() == pre.r.raft_log.spec_last_index());
                if s_seg.log.len() > 0 {
                    assert(s_seg.log[s_seg.log.len() - 1].term == pre.r.raft_log.spec_term_at(pre.r.raft_log.spec_last_index()));
                }
                if s_seg.commit_index > 0 {
                    assert(s_seg.log[s_seg.commit_index - 1].term == pre.r.raft_log.spec_term_at(pre.r.raft_log.committed as int));
                }
                assert(LTimeout(s_seg, replay(self.log@@), self.c@, tperm.sends));
                assert(s_seg.config == pre.config_view());
                assert(s_seg.outgoing == pre.outgoing_view());
                assert(s_seg.log == pre.log_view());
                assert(pre.all_voters().contains(pre.r.id));   // promotable (`hup`'s requires)
                pre.lemma_timeout_ok(s_seg);
                assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
                assert(tperm.sends.take(0) =~= seg_sends(self.log@@));
                assert(next_send(self.log@@, tperm, rv));
            }
        }
        self.ghost_send_perm_if(Ghost(camp_c), Ghost(0int), Ghost(rv), Ghost(tperm));
        proof {
            if campaign && pre_cand {
                assert(seg_sends(self.log@@) =~= seq![rv]);
                assert(s_seg.log.len() == pre.r.raft_log.spec_last_index());
                if s_seg.log.len() > 0 {
                    assert(s_seg.log[s_seg.log.len() - 1].term == pre.r.raft_log.spec_term_at(pre.r.raft_log.spec_last_index()));
                }
                if s_seg.commit_index > 0 {
                    assert(s_seg.log[s_seg.commit_index - 1].term == pre.r.raft_log.spec_term_at(pre.r.raft_log.committed as int));
                }
                assert(LTimeout(s_seg, replay(self.log@@), self.c@, seg_sends(self.log@@)));
                // [A9] the election guards (raft-rs `hup`): a voter of its
                // configuration with no committed configuration entry pending
                // (the segment's start state carries this node's configuration
                // and log: the campaign's writes touch neither)
                assert(s_seg.config == pre.config_view());
                assert(s_seg.outgoing == pre.outgoing_view());
                assert(s_seg.log == pre.log_view());
                assert(pre.all_voters().contains(pre.r.id));   // promotable (`hup`'s requires)
                pre.lemma_timeout_ok(s_seg);
            }
        }
        let ghost k_send = self.log@@.len() - 1;
        proof { if campaign && pre_cand { assert(self.log@@[k_send] == GEntry::Send(0int, rv)); } }
        self.close_seg_done_if(Ghost(camp_c), Ghost(tperm));
        proof { if campaign && pre_cand { assert(self.log@@[k_send] == GEntry::Send(0int, rv)); } }
        // (ghost) a peer's grant: LReceiveVoteGranted
        proof { if grant_close { self.lemma_seg_dsts_ok_no_sends(rvg); } }
        self.close_seg_done_if(Ghost(grant_close), Ghost(gperm));
        proof {
            if campaign && pre_cand { assert(self.log@@[k_send] == GEntry::Send(0int, rv)); }
            assert(self.at_boundary());
        }
        let ghost l_after = self.log@@;
        let (gr, rj, res) = self.prs.tally_votes();
        // Unlike etcd, we log when necessary.
        if from != self.id {
            info!(
                self.logger,
                "received votes response";
                "vote" => vote,
                "from" => from,
                "rejections" => rj,
                "approvals" => gr,
                "type" => ?t,
                "term" => self.term,
            );
        }

        match res {
            VoteResult::Won => {
                if self.state == StateRole::PreCandidate {
                    // [A7] the pre-vote round recorded nothing: drop its opener, run the election
                    self.settle(Ghost(l0));
                    self.campaign_kind(CampaignType::Election); // [port, T3] enum tag
                } else {
                    proof {
                        assert(self.all_voters().contains(self.r.id));
                        self.lemma_votes_view_quorum();
                        assert(replay(self.log@@).votes_granted == self.votes_view());
                        assert(replay(self.log@@).config == self.config_view());
                        assert(replay(self.log@@).outgoing == self.outgoing_view());
                        assert(election_quorum_ok(replay(self.log@@)));
                        // [0b-0 B23] this node's own vote wins only as the sole voter
                        if from == pre.r.id {
                            let voters = self.voters();
                            let u = self.universe();
                            let votes = self.prs.votes@;
                            let g = voters.filter(|x: u64| votes.contains_key(x) && votes[x]);
                            assert(g.subset_of(Set::<u64>::empty().insert(from)));
                            vstd::set_lib::lemma_len_subset(g, Set::<u64>::empty().insert(from));
                            assert(voters.len() > 0) by { if voters.len() == 0 { voters.lemma_len0_is_empty(); } }
                            assert(voters.len() == 1);
                        }
                        assert(self.log_persisted());
                    }
                    self.become_leader();
                    self.bcast_append();
                }
            }
            VoteResult::Lost => {
                // pb.MsgPreVoteResp contains future term of pre-candidate
                // m.term > self.term; reuse self.term
                let term = self.term;
                let ghost s_lose = replay(self.log@@);
                let ghost l_lose = self.log@@;
                // [experiment] a candidate's StepAside: the permission before `become_follower` records anything
                let ghost aperm = RPerm { label: ActionLabel::StepAside, sends: Seq::<LRaftMessage>::empty(),
                    post: LState { role: LServerRole::Follower, votes_granted: Set::<int>::empty(), pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), ..s_lose } };
                proof { if pre_cand {
                    let p0 = *self;
                    Self::lemma_bf_sets(&p0, term, aperm, s_lose, no_sets());
                    lemma_no_sets(Self::bf_state(s_lose, &p0, term));
                    assert(Self::bf_state(s_lose, &p0, term) == aperm.post);
                    assert(LStepAside(s_lose, aperm.post, self.c@, aperm.sends));
                    assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
                    assert(aperm.sends.take(0) =~= aperm.sends);
                    self.log.borrow_mut().certify_with(aperm, Self::bf_sets(&p0, term, no_sets()));
                    let p1 = *self;
                    assert(Self::bf_sets(&p1, term, no_sets()) == Self::bf_sets(&p0, term, no_sets()));
                    Self::lemma_bf_sets(&p1, term, aperm, s_lose, no_sets());
                } else {
                    // not a candidate: `become_follower` records nothing here, so it needs no permission
                    let q = *self;
                    assert(q.votes_g() == Set::<int>::empty());
                    assert(q.reads_view() =~= Seq::<LReadReq>::empty());
                    assert(q.served_g() == Set::<int>::empty());
                    assert(role_view(q.r.state) == LServerRole::Follower);
                    assert(Self::bf_can(&q, term));
                } }
                self.become_follower(term, INVALID_ID);
                proof {
                    if campaign && pre_cand {
                        lemma_log_grows_keeps(l_lose, self.log@@, k_send);
                    }
                }
                // [A7] a pre-candidate stepping aside changes no modeled state (no segment)
                self.close_seg_done_if(Ghost(pre_cand), Ghost(aperm));
                proof { if campaign && pre_cand { assert(self.log@@[k_send] == GEntry::Send(0int, rv)); } }
            }
            VoteResult::Pending => (),
        }
        proof {
            if res == VoteResult::Won { self.lemma_closed_at_boundary(); }
        }
        res
    }

    // step_candidate is shared by state Candidate and PreCandidate; the difference is
    // whether they respond to MsgRequestVote or MsgRequestPreVote.
    // [A3] A candidate that hears a leader at its term abdicates first
    // (LStepAside: raft-rs clears its tally) and then handles the append
    // or heartbeat as a follower; a vote response goes to `poll`.
    #[verifier::spinoff_prover] // [fix F10] (B45) the Readies' term-and-vote clause of `inv` tipped it over its limit
    fn step_candidate(&mut self, m: Message, Ghost(l0): Ghost<Seq<GEntry>>) -> (r: Result<()>)
        requires
            old(self).inv_mid(), old(self).step_pre(m),
            old(self).r.state == StateRole::Candidate || old(self).r.state == StateRole::PreCandidate,
            old(self).at_boundary(),
            // [A7] the log before this message's group (the rollback point of a pre-vote win)
            log_inv(l0, old(self).c@), log_wf(l0), routed(l0), fully_closed(l0),
            recv_modeled(m) ==> dangling_opener(old(self).log@@, l0),
            !recv_modeled(m) ==> old(self).log@@ == l0,
            recv_modeled(m) ==> seg_trigger(old(self).log@@) == Some(GEntry::Recv(rank(old(self).universe(), m.from), msg_view(old(self).universe(), m))),
            !recv_modeled(m) ==> fully_closed(old(self).log@@),
            term_prelude_msg(m) ==> m.term == old(self).r.term,
        ensures
            log_grows(l0, self.log@@), // [A19] the log only grows, from before this message's group (a pre-vote win drops it)
            crate::ports::raftrs::surface::bindings::recvs_of(old(self).universe(), l0, self.log@@, m), // [A19] IOMatch's receive half
            self.inv_mid(),
            fully_closed(self.log@@) || self.log@@ == old(self).log@@,
            r is Err ==> self.log@@ == old(self).log@@ && m.msg_type == MessageType::MsgPropose,
            (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        // [A19] the carrying group, if open, is the receipt of `m`: what the clause below grows from
        proof {
            if recv_modeled(m) {
                crate::protocol::Raft::ghost_log::lemma_seg_open(l0, old(self).log@@.last(), old(self).c@);
                assert(old(self).log@@ == l0.push(old(self).log@@.last()));
            }
            reveal(crate::ports::raftrs::surface::bindings::recvs_of);
            assert(crate::ports::raftrs::surface::bindings::recvs_of(old(self).universe(), l0, old(self).log@@, m));
        }
        match m.get_msg_type() {
            MessageType::MsgPropose => {
                info!(
                    self.logger,
                    "no leader at term {term}; dropping proposal",
                    term = self.term;
                );
                return Err(Error::ProposalDropped);
            }
            MessageType::MsgAppend => {
                debug_assert_eq!(self.term, m.term);
                let ghost s_lose = replay(self.log@@);
                let ghost was_cand = self.r.state == StateRole::Candidate;
                // [experiment] a candidate's StepAside: the permission before `become_follower` records anything
                let ghost aperm = RPerm { label: ActionLabel::StepAside, sends: Seq::<LRaftMessage>::empty(),
                    post: LState { role: LServerRole::Follower, votes_granted: Set::<int>::empty(), pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), ..s_lose } };
                proof { if was_cand {
                    let p0 = *self;
                    Self::lemma_bf_sets(&p0, m.term, aperm, s_lose, no_sets());
                    lemma_no_sets(Self::bf_state(s_lose, &p0, m.term));
                    assert(Self::bf_state(s_lose, &p0, m.term) == aperm.post);
                    assert(LStepAside(s_lose, aperm.post, self.c@, aperm.sends));
                    assert(aperm.sends.take(0) =~= aperm.sends);
                    self.log.borrow_mut().certify_with(aperm, Self::bf_sets(&p0, m.term, no_sets()));
                    let p1 = *self;
                    assert(Self::bf_sets(&p1, m.term, no_sets()) == Self::bf_sets(&p0, m.term, no_sets()));
                    Self::lemma_bf_sets(&p1, m.term, aperm, s_lose, no_sets());
                } else {
                    // not a candidate: `become_follower` records nothing here, so it needs no permission
                    let q = *self;
                    assert(q.votes_g() == Set::<int>::empty());
                    assert(q.reads_view() =~= Seq::<LReadReq>::empty());
                    assert(q.served_g() == Set::<int>::empty());
                    assert(role_view(q.r.state) == LServerRole::Follower);
                    assert(Self::bf_can(&q, m.term));
                } }
                self.become_follower(m.term, m.from);
                self.close_seg_done_if(Ghost(was_cand), Ghost(aperm));
                self.handle_append_entries(&m);
            }
            MessageType::MsgHeartbeat => {
                debug_assert_eq!(self.term, m.term);
                let ghost s_lose = replay(self.log@@);
                let ghost was_cand = self.r.state == StateRole::Candidate;
                // [experiment] a candidate's StepAside: the permission before `become_follower` records anything
                let ghost aperm = RPerm { label: ActionLabel::StepAside, sends: Seq::<LRaftMessage>::empty(),
                    post: LState { role: LServerRole::Follower, votes_granted: Set::<int>::empty(), pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), ..s_lose } };
                proof { if was_cand {
                    let p0 = *self;
                    Self::lemma_bf_sets(&p0, m.term, aperm, s_lose, no_sets());
                    lemma_no_sets(Self::bf_state(s_lose, &p0, m.term));
                    assert(Self::bf_state(s_lose, &p0, m.term) == aperm.post);
                    assert(LStepAside(s_lose, aperm.post, self.c@, aperm.sends));
                    assert(aperm.sends.take(0) =~= aperm.sends);
                    self.log.borrow_mut().certify_with(aperm, Self::bf_sets(&p0, m.term, no_sets()));
                    let p1 = *self;
                    assert(Self::bf_sets(&p1, m.term, no_sets()) == Self::bf_sets(&p0, m.term, no_sets()));
                    Self::lemma_bf_sets(&p1, m.term, aperm, s_lose, no_sets());
                } else {
                    // not a candidate: `become_follower` records nothing here, so it needs no permission
                    let q = *self;
                    assert(q.votes_g() == Set::<int>::empty());
                    assert(q.reads_view() =~= Seq::<LReadReq>::empty());
                    assert(q.served_g() == Set::<int>::empty());
                    assert(role_view(q.r.state) == LServerRole::Follower);
                    assert(Self::bf_can(&q, m.term));
                } }
                self.become_follower(m.term, m.from);
                self.close_seg_done_if(Ghost(was_cand), Ghost(aperm));
                self.handle_heartbeat(m);
            }
            MessageType::MsgSnapshot => {
                debug_assert_eq!(self.term, m.term);
                // [A10] as for an append: a candidate steps aside first
                let ghost s_lose = replay(self.log@@);
                let ghost was_cand = self.r.state == StateRole::Candidate;
                // [experiment] a candidate's StepAside: the permission before `become_follower` records anything
                let ghost aperm = RPerm { label: ActionLabel::StepAside, sends: Seq::<LRaftMessage>::empty(),
                    post: LState { role: LServerRole::Follower, votes_granted: Set::<int>::empty(), pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), ..s_lose } };
                proof { if was_cand {
                    let p0 = *self;
                    Self::lemma_bf_sets(&p0, m.term, aperm, s_lose, no_sets());
                    lemma_no_sets(Self::bf_state(s_lose, &p0, m.term));
                    assert(Self::bf_state(s_lose, &p0, m.term) == aperm.post);
                    assert(LStepAside(s_lose, aperm.post, self.c@, aperm.sends));
                    assert(aperm.sends.take(0) =~= aperm.sends);
                    self.log.borrow_mut().certify_with(aperm, Self::bf_sets(&p0, m.term, no_sets()));
                    let p1 = *self;
                    assert(Self::bf_sets(&p1, m.term, no_sets()) == Self::bf_sets(&p0, m.term, no_sets()));
                    Self::lemma_bf_sets(&p1, m.term, aperm, s_lose, no_sets());
                } else {
                    // not a candidate: `become_follower` records nothing here, so it needs no permission
                    let q = *self;
                    assert(q.votes_g() == Set::<int>::empty());
                    assert(q.reads_view() =~= Seq::<LReadReq>::empty());
                    assert(q.served_g() == Set::<int>::empty());
                    assert(role_view(q.r.state) == LServerRole::Follower);
                    assert(Self::bf_can(&q, m.term));
                } }
                self.become_follower(m.term, m.from);
                self.close_seg_done_if(Ghost(was_cand), Ghost(aperm));
                self.handle_snapshot(m);
            }
            MessageType::MsgRequestPreVoteResponse | MessageType::MsgRequestVoteResponse => {
                // Only handle vote responses corresponding to our candidacy (while in
                // state Candidate, we may get stale MsgPreVoteResp messages in this term from
                // our pre-candidate state).
                if (self.state == StateRole::PreCandidate
                    && m.get_msg_type() != MessageType::MsgRequestPreVoteResponse)
                    || (self.state == StateRole::Candidate
                        && m.get_msg_type() != MessageType::MsgRequestVoteResponse)
                {
                    return Ok(());
                }

                proof {
                    // [A13] W2: a candidate's tally closes in the vote response's group (a
                    // pre-candidate's records nothing; a pre-vote grant, which the model does
                    // not see, reaches the tally only as a pre-candidate)
                    if self.r.state == StateRole::Candidate {
                        assert(recv_modeled(m));
                        assert(self.log@@ == old(self).log@@ && self.universe() == old(self).universe());
                        let mv = msg_view(old(self).universe(), m);
                        assert(seg_trigger(self.log@@) == Some(GEntry::Recv(rank(old(self).universe(), m.from), mv)));
                        assert(!(mv is ReadIndexResp)) by { assert(m.msg_type != MessageType::MsgReadIndexResp); }
                        assert(self.no_read_answer_trigger());
                    }
                }
                let _ = self.poll(m.from, m.get_msg_type(), !m.reject, Ghost(false), Ghost(l0), Ghost(arbitrary()));
                // The tally may have recorded nothing (a refusal, a repeat) or run the
                // election (a pre-candidate's win): drop the answer's group if it is
                // still open. The commit position the answer carries (a refusal's; a
                // grant's is empty, B24) is then received on its own as the answer's
                // CommitInfo component (`maybe_commit_by_vote`).
                self.settle(Ghost(l0));
                proof { self.lemma_closed_at_boundary(); }
                self.maybe_commit_by_vote(&m);
            }
            MessageType::MsgTimeoutNow => debug!(
                self.logger,
                "{term} ignored MsgTimeoutNow from {from}",
                term = self.term,
                from = m.from;
                "state" => ?self.state,
            ),
            MessageType::MsgReadIndex => info!(
                self.logger,
                "no leader at term {term}; dropping read index msg",
                term = self.term;
            ),
            _ => {}
        }
        Ok(())
    }


    #[verifier::rlimit(20)] // [A13] W2's case split at the ReadIndexResp arm (default 10 exceeded)
    fn step_follower(&mut self, mut m: Message) -> (r: Result<()>)
        requires
            old(self).inv_mid(), old(self).step_pre(m), old(self).r.state == StateRole::Follower,
            old(self).at_boundary(),
            // [A7-4] past the prelude a transfer request is local or at this term (B28)
            m.msg_type == MessageType::MsgTransferLeader ==> m.term == 0 || m.term == old(self).r.term,
            recv_modeled(m) ==> seg_trigger(old(self).log@@) == Some(GEntry::Recv(rank(old(self).universe(), m.from), msg_view(old(self).universe(), m))),
            !recv_modeled(m) ==> fully_closed(old(self).log@@),
            term_prelude_msg(m) ==> m.term == old(self).r.term,
        ensures
            log_grows(old(self).log@@, self.log@@), // [A19] the log only grows
            crate::ports::raftrs::surface::bindings::recvs_of(old(self).universe(), old(self).log@@, self.log@@, m), // [A19] IOMatch's receive half
            self.inv_mid(),
            fully_closed(self.log@@) || self.log@@ == old(self).log@@,
            r is Err ==> self.log@@ == old(self).log@@ && m.msg_type == MessageType::MsgPropose,
            (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        let ghost pre = *self;
        match m.get_msg_type() {
            MessageType::MsgPropose => {
                if self.leader_id == INVALID_ID {
                    info!(
                        self.logger,
                        "no leader at term {term}; dropping proposal",
                        term = self.term;
                    );
                    return Err(Error::ProposalDropped);
                } else if self.disable_proposal_forwarding {
                    info!(
                        self.logger,
                        "{from} not forwarding to leader {to} at term {term}; dropping proposal",
                        from = self.id,
                        to = self.leader_id,
                        term = self.term;
                    );
                    return Err(Error::ProposalDropped);
                }
                m.to = self.leader_id;
                // [A7-4] the forwarded proposal is a zero-semantics wire message (E1)
                let ghost pre_fwd = *self;
                self.r.send(m, &mut self.msgs);
                proof { self.lemma_wire_ok_unmodeled(pre_fwd, self.msgs@.last()); }
            }
            MessageType::MsgAppend => {
                self.r.election_elapsed = 0;
                self.r.leader_id = m.from;
                proof { assert(self.state_view() == pre.state_view()); }
                self.handle_append_entries(&m);
            }
            MessageType::MsgHeartbeat => {
                self.r.election_elapsed = 0;
                self.r.leader_id = m.from;
                proof { assert(self.state_view() == pre.state_view()); }
                self.handle_heartbeat(m);
            }
            MessageType::MsgSnapshot => {
                self.r.election_elapsed = 0;
                self.r.leader_id = m.from;
                self.handle_snapshot(m);
            }
            MessageType::MsgTransferLeader => {
                if self.leader_id == INVALID_ID {
                    info!(
                        self.logger,
                        "no leader at term {term}; dropping leader transfer msg",
                        term = self.term;
                    );
                    return Ok(());
                }
                m.to = self.leader_id;
                // [A7-4] forwarded to the leader, term unset (B29): a zero-semantics wire message
                let ghost pre_fwd = *self;
                self.r.send(m, &mut self.msgs);
                proof { self.lemma_wire_ok_unmodeled(pre_fwd, self.msgs@.last()); }
            }
            MessageType::MsgTimeoutNow => {
                if self.promotable {
                    info!(
                        self.logger,
                        "[term {term}] received MsgTimeoutNow from {from} and starts an election to \
                         get leadership.",
                        term = self.term,
                        from = m.from;
                    );
                    // Leadership transfers never use pre-vote even if self.pre_vote is true; we
                    // know we are not recovering from a partition so there is no need for the
                    // extra round trip.
                    self.hup(true);
                } else {
                    info!(
                        self.logger,
                        "received MsgTimeoutNow from {} but is not promotable",
                        m.from;
                    );
                }
            }
            MessageType::MsgReadIndex => {
                if self.leader_id == INVALID_ID {
                    info!(
                        self.logger,
                        "no leader at term {term}; dropping read index msg",
                        term = self.term;
                    );
                    return Ok(());
                }
                m.to = self.leader_id;
                // [A8] the forwarded read is a zero-semantics wire message (E1)
                let ghost pre_fwd = *self;
                self.r.send(m, &mut self.msgs);
                proof { self.lemma_wire_ok_unmodeled(pre_fwd, self.msgs@.last()); }
            }
            MessageType::MsgReadIndexResp => {
                if m.entries.len() != 1 {
                    error!(
                        self.logger,
                        "invalid format of MsgReadIndexResp from {}",
                        m.from;
                        "entries count" => m.entries.len(),
                    );
                    return Ok(());
                }
                let ghost m0 = m;
                let ghost pre_out = *self;
                let mut ents = m.take_entries(); // [port, T3] the temporary is bound to a local (no `&mut` into an rvalue in Verus)
                let data = ents[0].take_data();
                let rs = ReadState {
                    index: m.index,
                    request_ctx: crate::ports::raftrs::shims::slice_to_vec(data.as_slice()), // [port, T3] `.to_vec()` (unspecified)
                };
                self.r.read_states.push(rs);
                // [A13 F2] the output is the answer this group received
                proof {
                    let out = self.r.read_states@.last();
                    assert(out.request_ctx@ == m0.entries@[0].data@);
                    assert(out.index == m0.index);
                    assert(recv_modeled(m0));
                    assert(msg_view(self.universe(), m0) == (LRaftMessage::ReadIndexResp {
                        term: m0.term as int, ctx: ctx_view(out.request_ctx@), index: out.index as int,
                        origin: rank(self.universe(), m0.to) }));
                    crate::ports::raftrs::outputs::lemma_taken_out(self.log@@, out, rank(self.universe(), m0.from),
                        m0.term as int, rank(self.universe(), m0.to));
                    assert(pre_out.read_outs_ok());
                    crate::ports::raftrs::outputs::lemma_read_outs_push_out(pre_out.r.read_states@, self.log@@, out);
                    assert(self.r.read_states@ == pre_out.r.read_states@.push(out));
                    assert(self.read_outs_ok());
                }
                // `index` and `term` in MsgReadIndexResp is the leader's commit index and its current term,
                // the log entry in the leader's commit index will always have the leader's current term,
                // because the leader only handle MsgReadIndex after it has committed log entry in its term.
                // [port, T3] `maybe_commit`'s answer guards the ghost record; [A8] LLearnCommit
                // from the answer's position (the Recv group is settled by `step` when the
                // position is not adopted)
                let ghost s0 = replay(self.log@@);
                if self.r.raft_log.maybe_commit(m.index, m.term) {
                    // [experiment] the permission before the write is recorded: LearnCommit, its one write, no message
                    let ghost lperm = RPerm { label: ActionLabel::LearnCommit { info_term: m.term as int, commit: m.index as int, commit_term: m.term as int },
                        post: app(s0, true, LogField::CommitIndex, LogValue::VInt(m.index as int)), sends: Seq::<LRaftMessage>::empty() };
                    proof {
                        assert(self.log_view() =~= s0.log);
                        assert(s0.log[m.index - 1].term == m.term as int);
                        assert(LLearnCommit(s0, lperm.post, self.c@, m.term as int, m.index as int, m.term as int, lperm.sends));
                        lemma_pre(lperm, s0, true, LogField::CommitIndex, LogValue::VInt(m.index as int), no_sets());
                        lemma_no_sets(lperm.post);
                        assert(lperm.sends.take(0) =~= lperm.sends);
                        self.log.borrow_mut().certify_with(lperm, wr(true, LogField::CommitIndex, LogValue::VInt(m.index as int), no_sets()));
                    }
                    self.ghost_set(Ghost(LogField::CommitIndex), Ghost(LogValue::VInt(m.index as int)));
                    proof {
                        self.lemma_seg_dsts_ok_no_sends(ActionLabel::LearnCommit { info_term: m.term as int, commit: m.index as int, commit_term: m.term as int });
                    }
                    self.close_seg_done(Ghost(lperm));
                }
                // [A13 F2] not adopted, the group stays open: `step`'s `settle` closes it
                // as LTakeReadAnswer (a read answer's receipt is never rolled back)
            }
            _ => {}
        }
        Ok(())
    }

    /// Request a snapshot from a leader.
    #[verifier::external_body] // [A2 R1] body not yet verified
    pub fn request_snapshot(&mut self) -> Result<()>
        requires old(self).wf(),
        ensures self.wf(),
    {
        if self.state == StateRole::Leader {
            info!(
                self.logger,
                "can not request snapshot on leader; dropping request snapshot";
            );
        } else if self.leader_id == INVALID_ID {
            info!(
                self.logger,
                "no leader; dropping request snapshot";
                "term" => self.term,
            );
        } else if self.snap().is_some() {
            info!(
                self.logger,
                "there is a pending snapshot; dropping request snapshot";
            );
        } else if self.pending_request_snapshot != INVALID_INDEX {
            info!(
                self.logger,
                "there is a pending snapshot; dropping request snapshot";
            );
        } else {
            let request_index = self.raft_log.last_index();
            let request_index_term = self.raft_log.term(request_index).unwrap();
            if self.term == request_index_term {
                self.r.pending_request_snapshot = request_index;
                self.send_request_snapshot();
                return Ok(());
            }
            info! {
                self.logger,
                "mismatched term; dropping request snapshot";
                "term" => self.term,
                "last_term" => request_index_term,
            };
        }
        Err(Error::RequestSnapshotDropped)
    }

    // TODO: revoke pub when there is a better way to test.
    /// For a given message, append the entries to the log.
    // [A3] The follower's three answers to an append at its term: below the
    // commit index (LFollowerStaleAppend), accepted (LFollowerAppendEntries:
    // Set RaftLog / CommitIndex), refused (LRejectAppendEntries). Each sends
    // its AppendResponse and closes under the message's Recv group.
    // [A7] the no-claim answer (accept at last-new 0); raised again for LStepAside's branch (A7-4, like `step`);
    // [A11] and once more for the persistence chain clause of `inv` (opaque, one broadcast trigger);
    // [A11-2] 300: at 200 it sat on the cliff (passing in one run, failing in the next)
    // [A19] 500: the growth and receive clauses of the step template (fails at 300, passes at 400, 2026-11-05)
    #[verifier::rlimit(500)]
    #[verifier::spinoff_prover] // [fix F10] (B45) the Readies' term-and-vote clause of `inv` tipped it over its limit
    pub fn handle_append_entries(&mut self, m: &Message)
        requires
            old(self).inv_mid(), old(self).at_boundary(),
            seg_trigger(old(self).log@@) == Some(GEntry::Recv(rank(old(self).universe(), m.from), msg_view(old(self).universe(), *m))),
            old(self).r.state == StateRole::Follower,
            m.msg_type == MessageType::MsgAppend,
            append_msg_wf(*m),
            m.index > 0 ==> m.log_term > 0,
            m.index == 0 ==> m.log_term == 0,
            m.term == old(self).r.term,
            m.from != old(self).r.id,
            // [A10 B38] the reject scan stops at the commit index at the latest
            (m.index >= old(self).r.raft_log.committed && old(self).r.raft_log.committed >= old(self).r.raft_log.spec_first_index()
                ==> old(self).r.raft_log.spec_term_at(old(self).r.raft_log.committed as int) <= m.log_term),
            // [fix F1 B50] the append overwrites nothing at or below the applied index
            m.index >= old(self).r.raft_log.committed ==>
                forall|i: int| 0 <= i < m.entries@.len() && m.entries@[i].index <= old(self).r.raft_log.applied
                    ==> #[trigger] m.entries@[i].index <= old(self).r.raft_log.spec_last_index()
                        && old(self).r.raft_log.spec_match_term(m.entries@[i].index as int, m.entries@[i].term as int),
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::recvs_of(old(self).universe(), old(self).log@@, self.log@@, *m), self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        let ghost s0 = replay(self.log@@);
        if self.pending_request_snapshot != INVALID_INDEX {
            self.send_request_snapshot();
            return;
        }
        if m.index < self.raft_log.committed {
            debug!(
                self.logger,
                "got message with lower index than committed.";
            );
            let mut to_send = Message::default();
            to_send.set_msg_type(MessageType::MsgAppendResponse);
            to_send.to = m.from;
            to_send.index = self.raft_log.committed;
            to_send.commit = self.raft_log.committed;
            let ghost pre_send = *self;
            // [SR] certified, then recorded, then handed out: the message the wrapper will queue is `spec_sent`'s
            let ghost sent = self.r.spec_sent(to_send);
            let ghost perm = RPerm { label: ActionLabel::FollowerStaleAppend { ae_term: m.term as int, ae_prev_index: m.index as int }, post: replay(self.log@@), sends: seq![msg_view(self.universe(), sent)] };
            proof {
                assert(s0.pending_reads =~= Seq::<LReadReq>::empty()); // [A8] a follower's read state is empty
                assert(s0.served_ctxs == Set::<int>::empty());
                assert(LFollowerStaleAppend(s0, replay(self.log@@), self.c@, m.term as int, m.index as int, perm.sends));
                assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
                assert(perm.sends.take(0) =~= seg_sends(self.log@@));
                assert(certified(self.log@@, self.c@, perm));
                // [experiment] the permission is the handle's before the send is recorded; it lists no write
                lemma_no_sets(perm.post);
                self.log.borrow_mut().certify_with(perm, no_sets());
                assert(next_send(self.log@@, perm, msg_view(self.universe(), sent)));
            }
            self.ghost_send_perm(Ghost(rank(self.universe(), sent.to)), Ghost(msg_view(self.universe(), sent)), Ghost(perm));
            self.r.send(to_send, &mut self.msgs);
            proof { assert(self.msgs@.last() == sent); }
            proof {
                self.lemma_wire_ok_send(pre_send, self.msgs@.last());
                assert(seg_sends(self.log@@) =~= seq![msg_view(self.universe(), pre_send.r.spec_sent(to_send))]);
                self.lemma_seg_dsts_ok_to(rank(self.universe(), m.from), ActionLabel::FollowerStaleAppend { ae_term: m.term as int, ae_prev_index: m.index as int });
            }
            self.close_seg_done(Ghost(perm));
            return;
        }

        let mut to_send = Message::default();
        to_send.to = m.from;
        to_send.set_msg_type(MessageType::MsgAppendResponse);
        let ghost mut accepted: bool = false;
        let ghost mut gperm: RPerm = RPerm { label: ActionLabel::BecomeLeader, post: s0, sends: Seq::<LRaftMessage>::empty() }; // [experiment] set below
        let ghost rl0 = self.r.raft_log;

        let ma = self
            .r.raft_log
            .maybe_append(m.index, m.log_term, m.commit, &m.entries);
        let ghost decomposed = m.entries@.len() >= 2;
        if let Some((_, last_idx)) = ma
        {
            to_send.set_index(last_idx);
            proof {
                accepted = true;
                assert(crate::ports::raftrs::coupling::append_conflict(rl0, self.r.raft_log, *m, ma.unwrap().0 as int));
                // [A9] the applied prefix is untouched: a conflict lies past the commit index
                let conflict = ma.unwrap().0 as int;
                let log0 = rl0.log_view_over(self.base());
                let log1 = self.log_view();
                if conflict != 0 {
                    let kept = log0.take(conflict - 1);
                    let rest = crate::ports::raftrs::alpha::ents_view(self.r.raft_log.universe@, m.entries@.skip(conflict - m.index - 1));
                    assert(log1 == kept + rest);
                    assert(kept.len() == conflict - 1);
                    // the kept prefix lies inside the old log (the entries below the conflict
                    // matched it, or the conflict is right after the matched prev)
                    crate::ports::raftrs::coupling::lemma_matched_entries(rl0, self.r.raft_log, *m, conflict, self.base());
                    assert(conflict - 1 <= log0.len()) by {
                        let idx = m.index as int;
                        if conflict == idx + 1 {
                            if idx > 0 { assert(rl0.spec_match_term(idx, m.log_term as int)); assert(1 <= idx <= rl0.spec_last_index()); }
                        } else {
                            let j = conflict - idx - 2;
                            assert(0 <= j < m.entries@.len() && j < conflict - idx - 1);
                            let e = m.entries@[j]; // the lemma's trigger
                            assert(1 <= idx + 1 + j <= rl0.spec_last_index() && rl0.log_view_over(self.base())[idx + j].term == e.term as int);
                        }
                    }
                    // [A10] the floor (the applied cursor or the window's start) sits below the conflict:
                    // the window starts at or below the commit index, and [fix F1 B50] the entries at
                    // or below the applied index match (after a restart it may lie above the commit index)
                    assert(conflict > rl0.applied) by {
                        if conflict <= rl0.applied {
                            let j = conflict - m.index - 1;
                            assert(m.entries@[j].index == conflict);
                            assert(rl0.spec_match_term(m.entries@[j].index as int, m.entries@[j].term as int));
                        }
                    }
                    assert(self.conf_applied_floor() < conflict);
                    assert forall|k: int| self.conf_g() < k <= self.conf_applied_floor() && 1 <= k <= log1.len() implies k <= log0.len() && #[trigger] log1[k - 1] == log0[k - 1] by {
                        // the floor < conflict; the commit index sits inside the old log
                        assert(rl0.committed < conflict);
                        assert(rl0.committed <= rl0.spec_last_index());
                        assert(k <= log0.len());
                        assert(0 <= k - 1 < kept.len());
                        assert((kept + rest)[k - 1] == kept[k - 1]);
                        assert(kept[k - 1] == log0[k - 1]);
                    }
                }
                lemma_log_conf_free_agree(log0, log1, self.conf_g(), self.conf_applied_floor()); // [A10] up to the floor
            }
            // [A7-5 BR2] the two writes; with two or more entries the k spec steps
            // are recorded as k closed groups (the last one's response is sent below)
            proof {
                assert(self.wf());
                // [A10] the gate clause by clause (the log's window and persisted position moved)
                assert(self.r.raft_log.persisted < self.r.raft_log.unstable.offset);
                assert(self.r.store_hs_core_ok());
                assert(self.r.raft_log.max_apply_unpersisted_log_limit == 0);
                assert(0 <= self.conf_g() <= self.r.raft_log.committed);
                assert(log_conf_free(self.log_view(), self.conf_g(), self.conf_applied_floor()));
                assert(self.gate_base());
                assert(self.gate_role());
                // [StateMatch] the ties one by one (the two that were rows of `gate_base` first)
                assert(self.tie_conf_index(replay(self.log@@)));
                assert(self.tie_log(replay(self.log@@)));
                assert(self.tie_votes_granted(replay(self.log@@)) && self.tie_match_index(replay(self.log@@)) && self.tie_served_ctxs(replay(self.log@@)));
                assert(self.replay_fields_inv(replay(self.log@@)));
                assert(self.gate()); assert(self.c_bound()); assert(self.role_inv()); assert(self.wire_ok());
            }
            // [experiment] an accept of at most one entry: the permission before the first record. The action (its
            // label, the state it ends in, the response) and its two writes are read from the message and from what
            // `maybe_append` left; it is shown to be the action here, not after the writes.
            let ghost single = m.entries@.len() <= 1;
            let ghost claims0 = m.index + m.entries@.len() > 0;
            let ghost mv0 = msg_view(self.universe(), *m);
            let ghost label0 = if claims0 {
                ActionLabel::FollowerAppendEntries {
                    ae_term: m.term as int, ae_leader: rank(self.universe(), m.from), ae_prev_index: m.index as int,
                    ae_prev_term: m.log_term as int, ae_entry_term: mv0->AppendEntries_entry_term,
                    ae_value: mv0->AppendEntries_value, ae_change: mv0->AppendEntries_entry_change, ae_has_entry: m.entries@.len() > 0,
                    ae_leader_commit: m.commit as int,
                }
            } else {
                ActionLabel::RejectAppendEntries {
                    ae_term: m.term as int, ae_prev_index: m.index as int,
                    ae_prev_term: m.log_term as int, ae_has_entry: m.entries@.len() > 0,
                }
            };
            let ghost f1 = LogField::RaftLog;
            let ghost v1 = LogValue::VLog(self.r.raft_log.log_view_over(s0.log));
            let ghost f2 = LogField::CommitIndex;
            let ghost v2 = LogValue::VInt(self.r.raft_log.committed as int);
            let ghost s1 = LState { log: self.r.raft_log.log_view_over(s0.log), commit_index: self.r.raft_log.committed as int, ..s0 };
            let ghost reply0 = seq![LRaftMessage::AppendResponse {
                term: m.term as int, success: claims0, match_index: m.index + m.entries@.len(), follower: self.c@.my_id, read_ctx: 0int,
            }];
            let ghost w2 = Seq::<(LogField, LogValue)>::empty();
            let ghost w1 = wr(true, f2, v2, w2);
            let ghost w0 = wr(true, f1, v1, w1);
            proof {
                if single {
                    let gp0 = RPerm { label: label0, post: s1, sends: reply0 };
                    lemma_pre(gp0, s0, true, f1, v1, w1);
                    lemma_pre(gp0, crate::protocol::Raft::ghost_log_fields::apply_set(s0, f1, v1), true, f2, v2, w2);
                    assert(crate::protocol::ghost_log_handle::apply_all::<crate::protocol::Raft::ghost_log::RaftP>(s1, w2) == s1);
                    assert(crate::protocol::Raft::ghost_log_fields::apply_set(crate::protocol::Raft::ghost_log_fields::apply_set(s0, f1, v1), f2, v2) == s1);
                    assert(s0.pending_reads =~= Seq::<LReadReq>::empty()) by { assert(old(self).r.read_only.len() == 0); }
                    assert(s0.served_ctxs =~= Set::<int>::empty());
                    self.lemma_follower_append_action_at(s0, s1, rl0, *m, true, label0, reply0);
                    gperm = RPerm { label: label0, post: s1, sends: reply0 };
                    assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
                    assert(gperm.sends.take(0) =~= seg_sends(self.log@@));
                    assert(certified(self.log@@, self.c@, gperm));
                    self.log.borrow_mut().certify_with(gperm, w0);
                }
            }
            self.ghost_accept_append(Ghost(s0), Ghost(rl0), Ghost(ma.unwrap().0 as int), m);
            proof {
                if single { // [experiment] both writes were the permission's: nothing is still expected
                    assert(self.log@.held() == Some((gperm, w2)));
                    self.log.borrow().lemma_owed();
                    assert(replay(self.log@@) == gperm.post);
                }
            }
        } else {
            debug!(
                self.logger,
                "rejected msgApp [logterm: {msg_log_term}, index: {msg_index}] \
                from {from}",
                msg_log_term = m.log_term,
                msg_index = m.index,
                from = m.from;
                "index" => m.index,
                "logterm" => ?self.raft_log.term(m.index),
            );

            let hint_index = cmp::min(m.index, self.raft_log.last_index());
            let ghost hint0 = hint_index;
            let (hint_index, hint_term) =
                self.raft_log.find_conflict_by_term(hint_index, m.log_term);
            proof {
                // [A10 B38] the scan stops at the commit index at the latest (its term is at
                // most `log_term`), or at the known dummy position right below the window
                let rl = self.r.raft_log;
                if rl.committed >= rl.spec_first_index() {
                    assert(rl.spec_first_index() <= rl.committed as int <= hint0 as int && rl.spec_term_at(rl.committed as int) <= m.log_term);
                } else {
                    rl.lemma_match_exact_from_commit(rl.committed as int);
                    assert(rl.dummy_term_known());
                }
                assert(hint_term is Some);
            }

            if hint_term.is_none() {
                fatal!(
                    self.logger,
                    "term({index}) must be valid",
                    index = hint_index
                )
            }

            to_send.index = m.index;
            to_send.reject = true;
            to_send.reject_hint = hint_index;
            to_send.log_term = hint_term.unwrap();
        }
        to_send.set_commit(self.raft_log.committed);
        let ghost pre_send = *self;
        let ghost dec = accepted && decomposed;
        let ghost mv = msg_view(self.universe(), *m);
        // [A7] an accepted entry-less append at prev 0 answers with index 0: no match
        // claim, so the answer reads (msg_view) and closes as the refusal at 0
        let ghost claims = accepted && m.index + m.entries@.len() > 0;
        let ghost label = if claims {
            ActionLabel::FollowerAppendEntries {
                ae_term: m.term as int, ae_leader: rank(self.universe(), m.from), ae_prev_index: m.index as int,
                ae_prev_term: m.log_term as int, ae_entry_term: mv->AppendEntries_entry_term,
                ae_value: mv->AppendEntries_value, ae_change: mv->AppendEntries_entry_change, ae_has_entry: m.entries@.len() > 0,
                ae_leader_commit: m.commit as int,
            }
        } else {
            ActionLabel::RejectAppendEntries {
                ae_term: m.term as int, ae_prev_index: m.index as int,
                ae_prev_term: m.log_term as int, ae_has_entry: m.entries@.len() > 0,
            }
        };
        // [SR] certified, then recorded, then handed out (a decomposed append's answer is its last component's,
        // recorded and closed with it: nothing to certify here)
        let ghost sent = self.r.spec_sent(to_send);
        let ghost aperm = if accepted && !decomposed { gperm } else { RPerm { label, post: replay(self.log@@), sends: seq![msg_view(self.universe(), sent)] } }; // [experiment] an accept's permission is the one given before its writes
        proof {
            if !dec {
                assert(seq![msg_view(self.universe(), sent)] =~= seq![LRaftMessage::AppendResponse {
                    term: m.term as int, success: claims,
                    match_index: if accepted { m.index + m.entries@.len() } else { 0int },
                    follower: self.c@.my_id,
                    read_ctx: 0int,
                }]);
                // [A8] a follower's read state is empty (role_inv)
                assert(s0.pending_reads =~= Seq::<LReadReq>::empty()) by { assert(old(self).r.read_only.len() == 0); }
                assert(s0.served_ctxs =~= Set::<int>::empty());
                assert(aperm.sends =~= seq![msg_view(self.universe(), sent)]);
                assert(aperm.label == label);
                if !accepted { self.lemma_follower_append_action(s0, rl0, *m, accepted, label, aperm.sends); } // [experiment] an accept was shown before its writes
                assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
                assert(aperm.sends.take(0) =~= seg_sends(self.log@@));
                assert(certified(self.log@@, self.c@, aperm));
                // [experiment] a refusal's permission is the handle's before the reply is recorded; it lists no write
                if !accepted { lemma_no_sets(aperm.post); self.log.borrow_mut().certify_with(aperm, no_sets()); }
                assert(self.log@.held() == Some((aperm, no_sets())));
                assert(next_send(self.log@@, aperm, msg_view(self.universe(), sent)));
            }
        }
        self.ghost_send_perm_if(Ghost(!dec), Ghost(rank(self.universe(), sent.to)), Ghost(msg_view(self.universe(), sent)), Ghost(aperm));
        self.r.send(to_send, &mut self.msgs);
        proof { assert(self.msgs@.last() == sent); }
        proof {
            if dec {
                // [A7-5 BR2] the wire response is the last component's, already recorded
                let x = self.msgs@.last();
                let k = m.entries@.len() as int;
                assert(x == pre_send.r.spec_sent(to_send));
                assert(msg_view(self.universe(), x) == crate::ports::raftrs::coupling::append_resp(self.c@.my_id, *m, k - 1));
                assert(msg_view_at(self.universe(), x, 0) == msg_view(self.universe(), x));
                assert(comp_recorded_in(self.log@@, self.universe(), x, 0));
                assert(comps_recorded_in(self.log@@, self.universe(), x, 0));
                assert(comps_recorded_in(self.log@@, self.universe(), x, 1));
                assert(self.wire_recorded(x));
                self.lemma_wire_ok_copy(pre_send, x);
                assert(self.inv());
            } else {
                self.lemma_wire_ok_send(pre_send, self.msgs@.last());
                assert(seg_sends(self.log@@) =~= seq![msg_view(self.universe(), pre_send.r.spec_sent(to_send))]);
                assert(seg_sends(self.log@@) =~= seq![LRaftMessage::AppendResponse {
                    term: m.term as int, success: claims,
                    match_index: if accepted { m.index + m.entries@.len() } else { 0int },
                    follower: self.c@.my_id,
                    read_ctx: 0int,
                }]);
                // [A8] a follower's read state is empty (role_inv)
                assert(s0.pending_reads =~= Seq::<LReadReq>::empty()) by { assert(old(self).r.read_only.len() == 0); }
                assert(s0.served_ctxs =~= Set::<int>::empty());
                if !accepted { self.lemma_follower_append_action(s0, rl0, *m, accepted, label, seg_sends(self.log@@)); } // [experiment]
                self.lemma_seg_dsts_ok_to(rank(self.universe(), m.from), label);
            }
        }
        self.close_seg_done_if(Ghost(!dec), Ghost(aperm));
    }

    // TODO: revoke pub when there is a better way to test.
    /// For a message, commit and send out heartbeat.
    // [A3] LFollowerHeartbeat: the commit moves (Set CommitIndex) and the
    // heartbeat response is the segment's send.
    pub fn handle_heartbeat(&mut self, mut m: Message)
        requires
            old(self).inv_mid(), old(self).at_boundary(),
            seg_trigger(old(self).log@@) == Some(GEntry::Recv(rank(old(self).universe(), m.from), msg_view(old(self).universe(), m))),
            old(self).r.state == StateRole::Follower,
            m.msg_type == MessageType::MsgHeartbeat,
            m.term == old(self).r.term,
            m.from != old(self).r.id,
            m.commit <= old(self).r.raft_log.spec_last_index(), // [0b-0 B22] `commit_to`'s contract
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::recvs_of(old(self).universe(), old(self).log@@, self.log@@, m), self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        let ghost s0 = replay(self.log@@);
        // [experiment] the permission, before anything is recorded: the action (FollowerHeartbeat), its one write
        // (the commit index the heartbeat leaves) and its one message (the response), from the state and the message
        let ghost rc0: int = if m.context@.len() > 0 { ctx_view(m.context@) } else { 0int };
        let ghost newc: int = if m.commit > self.r.raft_log.committed { m.commit as int } else { self.r.raft_log.committed as int };
        let ghost label0 = ActionLabel::FollowerHeartbeat { ae_term: m.term as int, ae_leader_commit: m.commit as int, ae_read_ctx: rc0 };
        let ghost post0 = crate::protocol::Raft::ghost_log_fields::apply_set(s0, LogField::CommitIndex, LogValue::VInt(newc));
        let ghost reply0 = LRaftMessage::AppendResponse { term: m.term as int, success: true, match_index: 0int, follower: self.c@.my_id, read_ctx: rc0 };
        let ghost perm0 = RPerm { label: label0, post: post0, sends: seq![reply0] };
        let ghost w1 = Seq::<(LogField, LogValue)>::empty();
        let ghost w0 = wr(true, LogField::CommitIndex, LogValue::VInt(newc), w1);
        proof {
            lemma_pre(perm0, s0, true, LogField::CommitIndex, LogValue::VInt(newc), w1);
            assert(crate::protocol::ghost_log_handle::apply_all::<crate::protocol::Raft::ghost_log::RaftP>(post0, w1) == post0);
            assert(s0.pending_reads =~= Seq::<LReadReq>::empty());
            assert(s0.served_ctxs == Set::<int>::empty());
            assert(LFollowerHeartbeat(s0, post0, self.c@, m.term as int, m.commit as int, rc0, perm0.sends));
            assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
            assert(perm0.sends.take(0) =~= seg_sends(self.log@@));
            assert(certified(self.log@@, self.c@, perm0));
            self.log.borrow_mut().certify_with(perm0, w0);
        }
        self.r.raft_log.commit_to(m.commit);
        proof { assert(self.log_view() =~= s0.log); }
        self.ghost_set(Ghost(LogField::CommitIndex), Ghost(LogValue::VInt(self.r.raft_log.committed as int)));
        proof { // [experiment] the write was the permission's: the state is the permission's, from the handle's invariant
            assert(self.log@.held() == Some((perm0, w1)));
            self.log.borrow().lemma_owed();
            assert(replay(self.log@@) == post0);
        }
        if self.pending_request_snapshot != INVALID_INDEX {
            self.send_request_snapshot();
            return;
        }
        // [A8] the heartbeat's context, if any, is a read probe (the message's
        // read_ctx) and the response echoes it (the response's read_ctx)
        let ghost voters = self.universe();
        let ghost has_ctx = m.context@.len() > 0;
        let ghost rc: int = if has_ctx { ctx_view(m.context@) } else { 0int };
        let ghost ctx0 = m.context@;
        let mut to_send = Message::default();
        to_send.set_msg_type(MessageType::MsgHeartbeatResponse);
        to_send.to = m.from;
        to_send.context = m.take_context();
        to_send.commit = self.raft_log.committed;
        // the response is recorded before the wire push: it closes LFollowerHeartbeat
        let ghost sent_msg = self.r.spec_sent(to_send);
        let ghost src = rank(voters, m.from);
        let ghost label = ActionLabel::FollowerHeartbeat { ae_term: m.term as int, ae_leader_commit: m.commit as int, ae_read_ctx: rc };
        // [SR] the action is certified before its send is recorded
        let ghost perm = perm0; // [experiment] the permission given at the start
        proof {
            assert(msg_view(voters, sent_msg) == reply0);
            assert(label == label0);
            assert(sent_msg.context@ == ctx0);
            assert(s0.pending_reads =~= Seq::<LReadReq>::empty()); // [A8] a follower's read state is empty
            assert(s0.served_ctxs == Set::<int>::empty());
            assert(LFollowerHeartbeat(s0, replay(self.log@@), self.c@, m.term as int, m.commit as int, rc, perm.sends));
            assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
            assert(perm.sends.take(0) =~= seg_sends(self.log@@));
            assert(certified(self.log@@, self.c@, perm));
            assert(w1 =~= no_sets());
            assert(self.log@.held() == Some((perm, no_sets())));
            assert(next_send(self.log@@, perm, msg_view(voters, sent_msg)));
        }
        self.ghost_send_perm(Ghost(src), Ghost(msg_view(voters, sent_msg)), Ghost(perm));
        proof {
            assert(sent_msg.context@ == ctx0);
            assert(seg_sends(self.log@@) =~= seq![msg_view(voters, sent_msg)]);
            self.lemma_seg_dsts_ok_to(src, label);
        }
        self.close_seg_done(Ghost(perm));
        let ghost pre_send = *self;
        self.r.send(to_send, &mut self.msgs);
        proof {
            assert(self.msgs@.last() == sent_msg);
            assert(self.log@@.take(self.log@@.len() as int) =~= self.log@@);
            assert(msg_view_count(sent_msg) == 1);
            assert(comp_recorded_in(self.log@@, voters, sent_msg, 0));
            assert(comps_recorded_in(self.log@@, voters, sent_msg, 0));
            self.lemma_wire_ok_copy(pre_send, sent_msg);
        }
    }

    // [A10] LInstallSnapshot: `restore` decides the outcome and records the segment
    // with its reply; the wire reply sent here is that recorded send's copy.
    // [port, T3] the two reply constructions folded into one (the index differs).
    fn handle_snapshot(&mut self, mut m: Message)
        requires
            old(self).inv_mid(), old(self).at_boundary(),
            seg_trigger(old(self).log@@) == Some(GEntry::Recv(rank(old(self).universe(), m.from), msg_view(old(self).universe(), m))),
            old(self).r.state == StateRole::Follower,
            m.msg_type == MessageType::MsgSnapshot,
            m.term == old(self).r.term,
            m.from != old(self).r.id,
            old(self).universe().contains(m.from),
            m.snapshot is Some,
            crate::ports::raftrs::coupling::snapshot_ok(old(self).universe(), old(self).c@, m.snapshot.unwrap()),
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::recvs_of(old(self).universe(), old(self).log@@, self.log@@, m), self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self), // [0b-0] RawNode's apply window, [A10] the pending snapshot,
    {
        let metadata = m.get_snapshot().get_metadata();
        let (sindex, sterm) = (metadata.index, metadata.term);
        let ghost from = m.from;
        let restored = self.restore(m.take_snapshot(), Ghost(from)); // [port, T3] the two branches' reply construction folded below
        let mut to_send = Message::default(); // [port, T3] one reply message (the index differs per branch)
        to_send.set_msg_type(MessageType::MsgAppendResponse); // [port, T3]
        to_send.to = m.from; // [port, T3]
        if restored {
            info!(
                self.logger,
                "[commit: {commit}, term: {term}] restored snapshot [index: {snapshot_index}, term: {snapshot_term}]",
                term = self.term,
                commit = self.raft_log.committed,
                snapshot_index = sindex,
                snapshot_term = sterm;
            );
            to_send.index = self.raft_log.last_index(); // [port, T3]
        } else {
            info!(
                self.logger,
                "[commit: {commit}] ignored snapshot [index: {snapshot_index}, term: {snapshot_term}]",
                commit = self.raft_log.committed,
                snapshot_index = sindex,
                snapshot_term = sterm;
            );
            to_send.index = self.raft_log.committed; // [port, T3]
        }
        let ghost pre_send = *self;
        self.r.send(to_send, &mut self.msgs); // [port, T3] the one send of the folded branches
        proof {
            // the wire reply copies the send `restore` recorded (rule E1)
            let x = self.msgs@.last();
            let u = self.universe();
            assert(x == pre_send.r.spec_sent(to_send));
            assert(x.index == pre_send.r.raft_log.committed);
            assert(msg_view(u, x) == pre_send.install_reply_view());
            assert(msg_view_at(u, x, 0) == msg_view(u, x));
            let k = choose|k: int| 0 <= k < pre_send.log@@.len() && pre_send.log@@[k] == GEntry::Send(rank(u, from), pre_send.install_reply_view());
            assert(self.log@@[k] == GEntry::Send(rank(u, x.to), msg_view_at(u, x, 0)));
            assert(comp_recorded_in(self.log@@, u, x, 0));
            assert(comps_recorded_in(self.log@@, u, x, 0));
            assert(comps_recorded_in(self.log@@, u, x, 1));
            assert(self.wire_recorded(x));
            self.lemma_wire_ok_copy(pre_send, x);
            assert(self.inv());
        }
    }

    /// [port, T3] `ids.iter().any(|id| *id == x)` as a loop with a specification.
    fn ids_contain(s: &[u64], x: u64) -> (r: bool)
        ensures r == s@.contains(x),
    {
        let mut i: usize = 0;
        while i < s.len()
            invariant i <= s@.len(), forall|j: int| 0 <= j < i ==> s@[j] != x,
            decreases s@.len() - i,
        {
            if s[i] == x {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Recovers the state machine from a snapshot. It restores the log and the
    /// configuration of state machine.
    // [A10] Verified: LInstallSnapshot's three outcomes (a decline, a fast-forward of
    // the commit index, the install). The segment opened at the snapshot's receipt is
    // closed here with its reply recorded (`from`, ghost, is the sender); the caller's
    // wire reply is that send's copy (`lemma_wire_ok_copy`, as for a multi-entry
    // append). [port, T3] the ConfState membership test (`iter().chain(..).all(..)`)
    // as three membership tests; `confchange::restore` through its gated wrapper.
    #[verifier::spinoff_prover] #[verifier::rlimit(240)] // was 120; [A21] the log is read through its handle
    pub fn restore(&mut self, snap: Snapshot, Ghost(from): Ghost<u64>) -> (r: bool)
        requires
            old(self).inv_mid(), old(self).at_boundary(),
            old(self).r.state == StateRole::Follower,
            old(self).universe().contains(from), from != old(self).r.id,
            crate::ports::raftrs::coupling::snapshot_ok(old(self).universe(), old(self).c@, snap),
            seg_trigger(old(self).log@@) == Some(GEntry::Recv(rank(old(self).universe(), from),
                LRaftMessage::Snapshot { term: old(self).r.term as int, index: snap.spec_metadata().index as int,
                    snap_term: snap.spec_metadata().term as int, prefix: snap.prefix@ })),
        ensures
            log_grows(old(self).log@@, self.log@@), // [A19] the log only grows
            crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), // [A19] IOMatch's receive half
            self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed, Self::snap_kept(old(self), self),
            self.r.term == old(self).r.term, self.r.id == old(self).r.id, self.r.state == StateRole::Follower,
            self.msgs == old(self).msgs,
            r ==> self.r.raft_log.spec_last_index() == self.r.raft_log.committed,
            // the reply is recorded: an AppendResponse at the commit index after the step
            exists|k: int| 0 <= k < self.log@@.len() && self.log@@[k] == GEntry::Send(rank(self.universe(), from), self.install_reply_view()),
    {
        let ghost u = self.universe();
        let ghost s0 = replay(self.log@@);
        let ghost index = snap.spec_metadata().index as int;
        let ghost snap_term = snap.spec_metadata().term as int;
        let ghost pv = snap.prefix@;
        let ghost label = ActionLabel::InstallSnapshot { term: self.r.term as int, index, snap_term, prefix: pv };
        let ghost src = rank(u, from);
        proof {
            lemma_rank_bounds(u, from);
            vstd::set_lib::lemma_int_range(0, u.len() as int);
            assert(self.c@.servers.contains(src));
            assert(pv.len() == index);
            assert(pv[index - 1].term == snap_term);
            assert(s0.role is Follower && s0.current_term == self.r.term as int);
        }
        if snap.get_metadata().index < self.raft_log.committed {
            // outcome (i): declined, nothing changes
            // [SR] the action is certified before its send is recorded
            let ghost perm = RPerm { label, post: replay(self.log@@), sends: seq![self.install_reply_view()] };
            proof {
                assert(LInstallSnapshot(s0, replay(self.log@@), self.c@, self.r.term as int, index, snap_term, pv, perm.sends));
                assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
                assert(certified(self.log@@, self.c@, perm));
                assert(perm.sends.take(0) =~= seg_sends(self.log@@));
                // [experiment] the permission is the handle's before the reply is recorded; it lists no write
                lemma_no_sets(perm.post);
                self.log.borrow_mut().certify_with(perm, no_sets());
                assert(next_send(self.log@@, perm, self.install_reply_view()));
            }
            self.ghost_send_perm(Ghost(src), Ghost(self.install_reply_view()), Ghost(perm));
            proof {
                assert(seg_sends(self.log@@) =~= seq![self.install_reply_view()]);
                self.lemma_seg_dsts_ok_to(src, label);
            }
            self.close_seg_done(Ghost(perm));
            proof { assert(self.log@@[self.log@@.len() - 2] == GEntry::Send(src, self.install_reply_view())); }
            return false;
        }
        if self.state != StateRole::Follower {
            // This is defense-in-depth: if the leader somehow ended up applying a
            // snapshot, it could move into a new term without moving into a
            // follower state. This should never fire, but if it did, we'd have
            // prevented damage by returning early, so log only a loud warning.
            //
            // At the time of writing, the instance is guaranteed to be in follower
            // state when this method is called. ([A10] the gate: the caller is a follower)
            warn!(self.logger, "non-follower attempted to restore snapshot"; "state" => ?self.state);
            self.become_follower(self.term + 1, INVALID_ID); // [port, T3] `INVALID_INDEX` (the same 0) as the id constant it names
            return false;
        }

        // More defense-in-depth: throw away snapshot if recipient is not in the
        // config. This shouldn't ever happen (at the time of writing) but lots of
        // code here and there assumes that r.id is in the progress tracker.
        let meta = snap.get_metadata();
        let (snap_index, snap_term_x) = (meta.index, meta.term); // [port, T3] `snap_term` renamed: the ghost `snap_term` above shadows it
        let cs = meta.get_conf_state();
        // `learners_next` doesn't need to be checked. According to the rules, if a peer in
        // `learners_next`, it has to be in `voters_outgoing`.
        if !Self::ids_contain(cs.get_voters(), self.id) && !Self::ids_contain(cs.get_learners(), self.id) // [port, T3] `iter().chain(..).all(..)` as three tests
            && !Self::ids_contain(cs.get_voters_outgoing(), self.id)
        {
            warn!(self.logger, "attempted to restore snapshot but it is not in the ConfState"; "conf_state" => ?cs);
            // outcome (i): declined (the spec lets a follower decline any snapshot)
            // [SR] the action is certified before its send is recorded
            let ghost perm = RPerm { label, post: replay(self.log@@), sends: seq![self.install_reply_view()] };
            proof {
                assert(LInstallSnapshot(s0, replay(self.log@@), self.c@, self.r.term as int, index, snap_term, pv, perm.sends));
                assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
                assert(certified(self.log@@, self.c@, perm));
                assert(perm.sends.take(0) =~= seg_sends(self.log@@));
                // [experiment] the permission is the handle's before the reply is recorded; it lists no write
                lemma_no_sets(perm.post);
                self.log.borrow_mut().certify_with(perm, no_sets());
                assert(next_send(self.log@@, perm, self.install_reply_view()));
            }
            self.ghost_send_perm(Ghost(src), Ghost(self.install_reply_view()), Ghost(perm));
            proof {
                assert(seg_sends(self.log@@) =~= seq![self.install_reply_view()]);
                self.lemma_seg_dsts_ok_to(src, label);
            }
            self.close_seg_done(Ghost(perm));
            proof { assert(self.log@@[self.log@@.len() - 2] == GEntry::Send(src, self.install_reply_view())); }
            return false;
        }
        let ghost csv = snap.spec_metadata().conf_state.unwrap();
        proof {
            // this node is in the snapshot's configuration (the test above)
            assert(*cs == csv);
            assert(csv.voters@.contains(self.r.id) || csv.learners@.contains(self.r.id) || csv.voters_outgoing@.contains(self.r.id));
        }

        // Now go ahead and actually restore.

        proof { self.r.raft_log.lemma_match_exact_from_commit(index); } // [A10] the position is at or above the commit index
        if self.pending_request_snapshot == INVALID_INDEX
            && self.raft_log.match_term(meta.index, meta.term)
        {
            info!(
                self.logger,
                "fast-forwarded commit to snapshot";
                "commit" => self.raft_log.committed,
                "last_index" => self.raft_log.last_index(),
                "last_term" => self.raft_log.last_term(),
                "snapshot_index" => snap_index,
                "snapshot_term" => snap_term_x // [port, T3] renamed
            );
            // outcome (ii): the log matches, the commit index moves to the snapshot's position
            let ghost lv0 = self.log_view();
            self.r.raft_log.commit_to(meta.index);
            // [experiment] the permission before anything is recorded: InstallSnapshot, the commit index, then the reply
            let ghost civ = LogValue::VInt(index);
            let ghost perm = RPerm { label, post: app(s0, true, LogField::CommitIndex, civ), sends: seq![self.install_reply_view()] };
            proof {
                assert(self.log_view() =~= lv0);
                assert(s0.log[index - 1].term == snap_term);
                assert(perm.post == (LState { commit_index: index, ..s0 }));
                assert(LInstallSnapshot(s0, perm.post, self.c@, self.r.term as int, index, snap_term, pv, perm.sends));
                assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
                assert(certified(self.log@@, self.c@, perm));
                assert(perm.sends.take(0) =~= seg_sends(self.log@@));
                lemma_pre(perm, s0, true, LogField::CommitIndex, civ, no_sets());
                lemma_no_sets(perm.post);
                self.log.borrow_mut().certify_with(perm, wr(true, LogField::CommitIndex, civ, no_sets()));
            }
            self.ghost_set(Ghost(LogField::CommitIndex), Ghost(LogValue::VInt(index)));
            proof {
                assert(self.state_view() == replay(self.log@@));
                assert(replay(self.log@@) == (LState { commit_index: index, ..s0 }));
                assert(next_send(self.log@@, perm, self.install_reply_view()));
            }
            self.ghost_send_perm(Ghost(src), Ghost(self.install_reply_view()), Ghost(perm));
            proof {
                assert(seg_sends(self.log@@) =~= seq![self.install_reply_view()]);
                assert(replay(self.log@@) == (LState { commit_index: index, ..s0 }));
                self.lemma_seg_dsts_ok_to(src, label);
                assert(self.gate_base());
                assert(self.inv_mid());
            }
            self.close_seg_done(Ghost(perm));
            proof { assert(self.log@@[self.log@@.len() - 2] == GEntry::Send(src, self.install_reply_view())); }
            return false;
        }

        // [fix F1] A snapshot below the applied index would take the application back. A node
        // restarted with its applied index above the commit index (`Config::applied`) declines it.
        if snap_index < self.raft_log.applied {
            info!(
                self.logger,
                "declined snapshot below the applied index";
                "applied" => self.raft_log.applied,
                "snapshot_index" => snap_index,
            );
            // outcome (i): declined
            // [SR] the action is certified before its send is recorded
            let ghost perm = RPerm { label, post: replay(self.log@@), sends: seq![self.install_reply_view()] };
            proof {
                assert(LInstallSnapshot(s0, replay(self.log@@), self.c@, self.r.term as int, index, snap_term, pv, perm.sends));
                assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
                assert(certified(self.log@@, self.c@, perm));
                assert(perm.sends.take(0) =~= seg_sends(self.log@@));
                // [experiment] the permission is the handle's before the reply is recorded; it lists no write
                lemma_no_sets(perm.post);
                self.log.borrow_mut().certify_with(perm, no_sets());
                assert(next_send(self.log@@, perm, self.install_reply_view()));
            }
            self.ghost_send_perm(Ghost(src), Ghost(self.install_reply_view()), Ghost(perm));
            proof {
                assert(seg_sends(self.log@@) =~= seq![self.install_reply_view()]);
                self.lemma_seg_dsts_ok_to(src, label);
            }
            self.close_seg_done(Ghost(perm));
            proof { assert(self.log@@[self.log@@.len() - 2] == GEntry::Send(src, self.install_reply_view())); }
            return false;
        }

        // outcome (iii): the log becomes the prefix, the configuration is recomputed from it
        proof { assert(!self.r.raft_log.spec_match_term(index, snap_term)); }
        let ghost pre_install = *self;
        self.r.raft_log.restore(snap);
        let cs = self
            .r
            .raft_log
            .pending_snapshot()
            .unwrap()
            .get_metadata()
            .get_conf_state();

        self.prs.clear();
        let last_index = self.raft_log.last_index();
        // [A11-2] the snapshot's configuration names nodes of the universe, which has no node 0
        proof { crate::ports::raftrs::coupling::lemma_cs_ids_nonzero_of_universe(self.universe(), *cs); }
        if let Err(e) = confchange::restore_gated(&mut self.prs, last_index, cs) { // [port, T3] through the gated wrapper
            // This should never happen. Either there's a bug in our config change
            // handling or the client corrupted the conf change.
            fatal!(self.logger, "unable to restore config {:?}: {}", cs, e);
        }
        // (ghost) the install: the log, the commit index and the configuration from the prefix
        // [experiment] the permission before anything is recorded: InstallSnapshot, its five writes, then the reply
        let ghost v1 = LogValue::VLog(pv);
        let ghost v2 = LogValue::VInt(index);
        let ghost v3 = LogValue::VIntSet(prefix_config(self.c@, pv).0);
        let ghost v4 = LogValue::VIntSet(prefix_config(self.c@, pv).1);
        let ghost v5 = LogValue::VInt(last_conf_index(pv));
        let ghost perm = RPerm { label, sends: seq![self.install_reply_view()],
            post: LState { log: pv, commit_index: index, config: prefix_config(self.c@, pv).0, outgoing: prefix_config(self.c@, pv).1,
                conf_index: last_conf_index(pv), ..s0 } };
        proof {
            let t1 = app(s0, true, LogField::RaftLog, v1);
            let t2 = app(t1, true, LogField::CommitIndex, v2);
            let t3 = app(t2, true, LogField::Config, v3);
            let t4 = app(t3, true, LogField::Outgoing, v4);
            let w5 = wr(true, LogField::ConfIndex, v5, no_sets());
            let w4 = wr(true, LogField::Outgoing, v4, w5);
            let w3 = wr(true, LogField::Config, v3, w4);
            let w2 = wr(true, LogField::CommitIndex, v2, w3);
            lemma_pre(perm, t4, true, LogField::ConfIndex, v5, no_sets());
            lemma_pre(perm, t3, true, LogField::Outgoing, v4, w5);
            lemma_pre(perm, t2, true, LogField::Config, v3, w4);
            lemma_pre(perm, t1, true, LogField::CommitIndex, v2, w3);
            lemma_pre(perm, s0, true, LogField::RaftLog, v1, w2);
            lemma_no_sets(perm.post);
            assert(app(t4, true, LogField::ConfIndex, v5) == perm.post);
            assert(LInstallSnapshot(s0, perm.post, self.c@, self.r.term as int, index, snap_term, pv, perm.sends));
            assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
            assert(perm.sends.take(0) =~= seg_sends(self.log@@));
            self.log.borrow_mut().certify_with(perm, wr(true, LogField::RaftLog, v1, w2));
        }
        self.ghost_set(Ghost(LogField::RaftLog), Ghost(LogValue::VLog(pv)));
        self.ghost_set(Ghost(LogField::CommitIndex), Ghost(LogValue::VInt(index)));
        self.ghost_set(Ghost(LogField::Config), Ghost(LogValue::VIntSet(prefix_config(self.c@, pv).0)));
        self.ghost_set(Ghost(LogField::Outgoing), Ghost(LogValue::VIntSet(prefix_config(self.c@, pv).1)));
        self.ghost_set(Ghost(LogField::ConfIndex), Ghost(LogValue::VInt(last_conf_index(pv))));
        proof {
            let c = self.c@;
            assert(self.log_view() == pv);
            assert(self.voters() == csv.voters@.to_set());
            assert(self.prs.conf.voters.outgoing_view() == csv.voters_outgoing@.to_set());
            assert(self.config_view() == prefix_config(c, pv).0);
            assert(self.outgoing_view() == prefix_config(c, pv).1);
            assert(self.reads_view() =~= pre_install.reads_view());
            assert(self.state_view() == replay(self.log@@));
            // the gate: the prefix's configuration is applied up to the snapshot (the floor)
            crate::ports::raftrs::coupling::lemma_last_conf_index_free(pv);
            assert(self.conf_applied_floor() == index);
            assert(log_conf_free(pv, last_conf_index(pv), index));
            if last_conf_index(pv) == 0 {
                assert(log_conf_free(pv, 0, pv.len() as int));
                crate::ports::raftrs::coupling::lemma_prefix_config_conf_free(c, pv);
                assert(idx_view(u, self.voters()) == idx_view(u, u));
                crate::ports::raftrs::coupling::lemma_idx_view_eq_subset(u, self.voters(), u);
                crate::ports::raftrs::coupling::lemma_idx_view_empty_iff(u, self.prs.conf.voters.outgoing_view());
            }
            assert(self.voters().len() > 0);
            assert(self.gate_base());
            assert(self.gate_role());
            assert(self.role_inv());
            assert(self.wf_sans_promotable());
            assert(self.inv_mid_sans_promotable());
        }
        proof {
            assert(replay(self.log@@) == (LState {
                log: pv, commit_index: index,
                config: prefix_config(self.c@, pv).0, outgoing: prefix_config(self.c@, pv).1,
                conf_index: last_conf_index(pv), ..s0 }));
            assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
            assert(perm.sends.take(0) =~= seg_sends(self.log@@));
            assert(perm.sends =~= seq![self.install_reply_view()]);
            assert(self.log@.held() == Some((perm, no_sets())));
            assert(next_send(self.log@@, perm, self.install_reply_view()));
        }
        self.ghost_send_perm(Ghost(src), Ghost(self.install_reply_view()), Ghost(perm));
        proof {
            assert(seg_sends(self.log@@) =~= seq![self.install_reply_view()]);
            self.lemma_seg_dsts_ok_to(src, label);
        }
        self.close_seg_done(Ghost(perm));
        let ghost k_send = self.log@@.len() - 2;
        proof { assert(self.log@@[k_send] == GEntry::Send(src, self.install_reply_view())); assert(self.inv_sans_promotable()); }
        let new_cs = self.post_conf_change();
        let cs = self
            .r
            .raft_log
            .pending_snapshot()
            .unwrap()
            .get_metadata()
            .get_conf_state();
        proof {
            // the tracker restored from the snapshot's ConfState is what `to_conf_state` reports;
            // this node is in that ConfState (the test above), so it has a progress
            assert(*cs == csv);
            assert(csv.voters@.to_set().contains(self.r.id) || csv.learners@.to_set().contains(self.r.id) || csv.voters_outgoing@.to_set().contains(self.r.id));
            assert(self.prs.tracked_ids().contains(self.r.id));
            assert(self.prs.progress@.contains_key(self.r.id));
            assert(self.prs.progress@[self.r.id].wf());
        }
        if !crate::ports::raftrs::shims::raft_proto::conf_state_eq(cs, &new_cs) {
            fatal!(self.logger, "invalid restore: {:?} != {:?}", cs, new_cs);
        }

        // TODO: this is untested and likely unneeded
        let ghost pre_pr = *self;
        let pr = self.prs.get_mut(self.id).unwrap();
        pr.maybe_update(pr.next_idx - 1);
        proof {
            ProgressTracker::lemma_wf_insert(pre_pr.prs, self.prs, self.r.id, self.prs.progress@[self.r.id]);
            Self::lemma_match_view_same(&pre_pr, self);
            assert(self.state_view() == pre_pr.state_view());
            assert forall|idx: u64| #[trigger] self.prs.progress@.contains_key(idx) implies
                self.prs.progress@[idx].pending_request_snapshot == INVALID_INDEX by {
                if idx != self.r.id { assert(self.prs.progress@[idx] == pre_pr.prs.progress@[idx]); }
            }
            assert(self.gate_base());
            assert(self.gate_role());
            assert(self.role_inv());
            assert(self.wf());
            assert(self.inv());
            assert(self.log@@[k_send] == GEntry::Send(src, self.install_reply_view()));
        }

        self.r.pending_request_snapshot = INVALID_INDEX;
        proof { assert(self.inv()); }

        info!(
            self.logger,
            "restored snapshot";
            "commit" => self.raft_log.committed,
            "last_index" => self.raft_log.last_index(),
            "last_term" => self.raft_log.last_term(),
            "snapshot_index" => snap_index,
            "snapshot_term" => snap_term_x, // [port, T3] renamed
        );

        true
    }

    /// Updates the in-memory state and, when necessary, carries out additional actions
    /// such as reacting to the removal of nodes or changed quorum requirements.
    // [A9] Verified: the follow-ups of an applied change at a leader -- a commit the
    // smaller quorum allows (LAdvanceCommitIndex, then a broadcast) or a probe of every
    // peer (LSendAppendEntries each); the read-queue re-check is outside this cut
    // (`apply_pre`: no read pending), the transfer abort is unmarked.
    // [port, T3] `iter_mut().filter(..).for_each(..)` as a key-snapshot loop with `get_mut`;
    // `is_some_and(closure)` as a match.
    /// [A11-2] The constructor's `post_conf_change`: at a fresh follower it computes the
    /// `ConfState` and sets `promotable`, and returns (the follow-ups are a leader's), so
    /// it needs no ghost coupling (the log is bound after construction). [port, T3]
    fn post_conf_change_at_start(&mut self) -> (cs: ConfState)
        requires old(self).wf(), old(self).prs.conf_shape_ok(),
        ensures self.wf(),
            *self == (Raft { r: RaftCore { promotable: self.r.promotable, ..old(self).r }, ..*old(self) }),
            self.r.promotable == (old(self).prs.conf.voters.incoming_view().contains(old(self).r.id)
                || old(self).prs.conf.voters.outgoing_view().contains(old(self).r.id)),
            cs.voters@.to_set() == old(self).prs.conf.voters.incoming_view(),
            cs.voters_outgoing@.to_set() == old(self).prs.conf.voters.outgoing_view(),
            cs.learners@.to_set() == old(self).prs.conf.learners@,
            cs.learners_next@.to_set() == old(self).prs.conf.learners_next@,
            cs.auto_leave == old(self).prs.conf.auto_leave,
    {
        info!(self.logger, "switched to configuration"; "config" => ?self.prs.conf());
        let cs = self.prs.conf().to_conf_state();
        let is_voter = self.prs.conf().voters.contains(self.id);
        self.r.promotable = is_voter;
        cs
    }

    /// [A11-2] The constructor's `become_follower(term, INVALID_ID)`: `reset` at the node's
    /// own term on a fresh node, whose marked writes are all no-ops (`reset`'s contract: the
    /// ghost log does not move when the term, the tally and the reads are already what a
    /// reset leaves), then the follower's own writes. Spelled as the exec statements, so
    /// that it needs no ghost coupling (the log is bound after construction). [port, T3]
    fn reset_at_start(&mut self)
        requires old(self).wf(),
        ensures
            self.wf(),
            self.r == (RaftCore {
                leader_id: INVALID_ID, randomized_election_timeout: self.r.randomized_election_timeout,
                election_elapsed: 0, heartbeat_elapsed: 0, lead_transferee: None, pending_conf_index: 0,
                read_only: self.r.read_only, pending_request_snapshot: INVALID_INDEX, state: StateRole::Follower,
                raft_log: RaftLog { max_apply_unpersisted_log_limit: 0, ..old(self).r.raft_log },
                ..old(self).r
            }),
            self.r.read_only.len() == 0, self.r.read_only.wf(), self.r.read_only.option == old(self).r.read_only.option,
            self.prs.conf == old(self).prs.conf, self.prs.votes@ == Map::<u64, bool>::empty(),
            self.prs.group_commit == old(self).prs.group_commit,
            self.prs.progress@.dom() == old(self).prs.progress@.dom(),
            forall|id: u64| #[trigger] self.prs.progress@.contains_key(id) ==>
                (id != self.r.id ==> self.prs.progress@[id].matched == 0)
                && (id == self.r.id ==> self.prs.progress@[id].matched == self.r.raft_log.persisted)
                && self.prs.progress@[id].next_idx == self.r.raft_log.spec_last_index() + 1
                && self.prs.progress@[id].pending_snapshot == 0
                && self.prs.progress@[id].pending_request_snapshot == INVALID_INDEX
                && self.prs.progress@[id].state == ProgressState::Probe,
            self.msgs == old(self).msgs, self.log == old(self).log, self.c == old(self).c, self.universe == old(self).universe,
            self.votes_g() == old(self).votes_g(), self.match_g() == old(self).match_g(), self.next_g() == old(self).next_g(),
            self.served_g() == old(self).served_g(), self.conf_g() == old(self).conf_g(),
    {
        self.r.leader_id = INVALID_ID;
        self.reset_randomized_election_timeout();
        self.r.election_elapsed = 0;
        self.r.heartbeat_elapsed = 0;
        self.abort_leader_transfer();
        self.prs.reset_votes();
        self.r.pending_conf_index = 0;
        self.r.read_only = ReadOnly::new(self.read_only.option);
        self.r.pending_request_snapshot = INVALID_INDEX;

        let last_index = self.raft_log.last_index();
        let committed = self.raft_log.committed;
        let persisted = self.raft_log.persisted;
        let self_id = self.id;
        // [port, T3] `for (&id, pr) in self.mut_prs().iter_mut()` as a key-snapshot loop with `get_mut`
        let ghost r0 = self.r;
        let ghost g0 = *self;
        let ids = crate::ports::raftrs::shims::keys_of(&self.prs.progress);
        for k in 0..ids.len()
            invariant
                self.wf(),
                self.r == r0,
                self.prs.progress@.dom() == old(self).prs.progress@.dom(),
                self.prs.conf == g0.prs.conf,
                self.prs.votes@ == g0.prs.votes@,
                self.prs.group_commit == g0.prs.group_commit,
                self.msgs == g0.msgs, self.log == g0.log, self.c == g0.c, self.universe == g0.universe, self.tv == g0.tv, // [fix F10] (B45)
                self.votes_g() == g0.votes_g(), self.match_g() == g0.match_g(), self.next_g() == g0.next_g(),
                self.served_g() == g0.served_g(), self.conf_g() == g0.conf_g(),
                ids@.to_set() == old(self).prs.progress@.dom(),
                ids@.no_duplicates(),
                last_index < u64::MAX,
                persisted < u64::MAX,
                last_index == self.r.raft_log.spec_last_index(),
                forall|j: int| 0 <= j < k ==> {
                    let id = #[trigger] ids@[j];
                    &&& self.prs.progress@.contains_key(id)
                    &&& (id != self_id ==> self.prs.progress@[id].matched == 0)
                    &&& (id == self_id ==> self.prs.progress@[id].matched == persisted)
                    &&& self.prs.progress@[id].next_idx == last_index + 1
                    &&& self.prs.progress@[id].pending_request_snapshot == INVALID_INDEX
                    &&& self.prs.progress@[id].pending_snapshot == 0
                    &&& self.prs.progress@[id].state == ProgressState::Probe
                },
                forall|id: u64| #[trigger] self.prs.progress@.contains_key(id) && !ids@.take(k as int).contains(id) ==>
                    self.prs.progress@[id] == g0.prs.progress@[id],
        {
            let id = ids[k];
            proof { assert(ids@.contains(id)); }
            let ghost prs0 = self.prs;
            let pr = self.mut_prs().get_mut(id).unwrap();
            pr.reset(last_index + 1);
            if id == self_id {
                pr.matched = persisted;
                pr.committed_index = committed;
            }
            proof {
                ProgressTracker::lemma_wf_insert(prs0, self.prs, id, self.prs.progress@[id]);
                assert(ids@.take(k as int + 1) =~= ids@.take(k as int).push(id));
                assert(self.prs.progress@ == prs0.progress@.insert(id, self.prs.progress@[id]));
                assert forall|idx: u64| #[trigger] self.prs.progress@.contains_key(idx) && idx != id implies
                    self.prs.progress@[idx] == prs0.progress@[idx] by {}
                assert(ids@.take(k as int + 1)[k as int] == id);
                assert forall|idx: u64| #[trigger] self.prs.progress@.contains_key(idx) && !ids@.take(k as int + 1).contains(idx) implies
                    self.prs.progress@[idx] == g0.prs.progress@[idx] by {
                    assert(idx != id);
                    if ids@.take(k as int).contains(idx) {
                        let j = choose|j: int| 0 <= j < k && ids@.take(k as int)[j] == idx;
                        assert(ids@.take(k as int + 1)[j] == idx);
                    }
                }
                assert forall|j: int| 0 <= j < k + 1 implies {
                    let idj = #[trigger] ids@[j];
                    &&& self.prs.progress@.contains_key(idj)
                    &&& (idj != self_id ==> self.prs.progress@[idj].matched == 0)
                    &&& (idj == self_id ==> self.prs.progress@[idj].matched == persisted)
                    &&& self.prs.progress@[idj].next_idx == last_index + 1
                    &&& self.prs.progress@[idj].pending_request_snapshot == INVALID_INDEX
                    &&& self.prs.progress@[idj].pending_snapshot == 0
                    &&& self.prs.progress@[idj].state == ProgressState::Probe
                } by {
                    if j < k { assert(ids@[j] != id); }
                }
                assert(self.wf());
            }
        }
        proof {
            assert(ids@.take(ids@.len() as int) =~= ids@);
            assert forall|id: u64| #[trigger] self.prs.progress@.contains_key(id) implies
                (id != self.r.id ==> self.prs.progress@[id].matched == 0)
                && (id == self.r.id ==> self.prs.progress@[id].matched == self.r.raft_log.persisted)
                && self.prs.progress@[id].next_idx == self.r.raft_log.spec_last_index() + 1
                && self.prs.progress@[id].pending_snapshot == 0
                && self.prs.progress@[id].pending_request_snapshot == INVALID_INDEX
                && self.prs.progress@[id].state == ProgressState::Probe by {
                assert(ids@.to_set().contains(id));
                let j = choose|j: int| 0 <= j < ids@.len() && ids@[j] == id;
            }
        }
        self.r.state = StateRole::Follower;
        self.r.raft_log.max_apply_unpersisted_log_limit = 0;
    }

    #[verifier::rlimit(60)] // [A10] the returned ConfState's contract (was 40)
    pub fn post_conf_change(&mut self) -> (cs: ConfState)
        requires old(self).inv_sans_promotable(),   // [A9] `promotable` lags the table until it is set below
            // [A9] a (pre-)candidate is still a voter after the change (it applies nothing); [fix F5,
            // F6] a leader need not be: it steps down below (B35 deleted)
            (old(self).r.state == StateRole::Candidate || old(self).r.state == StateRole::PreCandidate)
                ==> old(self).all_voters().contains(old(self).r.id),
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */, self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed,
            // [A10] a follower runs no follow-up: only `promotable` moves
            old(self).r.state == StateRole::Follower ==> self.log@@ == old(self).log@@ && self.prs == old(self).prs
                && self.msgs == old(self).msgs && self.r == (RaftCore { promotable: self.r.promotable, ..old(self).r }),
            // [A10] the ConfState returned is the configuration's (read before any follow-up)
            cs.voters@.to_set() == old(self).prs.conf.voters.incoming_view(),
            cs.voters_outgoing@.to_set() == old(self).prs.conf.voters.outgoing_view(),
            cs.learners@.to_set() == old(self).prs.conf.learners@,
            cs.learners_next@.to_set() == old(self).prs.conf.learners_next@,
            cs.auto_leave == old(self).prs.conf.auto_leave,
    {
        info!(self.logger, "switched to configuration"; "config" => ?self.prs.conf());
        // TODO: instead of creating a conf state, validating conf state inside
        // progress tracker is better.
        let cs = self.prs.conf().to_conf_state();
        let is_voter = self.prs.conf().voters.contains(self.id);
        self.r.promotable = is_voter;
        if !is_voter && self.state == StateRole::Leader {
            // This node is leader and was removed or demoted, step down immediately
            // so that heartbeats stop and remaining voters can elect a new leader.
            // [fix F5, F6] LStepAside at its own term, in a group of its own (raft-rs kept such a
            // leader in office without a progress of its own: it aborted on the next commit or persist)
            let term = self.term;
            self.open_tick_core();
            let ghost s0 = replay(self.log@@);
            // [experiment] the permission before `become_follower` records anything: StepAside, the writes it will record, no message
            let ghost perm = RPerm { label: ActionLabel::StepAside, sends: Seq::<LRaftMessage>::empty(),
                post: LState { role: LServerRole::Follower, votes_granted: Set::<int>::empty(), pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), ..s0 } };
            proof {
                let p0 = *self;
                Self::lemma_bf_sets(&p0, term, perm, s0, no_sets());
                lemma_no_sets(Self::bf_state(s0, &p0, term));
                assert(Self::bf_state(s0, &p0, term) == perm.post);
                assert(LStepAside(s0, perm.post, self.c@, perm.sends));
                assert(perm.sends.take(0) =~= perm.sends);
                self.log.borrow_mut().certify_with(perm, Self::bf_sets(&p0, term, no_sets()));
                let p1 = *self;
                assert(Self::bf_sets(&p1, term, no_sets()) == Self::bf_sets(&p0, term, no_sets()));
                Self::lemma_bf_sets(&p1, term, perm, s0, no_sets());
            }
            self.become_follower(term, INVALID_ID);
            proof {
                self.lemma_seg_dsts_ok_no_sends(ActionLabel::StepAside);
            }
            self.close_seg_done(Ghost(perm));
            proof { assert(self.inv()); }
            return cs;
        }
        proof { assert(self.inv()); }

        // The remaining steps only make sense if this node is the leader and there
        // are other nodes.
        if self.state != StateRole::Leader || cs.get_voters().len() == 0 { // [port, T3] `cs.voters.is_empty()` through the accessor
            return cs;
        }

        if self.maybe_commit() {
            // If the configuration change means that more entries are committed now,
            // broadcast/append to everyone in the updated config.
            self.bcast_append();
        } else {
            // Otherwise, still probe the newly added replicas; there's no reason to
            // let them wait out a heartbeat interval (or the next incoming proposal).
            let self_id = self.id;
            let ghost pre_probe = *self;
            // [port, T3] `iter_mut().filter(..).for_each(..)` as a key-snapshot loop with `get_mut`
            let ids = crate::ports::raftrs::shims::keys_of(&self.prs.progress);
            for k in 0..ids.len()
                invariant
                    self.inv(),
                    self.r == pre_probe.r,
                    self.r.state == StateRole::Leader,
                    self_id == self.r.id,
                    self.prs.progress@.dom() == pre_probe.prs.progress@.dom(),
                    self.prs.conf == pre_probe.prs.conf,
                    Self::same_ghost(&pre_probe, self),
                    replay(self.log@@) == replay(pre_probe.log@@),
                    ids@.to_set() == pre_probe.prs.progress@.dom(),
                    log_grows(pre_probe.log@@, self.log@@), // [A19]
                    crate::ports::raftrs::surface::bindings::no_recvs(pre_probe.log@@, self.log@@),
            {
                let id = ids[k];
                if id != self_id {
                    proof { assert(ids@.contains(id)); assert(self.prs.progress@.contains_key(id)); }
                    let ghost prs0 = self.prs;
                    let ghost pre = *self;
                    let pr = self.prs.get_mut(id).unwrap();
                    let ghost n0 = self.msgs@.len();
                    let ghost base = replay(self.log@@).log; // (`self.base()`, spelled on the field: `pr` borrows `self.prs`)
                    self.r.maybe_send_append(id, pr, false, &mut self.msgs, Ghost(base));
                    proof {
                        ProgressTracker::lemma_wf_insert(prs0, self.prs, id, self.prs.progress@[id]);
                        Self::lemma_after_send(&pre, self, id);
                        assert(self.inv_but_wire());
                        assert forall|i: int| pre.msgs@.len() <= i < self.msgs@.len() implies self.leader_send_ok(#[trigger] self.msgs@[i]) by {
                            assert(self.msgs@[i] == self.msgs@.last());
                            assert(self.r.append_send_ok(self.msgs@[i], id) || self.r.snapshot_send_ok(self.msgs@[i], id, self.base()));
                        }
                    }
                    self.ghost_emit(Ghost(pre));
                }
            }
        }

        // The quorum size is now smaller, consider to response some read requests.
        // If there is only one peer, all pending read requests must be responded.
        if let Some(ctx) = self.read_only.last_pending_request_ctx() {
            self.settle_reads(ctx);
        }

        if let Some(e) = self.lead_transferee {
            if !self.prs.conf().voters.contains(e) {
                self.abort_leader_transfer();
            }
        }
        proof { assert(self.inv()); }
        cs
    }

    /// [A9] The read-queue re-check after a change at a leader (raft-rs
    /// `post_conf_change`'s tail; [port, T3] `is_some_and` as a match, the
    /// borrow of `prs` taken after the acknowledgement), and [port, T3] the
    /// single server's immediate answer to a read it just queued. The leader's
    /// own acknowledgement is already counted (`reads_ok`), so counting it
    /// again changes nothing the model sees; the quorum check under the
    /// current configuration then answers the reads (LReadAnswer) or not.
    fn settle_reads(&mut self, ctx: Vec<u8>)
        requires
            old(self).inv(), old(self).r.state == StateRole::Leader,
            old(self).r.read_only.option == ReadOnlyOption::Safe,
            old(self).r.read_only.has_ctx(ctx@),
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */, self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r == (RaftCore { read_only: self.r.read_only, read_states: self.r.read_states, ..old(self).r }),
    {
        let ghost pre = *self;
        let ghost u = self.universe();
        let ghost cv = ctx_view(ctx@);
        let ghost k = pre.r.read_only.pos_of(ctx@);
        let acked = self.r.read_only.recv_ack(self.id, ctx.as_slice());
        proof {
            pre.lemma_reads_view_pos(ctx@);
            self.lemma_reads_view_after_ack(&pre, self.r.id, ctx@);
            // the leader's own acknowledgement was there already: the view is unchanged
            assert(pre.r.read_only.status_at(k).acks@.contains(pre.r.id));
            assert(pre.reads_view()[k].acks.contains(rank(u, pre.r.id)));
            assert(self.reads_view() =~= pre.reads_view()) by {
                assert forall|i: int| #![auto] 0 <= i < self.reads_view().len() implies self.reads_view()[i] == pre.reads_view()[i] by {
                    if pre.reads_view()[i].ctx == cv {
                        assert(pre.reads_view()[i].acks.insert(rank(u, pre.r.id)) =~= pre.reads_view()[i].acks);
                    }
                }
            }
            assert(self.state_view() == pre.state_view());
            assert(self.wf());
            // the queue's statuses are as they were (the re-acknowledgement changed no set)
            assert forall|i: int| 0 <= i < self.r.read_only.len() implies {
                let st = #[trigger] self.r.read_only.status_at(i);
                &&& (st.req.from == INVALID_ID || self.universe().contains(st.req.from))
                &&& st.acks@.subset_of(self.universe())
                &&& st.acks@.contains(self.r.id)
                &&& self.r.read_only.ctx_at(i).len() > 0
            } by {
                let st0 = pre.r.read_only.status_at(i);
                if i == k {
                    assert(self.r.read_only.status_at(k).acks@ == st0.acks@.insert(pre.r.id));
                    assert(st0.acks@.insert(pre.r.id) =~= st0.acks@);
                } else {
                    assert(self.r.read_only.status_at(i) == st0);
                }
            }
            assert(self.reads_ok());
            assert(self.gate_base());
            assert(self.gate());
            assert(self.coupled());
            assert(self.role_inv());
            assert(self.wire_ok());
            assert(self.inv());
        }
        let quorum = match acked {
            Some(acks) => {
                let q = self.prs.has_quorum(&acks);
                proof { self.lemma_quorum_on_view(&pre, acks@, ctx@, q); }
                q
            }
            None => false,
        };
        if quorum {
            self.answer_reads(ctx.as_slice());
        }
    }

    /// Check if there is any pending confchange.
    ///
    /// This method can be false positive.
    #[inline]
    pub fn has_pending_conf(&self) -> (r: bool)
        ensures r == (self.r.pending_conf_index > self.r.raft_log.applied), // [A9]
    {
        self.pending_conf_index > self.raft_log.applied
    }

    /// Specifies if the commit should be broadcast.
    pub fn should_bcast_commit(&self) -> bool {
        !self.skip_bcast_commit || self.has_pending_conf()
    }

    /// Indicates whether state machine can be promoted to leader,
    /// which is true when it's a voter and its own id is in progress list.
    pub fn promotable(&self) -> bool {
        self.promotable
    }

    #[doc(hidden)]
    // [A9] Verified: closes `LApplyConfChange` (Tick, Set Config, Set ConfIndex,
    // [Set MatchIndex], Close) and runs raft-rs's follow-ups (`post_conf_change`).
    // [A13] The change arithmetic (`Changer::simple`) is verified since the Changer fold
    // (`simple_gated`, ledger); the joint paths are outside the gate (`apply_pre`).
    // [port, T3] the `Changer` methods are reached through the gated wrappers
    // (a `Changer` borrows the tracker across the match).
    #[verifier::rlimit(80)]
    #[verifier::spinoff_prover] // [fix F10] (B45) the Readies' term-and-vote clause of `inv` tipped it over its limit
    pub fn apply_conf_change(&mut self, cc: &ConfChangeV2) -> (r: Result<ConfState>)
        requires old(self).inv(), old(self).apply_pre(*cc),
        ensures log_grows(old(self).log@@, self.log@@), crate::ports::raftrs::surface::bindings::no_recvs(old(self).log@@, self.log@@), self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */, self.inv(), (self.c == old(self).c && self.universe == old(self).universe),
            self.r.raft_log.applied == old(self).r.raft_log.applied, self.r.raft_log.committed >= old(self).r.raft_log.committed,
            // [A9-2] accepted exactly when the spec's change applies; a refused entry is raft-rs's
            // error, the configuration untouched and the entry counted as applied
            r is Ok <==> change_applies(old(self).config_view(), old(self).outgoing_view(),
                gated_cc_view(old(self).universe(), cc_v2_view(*cc))),
    {
        let ghost u = self.universe();
        let ghost s0 = replay(self.log@@);
        let ghost v = cc_v2_view(*cc);
        let ghost change = gated_cc_view(u, v);
        let ghost i = choose|i: int| #[trigger] conf_entry_at(s0, i) && self.conf_g() < i <= self.r.raft_log.committed
            && no_conf_entry_in(s0, self.conf_g(), i - 1) && s0.log[i - 1].change == change;
        let ghost voters0 = self.voters();
        let ghost out0 = self.prs.conf.voters.outgoing_view();
        let ghost l0 = self.prs.conf.learners@;
        let ghost ln0 = self.prs.conf.learners_next@;
        let ghost dom0 = self.prs.progress@.dom();
        let ghost pre = *self;
        proof {
            lemma_gated_shapes_exclusive(v);
            assert(s0.config == pre.config_view() && s0.outgoing == pre.outgoing_view());
            assert(s0.conf_index == pre.conf_g() && s0.commit_index == pre.r.raft_log.committed as int);
            assert(s0.match_index == pre.match_g() && s0.log == pre.log_view());
            pre.lemma_stable_iff();
            assert(pre.r.raft_log.applied < i) by {
                if i <= pre.r.raft_log.applied { assert(s0.log[i - 1].change is NoChange); }
            }
            // [A9] a (pre-)candidate applies nothing: no committed configuration entry waits (`gate_role`)
            if self.r.state == StateRole::Candidate || self.r.state == StateRole::PreCandidate {
                assert(log_conf_free(pre.log_view(), pre.conf_g(), pre.r.raft_log.committed as int));
                assert(s0.log[i - 1].change is NoChange);
                assert(false);
            }
            if pre.conf_g() == 0 {
                assert(pre.voters() == u);
                assert(s0.config == idx_view(u, u));
                pre.lemma_outgoing_view_empty();
                assert(stable(s0.outgoing));
            }
            assert(dom0 == voters0.union(out0).union(l0));
        }
        self.open_tick();
        proof { assert(s0 == seg_state(self.log@@)); }
        // [port, T3] the `?` on the changer's answer as a match: a refused entry is the spec's
        // no-op apply, recorded (as applied) before raft-rs's error is returned
        let res = if cc.leave_joint() {
            leave_joint_gated(&self.prs)
        } else if let Some(auto_leave) = cc.enter_joint() {
            enter_joint_gated(&self.prs, auto_leave, cc.get_changes())
        } else {
            simple_gated(&self.prs, cc.get_changes())
        };
        proof {
            // [A9-2] the changer accepts the entry exactly when the spec's change applies
            let cv = pre.config_view();
            let ov = pre.outgoing_view();
            assert(voters0.subset_of(u) && out0.subset_of(u));
            crate::ports::raftrs::coupling::lemma_idx_view_empty_iff(u, voters0);
            assert(voters0 != Set::<u64>::empty()) by { if voters0 == Set::<u64>::empty() { assert(voters0.len() == 0); } }
            if leave_shape(v) {
                assert(change == LConfChange::LeaveJoint);
            } else if simple_shape(v) {
                let id = v.changes[0].node_id;
                assert(u.contains(id));
                if v.changes[0].change_type == ConfChangeType::AddNode {
                    assert(change == LConfChange::AddVoter { node: rank(u, id) });
                } else {
                    assert(change == LConfChange::RemoveVoter { node: rank(u, id) });
                    lemma_idx_view_remove(u, voters0, id);
                    crate::ports::raftrs::coupling::lemma_idx_view_empty_iff(u, voters0.remove(id));
                }
            } else {
                let a = adds_of(v.changes);
                let rm = removes_of(v.changes);
                lemma_ids_of_in(u, v.changes);
                lemma_adds_removes_disjoint(v.changes);
                assert(change == LConfChange::EnterJoint { adds: idx_view(u, a), removes: idx_view(u, rm) });
                crate::ports::raftrs::coupling::lemma_idx_view_disjoint(u, a, rm);
                crate::ports::raftrs::coupling::lemma_idx_view_difference(u, voters0, rm);
                crate::ports::raftrs::coupling::lemma_idx_view_union(u, voters0.difference(rm), a);
                crate::ports::raftrs::coupling::lemma_idx_view_empty_iff(u, voters0.difference(rm).union(a));
            }
            assert((res is Ok) == change_applies(cv, ov, change));
        }
        let (cfg, changes) = match res {
            Ok(x) => x,
            Err(e) => {
                // [experiment] the permission before the write is recorded: ApplyConfChange (refused), its one write, no message
                let ghost eperm = RPerm { label: ActionLabel::ApplyConfChange { conf_index: i },
                    post: app(s0, true, LogField::ConfIndex, LogValue::VInt(i)), sends: Seq::<LRaftMessage>::empty() };
                proof {
                    let s1 = eperm.post;
                    assert(s1 == (LState { config: config_after(s0.config, s0.outgoing, s0.log[i - 1].change),
                        outgoing: outgoing_after(s0.config, s0.outgoing, s0.log[i - 1].change), conf_index: i,
                        match_index: s1.match_index, ..s0 }));
                    assert(match_shrunk(s1.match_index, s0.match_index));
                    assert(LApplyConfChange(s0, s1, self.c@, i, eperm.sends));
                    lemma_pre(eperm, s0, true, LogField::ConfIndex, LogValue::VInt(i), no_sets());
                    lemma_no_sets(eperm.post);
                    assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
                    assert(eperm.sends.take(0) =~= eperm.sends);
                    self.log.borrow_mut().certify_with(eperm, wr(true, LogField::ConfIndex, LogValue::VInt(i), no_sets()));
                }
                self.ghost_set(Ghost(LogField::ConfIndex), Ghost(LogValue::VInt(i)));
                proof {
                    let s1 = replay(self.log@@);
                    assert(self.state_view() == s1);
                    self.lemma_seg_dsts_ok_no_sends(ActionLabel::ApplyConfChange { conf_index: i });
                    assert(log_conf_free(self.log_view(), i, self.conf_applied_floor())) by {
                        // [A10] the entry sits above the floor: everything up to the floor was applied
                        if i <= self.conf_applied_floor() { assert(s0.log[i - 1].change is NoChange); }
                    };
                    assert(self.gate_base());
                    assert(self.gate_role());
                    assert(self.inv_mid());
                }
                self.close_seg_done(Ghost(eperm));
                return Err(e);
            }
        };
        let li = self.raft_log.last_index();
        proof { assert(li >= 1); }
        let ghost prs0 = self.prs;
        self.prs.apply_conf(cfg, changes, li);
        let ghost voters1 = self.voters();
        let ghost out1 = self.prs.conf.voters.outgoing_view();
        let ghost l1 = self.prs.conf.learners@;
        let ghost ln1 = self.prs.conf.learners_next@;
        let ghost dom1 = self.prs.progress@.dom();
        // the configuration view follows the change; the progress table follows the change log
        proof {
            lemma_applied_changes_shape(prs0.progress@, self.prs.progress@, changes@, li);
            lemma_last_map_change_in(changes@);
            assert(change_applies(s0.config, s0.outgoing, change));
            if leave_shape(v) {
                // [A9-2] the incoming half stays, the staged learners become learners, the rest
                // of the outgoing half goes with its progress
                assert(voters1 == voters0 && out1 == Set::<u64>::empty() && l1 == l0.union(ln0) && ln1 == Set::<u64>::empty());
                self.lemma_outgoing_view_empty();
                assert(self.config_view() == config_after(s0.config, s0.outgoing, change));
                assert(self.outgoing_view() =~= outgoing_after(s0.config, s0.outgoing, change));
                assert forall|id: u64| #[trigger] dom1.contains(id) <==> (voters1.contains(id) || l1.contains(id)) by {
                    match last_map_change(changes@, id) {
                        Some(MapChangeType::Remove) => {
                            let k = choose|k: int| 0 <= k < changes@.len() && (#[trigger] changes@[k]).0 == id && Some(changes@[k].1) == last_map_change(changes@, id);
                            assert(!voters0.contains(id) && !l1.contains(id));
                        }
                        Some(MapChangeType::Add) => {
                            let k = choose|k: int| 0 <= k < changes@.len() && (#[trigger] changes@[k]).0 == id && Some(changes@[k].1) == last_map_change(changes@, id);
                            assert(false);
                        }
                        None => {
                            if out0.contains(id) && !voters0.contains(id) && !l1.contains(id) { assert(false); }
                            assert(dom0.contains(id) <==> (voters0.contains(id) || out0.contains(id) || l0.contains(id)));
                        }
                    }
                }
                assert(dom1 =~= self.prs.tracked_ids());
                assert(l1.disjoint(voters1) && l1.disjoint(out1));
                assert(ln1.subset_of(out1) && ln1.disjoint(voters1) && ln1.disjoint(l1));
            } else if simple_shape(v) {
                let id = v.changes[0].node_id;
                let ty = v.changes[0].change_type;
                assert(out0 == Set::<u64>::empty() && out1 == Set::<u64>::empty() && ln1 == Set::<u64>::empty());
                assert(dom0 =~= voters0.union(l0));
                self.lemma_outgoing_view_empty();
                if ty == ConfChangeType::AddNode {
                    assert(voters1 == voters0.insert(id));
                    lemma_idx_view_insert(u, voters0, id);
                } else if ty == ConfChangeType::RemoveNode || !l0.contains(id) {
                    assert(voters1 == voters0.remove(id));
                    lemma_idx_view_remove(u, voters0, id);
                } else {
                    // a learner made a learner again: nothing moves (and it is no voter)
                    assert(voters1 == voters0 && !voters0.contains(id));
                    assert(voters0.remove(id) =~= voters0);
                    lemma_idx_view_remove(u, voters0, id);
                }
                assert(self.config_view() == config_after(s0.config, s0.outgoing, change));
                assert(self.outgoing_view() =~= outgoing_after(s0.config, s0.outgoing, change));
                // the table: one change of the log at most, of this node
                assert forall|id2: u64| #[trigger] dom1.contains(id2) <==> (voters1.contains(id2) || l1.contains(id2)) by {
                    if changes@.len() == 0 {
                        assert(last_map_change(changes@, id2) is None);
                    } else {
                        assert(changes@.len() == 1);
                        assert(changes@.skip(1).len() == 0);
                        assert(last_map_change(changes@, id2) == (if changes@[0].0 == id2 { Some(changes@[0].1) } else { None }));
                    }
                }
                assert(dom1 =~= self.prs.tracked_ids());
                assert(l1.disjoint(voters1) && l1.disjoint(out1));
                assert(ln1.subset_of(out1) && ln1.disjoint(voters1) && ln1.disjoint(l1));
            } else {
                // [A9-2] the old voters become the outgoing half; the incoming one is the old
                // voters less the removed and demoted nodes plus the added ones; the learners
                // follow each node's last change; a fresh node gets a progress, an old learner
                // removed loses its own, an old voter keeps its own
                let cs = v.changes;
                let a = adds_of(cs);
                let rm = removes_of(cs);
                let lc = learners_of(cs);
                lemma_ids_of_in(u, cs);
                lemma_adds_removes_disjoint(cs);
                assert(out0 == Set::<u64>::empty() && ln0 == Set::<u64>::empty());
                assert(dom0 =~= voters0.union(l0));
                assert(voters1 == voters0.difference(rm).union(a) && out1 == voters0);
                assert(l1 == l0.filter(|id: u64| last_change(cs, id) != Some(ConfChangeType::AddNode)
                        && last_change(cs, id) != Some(ConfChangeType::RemoveNode)).union(lc.difference(voters0)));
                assert(ln1 == lc.intersect(voters0));
                crate::ports::raftrs::coupling::lemma_idx_view_difference(u, voters0, rm);
                crate::ports::raftrs::coupling::lemma_idx_view_union(u, voters0.difference(rm), a);
                assert(self.config_view() == config_after(s0.config, s0.outgoing, change));
                assert(self.outgoing_view() == outgoing_after(s0.config, s0.outgoing, change));
                assert forall|id: u64| #[trigger] dom1.contains(id) <==> (voters1.contains(id) || out1.contains(id) || l1.contains(id)) by {
                    lemma_last_change_in(cs, id);
                    if voters0.contains(id) {
                        assert(last_map_change(changes@, id) is None);
                    } else if l0.contains(id) {
                        if last_change(cs, id) == Some(ConfChangeType::RemoveNode) {
                            assert(last_map_change(changes@, id) == Some(MapChangeType::Remove));
                            assert(rm.contains(id) && !a.contains(id) && !lc.contains(id));
                        } else {
                            // [A13 F1] kept (None) or, removed and re-added in the batch, fresh (Add)
                            assert(last_map_change(changes@, id) != Some(MapChangeType::Remove));
                            match last_change(cs, id) {
                                Some(ConfChangeType::AddNode) => { assert(a.contains(id)); }
                                Some(ConfChangeType::AddLearnerNode) => { assert(lc.contains(id)); }
                                _ => {}
                            }
                        }
                    } else {
                        // a node without a progress: present exactly when its last change adds it
                        match last_change(cs, id) {
                            Some(ConfChangeType::AddNode) => { assert(a.contains(id)); assert(last_map_change(changes@, id) == Some(MapChangeType::Add)); }
                            Some(ConfChangeType::AddLearnerNode) => { assert(lc.contains(id)); assert(last_map_change(changes@, id) == Some(MapChangeType::Add)); }
                            _ => {
                                assert(!a.contains(id) && !lc.contains(id));
                                assert(last_map_change(changes@, id) != Some(MapChangeType::Add));
                            }
                        }
                    }
                }
                assert(dom1 =~= self.prs.tracked_ids());
                assert(l1.disjoint(voters1)) by {
                    assert forall|id: u64| #[trigger] l1.contains(id) implies !voters1.contains(id) by {
                        lemma_last_change_in(cs, id);
                        if l0.contains(id) { assert(!a.contains(id) && !voters0.contains(id)); }
                        else { assert(lc.contains(id) && !voters0.contains(id)); assert(rm.contains(id)); }
                    }
                }
                assert(l1.disjoint(out1));
                assert(ln1.subset_of(out1));
                assert(ln1.disjoint(voters1)) by {
                    assert forall|id: u64| #[trigger] ln1.contains(id) implies !voters1.contains(id) by {
                        lemma_last_change_in(cs, id);
                        assert(lc.contains(id)); assert(rm.contains(id)); assert(!a.contains(id));
                    }
                }
                assert(ln1.disjoint(l1));
                assert(out1 != Set::<u64>::empty());
            }
            assert(dom1 == self.prs.tracked_ids());
            assert(self.prs.conf_shape_ok());
            assert(voters1.subset_of(u) && out1.subset_of(u) && l1.subset_of(u));
            assert(self.all_voters().subset_of(u));
            assert(dom1.subset_of(u));
        }
        // the leader's replication table (V2) only shrinks under a change (`match_shrunk`): a
        // node the log leaves alone keeps its entry, a fresh one is at 0, a removed one is gone
        let ghost m_new = if self.r.state == StateRole::Leader { self.match_view() } else { pre.match_g() };
        // [experiment] the permission before anything is recorded: ApplyConfChange, its writes (the fourth when the
        // replication table changes), no message
        let ghost c1 = LogValue::VIntSet(self.config_view());
        let ghost c2 = LogValue::VIntSet(self.outgoing_view());
        let ghost c3 = LogValue::VInt(i);
        let ghost c4 = LogValue::VU64Map(m_new);
        let ghost mch = m_new != pre.match_g();
        let ghost cperm = RPerm { label: ActionLabel::ApplyConfChange { conf_index: i }, sends: Seq::<LRaftMessage>::empty(),
            post: app(app(app(app(s0, true, LogField::Config, c1), true, LogField::Outgoing, c2), true, LogField::ConfIndex, c3), mch, LogField::MatchIndex, c4) };
        proof {
            let t1 = app(s0, true, LogField::Config, c1);
            let t2 = app(t1, true, LogField::Outgoing, c2);
            let t3 = app(t2, true, LogField::ConfIndex, c3);
            let w4 = wr(mch, LogField::MatchIndex, c4, no_sets());
            let w3 = wr(true, LogField::ConfIndex, c3, w4);
            let w2 = wr(true, LogField::Outgoing, c2, w3);
            lemma_pre(cperm, t3, mch, LogField::MatchIndex, c4, no_sets());
            lemma_pre(cperm, t2, true, LogField::ConfIndex, c3, w4);
            lemma_pre(cperm, t1, true, LogField::Outgoing, c2, w3);
            lemma_pre(cperm, s0, true, LogField::Config, c1, w2);
            lemma_no_sets(cperm.post);
            let s1 = cperm.post;
            // the action
            assert(s1 == (LState { config: config_after(s0.config, s0.outgoing, s0.log[i - 1].change),
                outgoing: outgoing_after(s0.config, s0.outgoing, s0.log[i - 1].change), conf_index: i,
                match_index: s1.match_index, ..s0 }));
            if self.r.state == StateRole::Leader {
                assert(pre.match_g() == pre.match_view());
                Self::lemma_match_view_shrunk_by_changes(&pre, self, changes@, li);
            }
            assert(match_shrunk(s1.match_index, s0.match_index));
            assert(LApplyConfChange(s0, s1, self.c@, i, cperm.sends));
            assert(seg_sends(self.log@@) =~= Seq::<LRaftMessage>::empty());
            assert(cperm.sends.take(0) =~= cperm.sends);
            self.log.borrow_mut().certify_with(cperm, wr(true, LogField::Config, c1, w2));
        }
        self.ghost_set(Ghost(LogField::Config), Ghost(LogValue::VIntSet(self.config_view())));
        self.ghost_set(Ghost(LogField::Outgoing), Ghost(LogValue::VIntSet(self.outgoing_view())));   // [A9-2]
        self.ghost_set(Ghost(LogField::ConfIndex), Ghost(LogValue::VInt(i)));
        self.ghost_set_if(Ghost(m_new != pre.match_g()), Ghost(LogField::MatchIndex), Ghost(LogValue::VU64Map(m_new)));
        proof {
            let s1 = replay(self.log@@);
            // the coupling: the view is the replay
            assert(self.state_view() == s1);
            assert(s1 == cperm.post);
            self.lemma_seg_dsts_ok_no_sends(ActionLabel::ApplyConfChange { conf_index: i });
            // the gate: the configuration shape, the progress table, the applied index
            // [A9] the configuration stays non-empty (the changer refuses a change down to no voters)
            assert(voters1.len() > 0) by {
                if voters1.len() == 0 { voters1.lemma_len0_is_empty(); }
                crate::ports::raftrs::coupling::lemma_idx_view_empty_iff(u, voters1);
            }
            // [fix F5, F6] a leader may lose its seat here; `post_conf_change` steps it down
            assert(log_conf_free(self.log_view(), i, self.conf_applied_floor())) by {
                        // [A10] the entry sits above the floor: everything up to the floor was applied
                        if i <= self.conf_applied_floor() { assert(s0.log[i - 1].change is NoChange); }
                    };
            // the progress entries: a kept one is as before, a fresh one asks for no snapshot
            assert forall|id: u64| #[trigger] self.prs.progress@.contains_key(id) implies
                self.prs.progress@[id].pending_request_snapshot == INVALID_INDEX
                && (self.r.state == StateRole::Leader ==> self.prs.progress@[id].matched <= self.r.raft_log.spec_last_index()
                    && self.prs.progress@[id].next_idx <= self.r.raft_log.spec_last_index() + 1
                    && self.prs.progress@[id].pending_snapshot <= self.r.raft_log.spec_last_index()) by {
                match last_map_change(changes@, id) {
                    Some(MapChangeType::Add) => { assert(fresh_progress_ok(self.prs.progress@[id], li)); }
                    Some(MapChangeType::Remove) => { assert(false); }
                    None => { assert(self.prs.progress@[id] == prs0.progress@[id]); }
                }
            }
            assert(self.gate_base());
            assert(self.gate_role());
            assert(self.role_inv());
            assert(self.wire_ok());
            // [A9] `promotable` still reflects the old configuration until `post_conf_change`
            // sets it (a removed or demoted follower is still marked promotable here)
            assert(self.inv_mid_sans_promotable());
        }
        self.close_seg_done(Ghost(cperm));
        Ok(self.post_conf_change())
    }

    /// Returns a read-only reference to the progress set.
    pub fn prs(&self) -> (out: &ProgressTracker)
        ensures *out == self.prs,
    {
        &self.prs
    }

    /// Returns a mutable reference to the progress set.
    /// [port, A2] modelled like vstd's `vec_index_mut`: the reference starts
    /// at the tracker and the node ends up holding whatever the caller left.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    #[verifier::external_body]
    pub fn mut_prs(&mut self) -> (r: &mut ProgressTracker)
        ensures *r == old(self).prs, *final(self) == (Raft { prs: *final(r), ..*old(self) }),
    {
        &mut self.prs
    }

    // TODO: revoke pub when there is a better way to test.
    /// For a given hardstate, load the state into self.
    pub fn load_state(&mut self, hs: &HardState)
        requires old(self).wf(), hs.term < u64::MAX,
            // [0b-0] the `fatal!` below: the stored commit index is inside this log
            old(self).r.raft_log.committed <= hs.commit <= old(self).r.raft_log.spec_last_index(),
        ensures self.wf(),
            // [A11-2] the three fields the hard state carries, nothing else (the constructor's frame)
            *self == (Raft { r: RaftCore { term: hs.term, vote: hs.vote,
                raft_log: RaftLog { committed: hs.commit, ..old(self).r.raft_log }, ..old(self).r }, ..*old(self) }),
    {
        if hs.commit < self.raft_log.committed || hs.commit > self.raft_log.last_index() {
            fatal!(
                self.logger,
                "hs.commit {} is out of range [{}, {}]",
                hs.commit,
                self.raft_log.committed,
                self.raft_log.last_index()
            )
        }
        self.r.raft_log.committed = hs.commit;
        self.r.term = hs.term;
        self.r.vote = hs.vote;
    }

    /// `pass_election_timeout` returns true iff `election_elapsed` is greater
    /// than or equal to the randomized election timeout in
    /// [`election_timeout`, 2 * `election_timeout` - 1].
    pub fn pass_election_timeout(&self) -> bool {
        self.election_elapsed >= self.randomized_election_timeout
    }

    /// Regenerates and stores the election timeout.
    pub fn reset_randomized_election_timeout(&mut self)
        requires old(self).wf(),
        ensures self.wf(), *self == (Raft { r: RaftCore { randomized_election_timeout: self.r.randomized_election_timeout, ..old(self).r }, ..*old(self) }),
    {
        let prev_timeout = self.randomized_election_timeout;
        let timeout =
            crate::ports::raftrs::shims::rand::rng().random_range(self.min_election_timeout..self.max_election_timeout);
        debug!(
            self.logger,
            "reset election timeout {prev_timeout} -> {timeout} at {election_elapsed}",
            prev_timeout = prev_timeout,
            timeout = timeout,
            election_elapsed = self.election_elapsed;
        );
        self.r.randomized_election_timeout = timeout;
    }

    // check_quorum_active returns true if the quorum is active from
    // the view of the local raft state machine. Otherwise, it returns
    // false.
    // check_quorum_active also resets all recent_active to false.
    // check_quorum_active can only called by leader.
    // [A7-4] the activity sweep changes no modeled state (`lemma_inv_after_recent_active`)
    fn check_quorum_active(&mut self) -> (r: bool)
        requires old(self).inv(),
        ensures self.inv(), self.r == old(self).r, self.msgs == old(self).msgs, self.log == old(self).log,
            (self.c == old(self).c && self.universe == old(self).universe), self.prs.conf == old(self).prs.conf, self.prs.progress@.dom() == old(self).prs.progress@.dom(),
    {
        let ghost pre = *self;
        let self_id = self.id;
        let r = self.mut_prs().quorum_recently_active(self_id);
        proof { Self::lemma_inv_after_recent_active(&pre, self); }
        r
    }

    /// Issues a message to timeout immediately.
    // [A7-4] a zero-semantics wire message (E1): the queue grows, nothing else moves
    pub fn send_timeout_now(&mut self, to: u64)
        requires old(self).inv(),
        ensures self.inv(), self.r == old(self).r, self.log == old(self).log, (self.c == old(self).c && self.universe == old(self).universe),
            self.prs == old(self).prs, Self::same_ghost(old(self), self),
    {
        let ghost pre = *self;
        let msg = new_message(to, MessageType::MsgTimeoutNow, None);
        self.r.send(msg, &mut self.msgs);
        proof { self.lemma_wire_ok_unmodeled(pre, self.msgs@.last()); }
    }

    /// Stops the transfer of a leader.
    pub fn abort_leader_transfer(&mut self)
        requires old(self).wf(),
        ensures self.wf(), *self == (Raft { r: RaftCore { lead_transferee: None, ..old(self).r }, ..*old(self) }),
    {
        self.r.lead_transferee = None;
    }

    #[verifier::external_body] // [A2 R1] body not yet verified
    fn send_request_snapshot(&mut self)
        requires old(self).wf(),
        ensures self.wf(),
    {
        let mut m = Message::default();
        m.set_msg_type(MessageType::MsgAppendResponse);
        m.index = self.raft_log.committed;
        m.reject = true;
        m.reject_hint = self.raft_log.last_index();
        m.to = self.leader_id;
        m.request_snapshot = self.pending_request_snapshot;
        m.log_term = self.raft_log.term(m.reject_hint).unwrap();
        self.r.send(m, &mut self.msgs);
    }

    // [A8] A local read becomes a ReadState (a host output the model does not
    // see); a forwarded one is answered to the follower that forwarded it.
    fn handle_ready_read_index(&mut self, mut req: Message, index: u64) -> (r: Option<Message>)
        requires old(self).wf(), req.entries@.len() > 0,
        ensures self.wf(),
            *self == (Raft { r: RaftCore { read_states: self.r.read_states, ..old(self).r }, ..*old(self) }),
            (r is None) == (req.from == INVALID_ID || req.from == old(self).r.id),
            // [A13 F2] a local read's output: this read index, the request's context
            r is None ==> self.r.read_states@ == old(self).r.read_states@.push(ReadState { index, request_ctx: self.r.read_states@.last().request_ctx })
                && self.r.read_states@.last().request_ctx@ == req.entries@[0].data@,
            r is Some ==> self.r.read_states == old(self).r.read_states,
            // [0b-0] the response is a term-less `MsgReadIndexResp` (what `send` accepts)
            r is Some ==> r.unwrap() == (Message {
                msg_type: MessageType::MsgReadIndexResp, to: req.from, index: index, entries: req.entries,
                ..r.unwrap()
            }) && r.unwrap().term == 0 && r.unwrap().from == INVALID_ID,
    {
        if req.from == INVALID_ID || req.from == self.id {
            let mut ents = req.take_entries(); // [port, T3] the temporary is bound to a local
            let data = ents[0].take_data();
            let rs = ReadState {
                index,
                request_ctx: crate::ports::raftrs::shims::slice_to_vec(data.as_slice()), // [port, T3] `.to_vec()`
            };
            self.r.read_states.push(rs);
            return None;
        }
        let mut to_send = Message::default();
        to_send.set_msg_type(MessageType::MsgReadIndexResp);
        to_send.to = req.from;
        to_send.index = index;
        to_send.set_entries(req.take_entries());
        Some(to_send)
    }

    /// Reduce size of 'ents' from uncommitted size.
    pub fn reduce_uncommitted_size(&mut self, ents: &[Entry])
        requires old(self).wf(),
        ensures self.wf(), *self == (Raft { r: RaftCore { uncommitted_state: self.r.uncommitted_state, ..old(self).r }, ..*old(self) }),
    {
        // fast path for non-leader endpoint
        if self.state != StateRole::Leader {
            return;
        }

        if !self.r.uncommitted_state.maybe_reduce_uncommitted_size(ents) {
            // this will make self.uncommitted size not accurate.
            // but in most situation, this behaviour will not cause big problem
            warn!(
                self.r.logger,
                "try to reduce uncommitted size less than 0, first index of pending ents is {}",
                ents[0].get_index()
            );
        }
    }

    /// Increase size of 'ents' to uncommitted size. Return true when size limit
    /// is satisfied. Otherwise return false and uncommitted size remains unchanged.
    /// For raft with no limit(or non-leader raft), it always return true.
    #[inline]
    pub fn maybe_increase_uncommitted_size(&mut self, ents: &[Entry]) -> (r: bool)
        requires old(self).wf(),
        ensures self.wf(), *self == (Raft { r: RaftCore { uncommitted_state: self.r.uncommitted_state, ..old(self).r }, ..*old(self) }),
            (forall|i: int| 0 <= i < ents@.len() ==> #[trigger] ents@[i].data@.len() == 0) ==> r, // [0b-0]
    {
        self.r.uncommitted_state.maybe_increase_uncommitted_size(ents)
    }

    /// Return current uncommitted size recorded by uncommitted_state.
    #[inline]
    pub fn uncommitted_size(&self) -> usize {
        self.uncommitted_state.uncommitted_size
    }

    /// A Raft leader allocates a vector with capacity `max_inflight_msgs` for every peer.
    /// It takes a lot of memory if there are too many Raft groups. `maybe_free_inflight_buffers`
    /// is used to free memory if necessary.
    // [A9+] verified: only the in-flight buffers change, so every invariant is kept
    pub fn maybe_free_inflight_buffers(&mut self)
        requires old(self).inv(),
        ensures self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */, self.inv(), Self::ins_only(old(self), self),
    {
        // [port, T3] `iter_mut()` as a key-snapshot loop with `get_mut` (mutable iteration has no vstd model)
        let ids = crate::ports::raftrs::shims::keys_of(&self.prs.progress);
        for k in 0..ids.len()
            invariant
                self.inv(), Self::ins_only(old(self), self),
        {
            let id = ids[k];
            let ghost pre = *self;
            if let Some(pr) = self.prs.get_mut(id) { // [port, T3] the tracker field, as in `bcast_append`
                pr.ins.maybe_free_buffer();
            }
            proof {
                if pre.prs.progress@.contains_key(id) { Self::lemma_ins_only(&pre, self, id); }
                Self::lemma_ins_only_trans(old(self), &pre, self);
            }
        }
    }

    /// To adjust `max_inflight_msgs` for the specified peer.
    /// Set to `0` will disable the progress.
    // [A9+] verified: only one in-flight buffer changes, so every invariant is kept
    pub fn adjust_max_inflight_msgs(&mut self, target: u64, cap: usize)
        requires old(self).inv(), cap <= usize::MAX / 2, // (what `Inflights::set_cap` asks)
        ensures self.r.raft_log.unstable.snapshot == old(self).r.raft_log.unstable.snapshot /* [A10] */, self.inv(), Self::ins_only(old(self), self),
    {
        let ghost pre = *self;
        if let Some(pr) = self.prs.get_mut(target) { // [port, T3] the tracker field, as in `bcast_append`
            pr.ins.set_cap(cap);
        }
        proof {
            if pre.prs.progress@.contains_key(target) { Self::lemma_ins_only(&pre, self, target); }
            else { Self::lemma_ins_only_refl(self); }
        }
    }
}
} // verus!


//! [O4] The state view `α`, the shadow log's agreement with the log ids, the invariant, and the base
//! case (coupling.md §2, §3).

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::LLoadConfig;
use crate::protocol::RaftOR::ghost_log::{
    Entry, LogField, LogValue, ActionLabel, replay, init_state, fully_closed, seg_state, seg_sends,
    last_boundary, seg_dsts_ok, lemma_empty_log_refines, lemma_routed_empty, lemma_no_send_entries,
};
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::gstate::{GhostState, recorded, lemma_recorded_prefix, last_term};
use crate::ports::openraft::engine::EngineOutput;
use crate::ports::openraft::engine::{Command, Condition, Respond};
use crate::ports::openraft::raft::message::{VoteRequest, VoteResponse};
use crate::ports::openraft::type_config::alias::{LogIdOf, VoteOf};
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::engine::Engine;
use crate::ports::openraft::engine::LogIdList;
use crate::ports::openraft::proposer::{LeaderState, CandidateState};
use crate::ports::openraft::quorum_set::VecProgressEntry;
use crate::ports::openraft::vote::RaftCommittedLeaderId;
use crate::ports::openraft::log_id::LogId;

verus! {

broadcast use crate::protocol::ghost_log_exec::group_grows; // [OCH-5] the storage record's growth through the output frame

// ---------------------------------------------------------------
// The log ids at an index (O3 left `at_spec` open)
// ---------------------------------------------------------------

impl<CLID: RaftCommittedLeaderId> LogIdList<CLID> {
    /// The last index the list holds (0 when it holds none: index 0 is the initialization entry, outside
    /// the view).
    pub open spec fn last_index_view(&self) -> int {
        match self.last_spec() { Some(l) => l.index as int, None => 0 }
    }

    /// The index is held: not purged below the purged id (the purged id itself is known).
    pub open spec fn holds_index(&self, i: int) -> bool {
        &&& 1 <= i <= self.last_index_view()
        &&& match self.purged { Some(p) => p.index as int <= i, None => true }
    }

    /// The leader id of the entry at a held index: the purged id's at the purged index, else the leader of the key
    /// covering it (`leader_in`).
    pub open spec fn leader_at(&self, i: int) -> CLID {
        match self.purged {
            Some(p) if p.index as int == i => p.leader_id,
            _ => leader_in(self.key_log_ids@, i),
        }
    }
}

impl<CLID: RaftCommittedLeaderId> LogIdList<CLID> {
    /// [O4-4] The log id at index `i`, as the list states it (`ref_at`): the purged id at its index, the leader of the key
    /// covering `i` within `(purged, last]`, nothing elsewhere.
    pub open spec fn at_view(&self, i: int) -> Option<LogId<CLID>> {
        match self.purged {
            Some(p) if p.index as int == i => Some(p),
            _ => if self.key_log_ids.len() > 0
                    && (match self.purged { Some(p) => (p.index as int) < i, None => 0 <= i })
                    && i <= self.last_index_view() {
                Some(LogId { leader_id: leader_in(self.key_log_ids@, i), index: i as u64 })
            } else { None },
        }
    }
}

/// [O4-4] Adjacent ascent is ascent.
pub proof fn lemma_seq_ascend<CLID: RaftCommittedLeaderId>(keys: Seq<LogId<CLID>>, a: int, b: int)
    requires
        forall|x: int, y: int| #![trigger keys[x], keys[y]] 0 <= x < keys.len() - 1 && y == x + 1 ==> keys[x].index < keys[y].index,
        0 <= a < b < keys.len(),
    ensures keys[a].index < keys[b].index,
    decreases b - a,
{
    let c = b - 1;
    assert(keys[c].index < keys[b].index);
    if a < c { lemma_seq_ascend(keys, a, c); }
}

/// [O4-4] With the keys' indices ascending, the key covering `i` is the first one at or above it.
pub proof fn lemma_leader_in_search<CLID: RaftCommittedLeaderId>(keys: Seq<LogId<CLID>>, idx: int, i: int)
    requires
        forall|a: int, b: int| #![trigger keys[a], keys[b]] 0 <= a < keys.len() - 1 && b == a + 1 ==> keys[a].index < keys[b].index,
        0 <= i < keys.len(),
        forall|j: int| 0 <= j < i ==> (#[trigger] keys[j]).index < idx,
        keys[i].index >= idx,
    ensures
        leader_in(keys, idx) == keys[i].leader_id,
    decreases keys.len(),
{
    let n = keys.len();
    if n <= 1 || (keys[n - 2].index as int) < idx {
        if i < n - 1 {
            // keys[n - 2] is at or above keys[i], so at or above idx
            if i < n - 2 { lemma_seq_ascend(keys, i, n - 2); }
            assert(false);
        }
    } else {
        let d = keys.drop_last();
        assert(i < n - 1) by { if i == n - 1 { assert(keys[n - 2].index < idx); } }
        assert forall|a: int, b: int| #![trigger d[a], d[b]] 0 <= a < d.len() - 1 && b == a + 1 implies d[a].index < d[b].index by {
            assert(d[a] == keys[a] && d[b] == keys[b]);
        }
        assert forall|j: int| 0 <= j < i implies (#[trigger] d[j]).index < idx by { assert(d[j] == keys[j]); }
        lemma_leader_in_search(d, idx, i);
    }
}

/// [O4-4] Keys whose indices ascend (adjacent pairs).
pub open spec fn keys_ascend<CLID: RaftCommittedLeaderId>(keys: Seq<LogId<CLID>>) -> bool {
    forall|a: int, b: int| #![trigger keys[a], keys[b]] 0 <= a < keys.len() - 1 && b == a + 1 ==> keys[a].index < keys[b].index
}

/// [O4-4] Below the last key, some key is the first at or above `idx`.
pub proof fn lemma_first_ge<CLID: RaftCommittedLeaderId>(keys: Seq<LogId<CLID>>, idx: int) -> (i: int)
    requires keys_ascend(keys), keys.len() > 0, idx <= keys.last().index,
    ensures 0 <= i < keys.len(), forall|j: int| 0 <= j < i ==> (#[trigger] keys[j]).index < idx, keys[i].index >= idx,
    decreases keys.len(),
{
    let n = keys.len();
    if n == 1 || (keys[n - 2].index as int) < idx {
        assert forall|j: int| 0 <= j < n - 1 implies (#[trigger] keys[j]).index < idx by {
            if j < n - 2 { lemma_seq_ascend(keys, j, n - 2); }
        }
        n - 1
    } else {
        let d = keys.drop_last();
        assert(keys_ascend(d)) by {
            assert forall|a: int, b: int| #![trigger d[a], d[b]] 0 <= a < d.len() - 1 && b == a + 1 implies d[a].index < d[b].index by {
                assert(d[a] == keys[a] && d[b] == keys[b]);
            }
        }
        let i = lemma_first_ge(d, idx);
        assert forall|j: int| 0 <= j < i implies (#[trigger] keys[j]).index < idx by { assert(d[j] == keys[j]); }
        assert(keys[i] == d[i]);
        i
    }
}

/// [O4-4] Truncating the list at `at` (above the purged id): the log ids below `at` are kept, none is left at or above
/// it. `new_keys` is the keys up to position `i` (the first key at or above `at`), with `(keys[i]'s leader, at - 1)`
/// pushed when `at - 1` lies in that key's range.
/// [O4-5] `l1` is `l0` purged up to `u`, a held id above the purged one: the ids at and above `u` stay, those below
/// are gone, the last id stays.
pub open spec fn purged_by<CLID: RaftCommittedLeaderId>(l0: LogIdList<CLID>, l1: LogIdList<CLID>, u: LogId<CLID>) -> bool {
    &&& l1.wf()
    &&& l1.purged == Some(u)
    &&& l0.at_view(u.index as int) == Some(u)
    &&& (u.index as int) <= l0.last_index_view()
    &&& match l0.purged { Some(p) => p.index < u.index, None => true }
    &&& forall|j: int| #![trigger l1.at_view(j)] j >= u.index ==> l1.at_view(j) == l0.at_view(j)
    &&& forall|j: int| #![trigger l1.at_view(j)] j < u.index ==> l1.at_view(j) is None
    &&& l1.last_index_view() == l0.last_index_view()
}

/// [O4-5] Purging up to a held id `upto`: the keys from `k` on (the first above `upto`) remain, `upto` becomes the
/// purged id. The ids at and above `upto` stay, those below are gone, the last id stays.
pub proof fn lemma_purge_view<CLID: RaftCommittedLeaderId>(pre: LogIdList<CLID>, post: LogIdList<CLID>, upto: LogId<CLID>, k: int)
    requires
        keys_ascend(pre.key_log_ids@),
        match pre.purged { Some(p) => pre.key_log_ids.len() > 0 ==> p.index < pre.key_log_ids[0].index, None => true },
        pre.at_view(upto.index as int) == Some(upto),
        (upto.index as int) <= pre.last_index_view(),
        0 <= k <= pre.key_log_ids.len(),
        forall|j: int| 0 <= j < k ==> (#[trigger] pre.key_log_ids@[j]).index <= upto.index,
        forall|j: int| k <= j < pre.key_log_ids.len() ==> (#[trigger] pre.key_log_ids@[j]).index > upto.index,
        post.key_log_ids@ == pre.key_log_ids@.subrange(k, pre.key_log_ids.len() as int),
        post.purged == Some(upto),
    ensures
        keys_ascend(post.key_log_ids@),
        post.key_log_ids.len() > 0 ==> upto.index < post.key_log_ids[0].index,
        forall|j: int| #![trigger post.at_view(j)] j >= upto.index ==> post.at_view(j) == pre.at_view(j),
        forall|j: int| #![trigger post.at_view(j)] j < upto.index ==> post.at_view(j) is None,
        post.last_index_view() == pre.last_index_view(),
{
    let ks = pre.key_log_ids@;
    let nk = post.key_log_ids@;
    let n = ks.len() as int;
    assert(keys_ascend(nk)) by {
        assert forall|a: int, b: int| #![trigger nk[a], nk[b]] 0 <= a < nk.len() - 1 && b == a + 1 implies nk[a].index < nk[b].index by {
            assert(nk[a] == ks[a + k]); assert(nk[b] == ks[b + k]);
        }
    }
    // the last id: the last key when one remains, else `upto` (which was the last)
    if nk.len() > 0 {
        assert(nk.last() == ks.last());
    } else {
        assert(n > 0 ==> ks.last().index <= upto.index);
        if n > 0 { assert(ks[n - 1].index <= upto.index); }
    }
    assert(post.last_index_view() == pre.last_index_view()) by {
        if nk.len() == 0 {
            if n > 0 { assert(ks[n - 1] == ks.last()); }
        }
    }
    assert forall|j: int| #![trigger post.at_view(j)] j >= upto.index implies post.at_view(j) == pre.at_view(j) by {
        if j > upto.index && j <= pre.last_index_view() && nk.len() > 0 {
            assert(n > 0);
            assert(j <= ks.last().index);
            let i = lemma_first_ge(ks, j);
            lemma_leader_in_search(ks, j, i);
            assert(i >= k) by { if i < k { assert(ks[i].index <= upto.index); } }
            assert forall|x: int| 0 <= x < i - k implies (#[trigger] nk[x]).index < j by { assert(nk[x] == ks[x + k]); }
            assert(nk[i - k] == ks[i]);
            lemma_leader_in_search(nk, j, i - k);
            match pre.purged {
                Some(p) => { if n > 0 && k == 0 { assert(p.index < ks[0].index); } }
                None => {}
            }
        } else if j > upto.index && j <= pre.last_index_view() {
            // no key remains: every key is at or below `upto`, so is the last index
            if n > 0 { assert(ks[n - 1].index <= upto.index); assert(ks[n - 1] == ks.last()); }
        }
    }
    assert forall|j: int| #![trigger post.at_view(j)] j < upto.index implies post.at_view(j) is None by {}
}

/// [O4-5] The snapshot and the purge target stay committed ids of a log that keeps its ids up to the commit.
pub proof fn lemma_snap_keep(st0: RaftState, st1: RaftState)
    requires
        st0.snap_in(),
        st1.snapshot_meta == st0.snapshot_meta, st1.purge_upto == st0.purge_upto,
        st1.commit_view() >= st0.commit_view(),
        st1.log_ids.purged == st0.log_ids.purged,
        forall|j: int| #![trigger st1.log_ids.at_view(j)] j <= st0.commit_view() ==> st1.log_ids.at_view(j) == st0.log_ids.at_view(j),
    ensures
        st1.snap_in(),
{
    if let Some(x) = st0.snapshot_meta.last_log_id { assert(st1.log_ids.at_view(x.index as int) == st0.log_ids.at_view(x.index as int)); }
    if let Some(x) = st0.purge_upto { assert(st1.log_ids.at_view(x.index as int) == st0.log_ids.at_view(x.index as int)); }
}

pub proof fn lemma_truncate_view<CLID: RaftCommittedLeaderId>(pre: LogIdList<CLID>, post: LogIdList<CLID>, at: int, i: int)
    requires
        keys_ascend(pre.key_log_ids@),
        match pre.purged { Some(p) => (p.index as int) < at && (pre.key_log_ids.len() > 0 ==> p.index < pre.key_log_ids[0].index), None => 0 <= at },
        post.purged == pre.purged,
        0 <= i < pre.key_log_ids.len(),
        forall|j: int| 0 <= j < i ==> (#[trigger] pre.key_log_ids@[j]).index < at,
        pre.key_log_ids@[i].index >= at,
        ({
            let start = if i == 0 { match pre.purged { Some(p) => p.index as int + 1, None => 0 } } else { pre.key_log_ids@[i - 1].index as int + 1 };
            if at > start {
                post.key_log_ids@ == pre.key_log_ids@.take(i).push(LogId { leader_id: pre.key_log_ids@[i].leader_id, index: (at - 1) as u64 })
            } else {
                post.key_log_ids@ == pre.key_log_ids@.take(i)
            }
        }),
    ensures
        keys_ascend(post.key_log_ids@),
        match post.purged { Some(p) => post.key_log_ids.len() > 0 ==> p.index < post.key_log_ids[0].index, None => true },
        forall|j: int| #![trigger post.at_view(j)] j < at ==> post.at_view(j) == pre.at_view(j),
        forall|j: int| #![trigger post.at_view(j)] j >= at ==> post.at_view(j) is None,
        post.last_index_view() == at - 1 || (post.key_log_ids.len() == 0 && post.purged is None),
        at >= 1 ==> post.last_index_view() == at - 1,
{
    let ks = pre.key_log_ids@;
    let nk = post.key_log_ids@;
    let start = if i == 0 { match pre.purged { Some(p) => p.index as int + 1, None => 0 } } else { ks[i - 1].index as int + 1 };
    let pushed = at > start;
    assert(keys_ascend(nk)) by {
        assert forall|a: int, b: int| #![trigger nk[a], nk[b]] 0 <= a < nk.len() - 1 && b == a + 1 implies nk[a].index < nk[b].index by {
            assert(nk[a] == ks[a]);
            if b < i { assert(nk[b] == ks[b]); }
        }
    }
    if nk.len() > 0 && i > 0 { assert(nk[0] == ks[0]); }
    // the new last index: `at - 1` when pushed, the key before `i` otherwise
    assert(nk.len() > 0 ==> post.last_index_view() < at) by {
        if nk.len() > 0 {
            if pushed { assert(nk.last().index == at - 1); } else { assert(nk.last() == ks[i - 1]); }
        }
    }
    assert forall|j: int| #![trigger post.at_view(j)] j >= at implies post.at_view(j) is None by {}
    assert forall|j: int| #![trigger post.at_view(j)] j < at implies post.at_view(j) == pre.at_view(j) by {
        let in_pre = ks.len() > 0 && (match pre.purged { Some(p) => (p.index as int) < j, None => 0 <= j }) && j <= pre.last_index_view();
        if pre.purged is Some && pre.purged.unwrap().index as int == j {
        } else if in_pre {
            assert(j <= ks[i].index);
            assert(ks.last().index >= ks[i].index) by { if i < ks.len() - 1 { lemma_seq_ascend(ks, i, ks.len() - 1); } }
            let k = lemma_first_ge(ks, j);
            lemma_leader_in_search(ks, j, k);
            if k < i {
                // the key covering `j` is kept
                assert(nk.len() > k && nk[k] == ks[k]);
                assert(forall|x: int| 0 <= x < k ==> (#[trigger] nk[x]) == ks[x]);
                lemma_leader_in_search(nk, j, k);
                assert(post.last_index_view() >= j) by {
                    if pushed { assert(nk.last().index == at - 1); }
                    else { assert(nk.last() == ks[i - 1]); if k < i - 1 { lemma_seq_ascend(ks, k, i - 1); } }
                }
            } else {
                // `j` lies in key `i`'s range, below `at`: it was pushed
                assert(k == i) by { if k > i { assert(ks[i].index < j); } }
                assert(j >= start);
                assert(pushed);
                assert(nk[i].leader_id == ks[i].leader_id && nk[i].index == at - 1);
                assert(forall|x: int| 0 <= x < i ==> (#[trigger] nk[x]) == ks[x]);
                lemma_leader_in_search(nk, j, i);
            }
        } else {
            // outside the old range: below the purged id, or past the old last (then past the new one too)
            if nk.len() > 0 && (match post.purged { Some(p) => (p.index as int) < j, None => 0 <= j }) && j <= post.last_index_view() {
                assert(ks.len() > 0);
                assert(post.last_index_view() <= pre.last_index_view()) by {
                    if pushed { assert(nk.last().index == at - 1); assert(ks.last().index >= ks[i].index) by { if i < ks.len() - 1 { lemma_seq_ascend(ks, i, ks.len() - 1); } } }
                    else { assert(nk.last() == ks[i - 1]); if i - 1 < ks.len() - 1 { lemma_seq_ascend(ks, i - 1, ks.len() - 1); } }
                }
                assert(false);
            }
        }
    }
}

/// [O4-4] What an append of `x` (past the last) does to the log ids at each index: kept up to the old last, `x`'s
/// leader from there up to `x`, none beyond.
#[verifier::opaque]
pub open spec fn appended_view<CLID: RaftCommittedLeaderId>(pre: LogIdList<CLID>, post: LogIdList<CLID>, x: LogId<CLID>) -> bool {
    &&& forall|j: int| #![trigger post.at_view(j)] (pre.last_spec() matches Some(l) && j <= l.index as int) ==> post.at_view(j) == pre.at_view(j)
    &&& forall|j: int| #![trigger post.at_view(j)] (j <= x.index as int && 0 <= j && (pre.last_spec() matches Some(l) ==> (l.index as int) < j))
            ==> post.at_view(j) == Some(LogId { leader_id: x.leader_id, index: j as u64 })
    &&& forall|j: int| #![trigger post.at_view(j)] (j > x.index as int || j < 0) ==> post.at_view(j) is None
}

pub proof fn lemma_append_view<CLID: RaftCommittedLeaderId>(pre: LogIdList<CLID>, post: LogIdList<CLID>, x: LogId<CLID>)
    requires
        keys_ascend(pre.key_log_ids@),
        match pre.purged { Some(p) => pre.key_log_ids.len() > 0 ==> p.index < pre.key_log_ids[0].index, None => true },
        match pre.last_spec() { None => true, Some(l) => l.index < x.index },
        post.purged == pre.purged,
        if pre.key_log_ids.len() > 0 && pre.key_log_ids@.last().leader_id == x.leader_id {
            post.key_log_ids@ == pre.key_log_ids@.update(pre.key_log_ids.len() - 1, x)
        } else {
            post.key_log_ids@ == pre.key_log_ids@.push(x)
        },
    ensures
        appended_view(pre, post, x),
{
    reveal(appended_view);
    let ks = pre.key_log_ids@;
    let nk = post.key_log_ids@;
    let n = ks.len();
    assert(post.last_spec() == Some(x)) by { assert(nk.last() == x); }
    let replaced = n > 0 && ks.last().leader_id == x.leader_id;
    assert(post.last_index_view() == x.index as int);
    // the purged id lies at or below the old last
    if pre.purged is Some && n > 0 {
        if n > 1 { lemma_seq_ascend(ks, 0, n - 1); }
        assert(pre.purged.unwrap().index < ks.last().index);
    }
    assert forall|j: int| #![trigger post.at_view(j)] (j > x.index as int || j < 0) implies post.at_view(j) is None by {
        if let Some(p) = post.purged { assert(p.index < x.index); }
    }
    assert forall|j: int| #![trigger post.at_view(j)] (pre.last_spec() matches Some(l) && j <= l.index as int) implies post.at_view(j) == pre.at_view(j) by {
        if n > 0 {
            if replaced { lemma_leader_in_replace(ks, x, j); assert(nk == ks.update(n - 1, x)); }
            else { lemma_leader_in_push(ks, x, j); }
        }
    }
    assert forall|j: int| #![trigger post.at_view(j)] (j <= x.index as int && 0 <= j && (pre.last_spec() matches Some(l) ==> (l.index as int) < j))
        implies post.at_view(j) == Some(LogId { leader_id: x.leader_id, index: j as u64 }) by {
        if let Some(p) = post.purged { assert((p.index as int) < j); }
        if n > 0 {
            if replaced {
                lemma_leader_in_replace(ks, x, j);
                assert(leader_in(ks, j) == ks.last().leader_id);
            } else {
                lemma_leader_in_new(ks, x, j);
            }
        } else {
            assert(nk.len() == 1);
            assert(nk[0] == x);
        }
    }
}

/// [O4-4] Consecutive ids, starting right after the list's last.
#[verifier::opaque]
pub open spec fn consecutive_after<CLID: RaftCommittedLeaderId>(pre: LogIdList<CLID>, ids: Seq<LogId<CLID>>) -> bool {
    &&& forall|t: int, u: int| #![trigger ids[t], ids[u]] 0 < t < ids.len() && u == t - 1 ==> ids[t].index == ids[u].index + 1
    &&& ids.len() > 0 ==> ids[0].index as int == match pre.last_spec() { Some(l) => l.index as int + 1, None => 0 }
}

/// [O4-4] What extending by consecutive `ids` does: the old log ids kept, each new one at its index, none beyond.
/// (Opaque: its quantifiers are revealed where they are used.)
#[verifier::opaque]
pub open spec fn extended_view<CLID: RaftCommittedLeaderId>(pre: LogIdList<CLID>, post: LogIdList<CLID>, ids: Seq<LogId<CLID>>) -> bool {
    &&& forall|j: int| #![trigger post.at_view(j)] (pre.last_spec() matches Some(l) && j <= l.index as int) ==> post.at_view(j) == pre.at_view(j)
    &&& forall|t: int| #![trigger ids[t]] 0 <= t < ids.len() ==> post.at_view(ids[t].index as int) == Some(ids[t])
    &&& forall|j: int| #![trigger post.at_view(j)] (j < 0 || j > (if ids.len() > 0 { ids.last().index as int } else { pre.last_index_view() })) ==> post.at_view(j) is None
    &&& ids.len() > 0 ==> post.last_spec() == Some(ids.last())
}

/// [O4-4] Nothing past the last (the purged id lies at or below it).
pub proof fn lemma_at_view_beyond<CLID: RaftCommittedLeaderId>(l: LogIdList<CLID>)
    requires keys_ascend(l.key_log_ids@), match l.purged { Some(p) => l.key_log_ids.len() > 0 ==> p.index < l.key_log_ids[0].index, None => true },
    ensures forall|j: int| #![trigger l.at_view(j)] (j < 0 || j > l.last_index_view()) ==> l.at_view(j) is None,
{
    let n = l.key_log_ids.len();
    if l.purged is Some && n > 1 { lemma_seq_ascend(l.key_log_ids@, 0, n - 1); }
}

/// [O4-4] Extending by nothing.
pub proof fn lemma_extended_empty<CLID: RaftCommittedLeaderId>(pre: LogIdList<CLID>, ids: Seq<LogId<CLID>>)
    requires pre.wf(),
    ensures extended_view(pre, pre, ids.take(0)),
{
    reveal(extended_view); reveal(LogIdList::wf);
    lemma_at_view_beyond(pre);
}

/// [O4-4] `extend`'s step, with the list's invariant spelled out (it is opaque where `extend` runs).
pub proof fn lemma_extend_iter<CLID: RaftCommittedLeaderId>(pre: LogIdList<CLID>, mid: LogIdList<CLID>, post: LogIdList<CLID>, ids: Seq<LogId<CLID>>, i: int)
    requires
        pre.wf(),
        0 <= i < ids.len(),
        consecutive_after(pre, ids),
        extended_view(pre, mid, ids.take(i)),
        i == 0 ==> mid == pre,
        appended_view(mid, post, ids[i]),
        post.last_spec() == Some(ids[i]),
    ensures
        extended_view(pre, post, ids.take(i + 1)),
{
    reveal(LogIdList::wf);
    lemma_at_view_beyond(pre);
    lemma_extended_step(pre, mid, post, ids, i);
}

/// [O4-4] One more consecutive id appended.
pub proof fn lemma_extended_step<CLID: RaftCommittedLeaderId>(pre: LogIdList<CLID>, mid: LogIdList<CLID>, post: LogIdList<CLID>, ids: Seq<LogId<CLID>>, i: int)
    requires
        0 <= i < ids.len(),
        consecutive_after(pre, ids),
        extended_view(pre, mid, ids.take(i)),
        i == 0 ==> mid == pre,
        (pre.last_spec() is None && i == 0) ==> pre.at_view(0) is None,
        forall|j: int| #![trigger pre.at_view(j)] (j < 0 || j > pre.last_index_view()) ==> pre.at_view(j) is None,
        appended_view(mid, post, ids[i]),
        post.last_spec() == Some(ids[i]),
    ensures
        extended_view(pre, post, ids.take(i + 1)),
{
    reveal(extended_view); reveal(appended_view); reveal(consecutive_after);
    let a = ids.take(i);
    let b = ids.take(i + 1);
    assert(b.last() == ids[i]);
    assert(mid.last_spec() == if i > 0 { Some(ids[i - 1]) } else { pre.last_spec() });
    assert forall|j: int| #![trigger post.at_view(j)] (pre.last_spec() matches Some(l) && j <= l.index as int) implies post.at_view(j) == pre.at_view(j) by {
        if i > 0 {
            assert(a[0] == ids[0]);
            assert(ids[i - 1].index >= ids[0].index) by { lemma_consecutive_ge(ids, i - 1); }
        }
    }
    assert forall|t: int| #![trigger b[t]] 0 <= t < b.len() implies post.at_view(b[t].index as int) == Some(b[t]) by {
        if t < i {
            assert(b[t] == a[t]);
            assert(mid.at_view(a[t].index as int) == Some(a[t]));
            assert(ids[i - 1].index >= ids[t].index) by { lemma_consecutive_le(ids, t, i - 1); }
        } else {
            assert(b[t] == ids[i]);
        }
    }
    assert forall|j: int| #![trigger post.at_view(j)] (j < 0 || j > b.last().index as int) implies post.at_view(j) is None by {}
}

/// Consecutive ids ascend by one.
pub proof fn lemma_consecutive_ge<CLID: RaftCommittedLeaderId>(ids: Seq<LogId<CLID>>, t: int)
    requires
        forall|x: int, y: int| #![trigger ids[x], ids[y]] 0 < x < ids.len() && y == x - 1 ==> ids[x].index == ids[y].index + 1,
        0 <= t < ids.len(),
    ensures ids[t].index as int == ids[0].index as int + t,
    decreases t,
{
    if t > 0 { lemma_consecutive_ge(ids, t - 1); }
}

pub proof fn lemma_consecutive_le<CLID: RaftCommittedLeaderId>(ids: Seq<LogId<CLID>>, t: int, u: int)
    requires
        forall|x: int, y: int| #![trigger ids[x], ids[y]] 0 < x < ids.len() && y == x - 1 ==> ids[x].index == ids[y].index + 1,
        0 <= t <= u < ids.len(),
    ensures ids[t].index <= ids[u].index,
{
    lemma_consecutive_ge(ids, t);
    lemma_consecutive_ge(ids, u);
}

/// [O4-4] Above index 0, `at_view` is the held index and its leader.
pub proof fn lemma_at_view_holds<CLID: RaftCommittedLeaderId>(l: LogIdList<CLID>, i: int)
    requires keys_ascend(l.key_log_ids@), match l.purged { Some(p) => l.key_log_ids.len() > 0 ==> p.index < l.key_log_ids[0].index, None => true }, i >= 1,
    ensures
        l.holds_index(i) == l.at_view(i) is Some,
        l.holds_index(i) ==> l.at_view(i) == Some(LogId { leader_id: l.leader_at(i), index: i as u64 }),
{
    lemma_at_view_beyond(l);
    if l.purged is Some && l.key_log_ids.len() > 1 { lemma_seq_ascend(l.key_log_ids@, 0, l.key_log_ids.len() - 1); }
}

/// [O4-4] The last log id is the one at the last index.
pub proof fn lemma_at_view_last<CLID: RaftCommittedLeaderId>(l: LogIdList<CLID>)
    requires keys_ascend(l.key_log_ids@), match l.purged { Some(p) => l.key_log_ids.len() > 0 ==> p.index < l.key_log_ids[0].index, None => true },
    ensures l.last_spec() matches Some(x) ==> l.at_view(x.index as int) == Some(x),
{
    let ks = l.key_log_ids@;
    let n = ks.len();
    if n > 0 {
        let x = ks[n - 1];
        if l.purged is Some && n > 1 { lemma_seq_ascend(ks, 0, n - 1); }
        if n > 1 { assert(ks[n - 2].index < x.index); }
        assert(leader_in(ks, x.index as int) == x.leader_id);
    }
}

/// The leader of the key covering index `i`, scanning from the end: the last key whose predecessor lies below `i`
/// (with ascending keys, the first key at or above `i`). A push, or a replacement of the last key by one of the same
/// leader, leaves every earlier index's leader as it was, by unfolding.
pub open spec fn leader_in<CLID: RaftCommittedLeaderId>(keys: Seq<LogId<CLID>>, i: int) -> CLID
    decreases keys.len(),
{
    if keys.len() <= 1 || (keys[keys.len() - 2].index as int) < i { keys.last().leader_id }
    else { leader_in(keys.drop_last(), i) }
}

/// Pushing a key past `i`'s range, or replacing the last key by one of the same leader, keeps `i`'s leader.
pub proof fn lemma_leader_in_push<CLID: RaftCommittedLeaderId>(keys: Seq<LogId<CLID>>, x: LogId<CLID>, i: int)
    requires keys.len() > 0, i <= keys.last().index as int,
    ensures leader_in(keys.push(x), i) == leader_in(keys, i),
{
    assert(keys.push(x).drop_last() =~= keys);
}

pub proof fn lemma_leader_in_replace<CLID: RaftCommittedLeaderId>(keys: Seq<LogId<CLID>>, x: LogId<CLID>, i: int)
    requires keys.len() > 0, x.leader_id == keys.last().leader_id,
    ensures leader_in(keys.update(keys.len() - 1, x), i) == leader_in(keys, i),
{
    let n = keys.len();
    let k2 = keys.update(n - 1, x);
    if n > 1 {
        assert(k2.drop_last() =~= keys.drop_last());
        assert(k2[n - 2] == keys[n - 2]);
    }
}

/// After a push or a same-leader replacement of the last key, the indices up to the new key's are its leader's.
pub proof fn lemma_leader_in_new<CLID: RaftCommittedLeaderId>(keys: Seq<LogId<CLID>>, x: LogId<CLID>, i: int)
    requires keys.len() > 0, (keys.last().index as int) < i,
    ensures leader_in(keys.push(x), i) == x.leader_id,
{
}

impl<CLID: RaftCommittedLeaderId> LogIdList<CLID> {
    /// The key log ids' indices ascend (from the adjacent ascent `wf` states).
    pub proof fn lemma_keys_ascend(&self, i: int, j: int)
        requires self.wf(), 0 <= i < j < self.key_log_ids.len(),
        ensures self.key_log_ids[i].index < self.key_log_ids[j].index,
        decreases j - i,
    {
        reveal(LogIdList::wf);
        let jm = j - 1;
        assert(self.key_log_ids[jm].index < self.key_log_ids[j].index);
        if i < jm { self.lemma_keys_ascend(i, jm); }
    }

    /// Every index `pre` holds is held at the same leader.
    pub open spec fn keeps_leaders(&self, pre: LogIdList<CLID>) -> bool {
        forall|i: int| #[trigger] pre.holds_index(i) ==> self.holds_index(i) && self.leader_at(i) == pre.leader_at(i)
    }

    /// The indices `(from, to]` are held at `leader`.
    pub open spec fn new_range_at(&self, from: int, to: int, leader: CLID) -> bool {
        forall|i: int| from < i <= to && 1 <= i ==> self.holds_index(i) && #[trigger] self.leader_at(i) == leader
    }

    /// After an append of `x` (its key pushed, or the same leader's last key moved up to it): every index held
    /// before is held at the same leader, and the indices past the old last up to `x` are `x`'s leader's.
    pub proof fn lemma_append_leaders(&self, post: LogIdList<CLID>, x: LogId<CLID>)
        requires
            self.wf(),
            post.purged == self.purged,
            match self.last_spec() { None => true, Some(l) => l.index < x.index },
            if self.key_log_ids.len() > 0 && self.key_log_ids@.last().leader_id == x.leader_id {
                post.key_log_ids@ == self.key_log_ids@.update(self.key_log_ids.len() - 1, x)
            } else { post.key_log_ids@ == self.key_log_ids@.push(x) },
        ensures
            post.last_spec() == Some(x),
            post.keeps_leaders(*self),
            post.new_range_at(self.last_index_view(), x.index as int, x.leader_id),
    {
        reveal(LogIdList::wf);
        let k = self.key_log_ids@;
        let n = k.len();
        if n > 1 { self.lemma_keys_ascend(0, n - 1); }
        assert(post.key_log_ids@.len() > 0 && post.key_log_ids@.last() == x);
        assert forall|i: int| #[trigger] self.holds_index(i) implies post.holds_index(i) && post.leader_at(i) == self.leader_at(i) by {
            if !(self.purged matches Some(p) && p.index as int == i) {
                assert(n > 0);
                if post.key_log_ids@ == k.push(x) { lemma_leader_in_push(k, x, i); } else { lemma_leader_in_replace(k, x, i); }
            }
        }
        assert forall|i: int| self.last_index_view() < i <= x.index as int && 1 <= i implies post.holds_index(i) && #[trigger] post.leader_at(i) == x.leader_id by {
            if n > 0 {
                if post.key_log_ids@ == k.push(x) {
                    lemma_leader_in_new(k, x, i);
                } else if n > 1 {
                    let k2 = k.update(n - 1, x);
                    assert(k2[n - 2] == k[n - 2]);
                    assert(k[n - 2].index < k[n - 1].index);
                }
            }
        }
    }

    /// The last log id is held, at its own leader.
    pub proof fn lemma_last_leader(&self)
        requires self.wf(), self.last_spec() is Some, self.last_spec().unwrap().index > 0,
        ensures
            self.holds_index(self.last_index_view()),
            self.leader_at(self.last_index_view()) == self.last_spec().unwrap().leader_id,
    {
        reveal(LogIdList::wf);
        let n = self.key_log_ids.len();
        if n > 1 {
            self.lemma_keys_ascend(0, n - 1);
            assert(self.key_log_ids[n - 2].index < self.key_log_ids[n - 1].index);
        }
    }
}

// ---------------------------------------------------------------
// E1: the messages the Engine outputs (coupling.md §2.5)
// ---------------------------------------------------------------

/// A log id's index and spec term (index 0, the initialization entry, is outside the view: term 0).
pub open spec fn log_id_index(l: Option<LogIdOf>) -> int {
    match l { Some(x) => x.index as int, None => 0 }
}

pub open spec fn log_id_term(u: Set<u64>, l: Option<LogIdOf>) -> int {
    match l { Some(x) => if x.index > 0 { enc(u, x.leader_id.term, x.leader_id.node_id) } else { 0 }, None => 0 }
}

/// A log id as the network carries it: index 0 (the initialization entry) exactly at term 0 (only `initialize` writes
/// a term-0 entry), and its leader a node of the universe.
pub open spec fn log_id_wf(u: Set<u64>, l: Option<LogIdOf>) -> bool {
    match l { Some(x) => (x.index > 0 <==> x.leader_id.term > 0) && u.contains(x.leader_id.node_id), None => true }
}

/// A vote response as the spec's `VoteResponse` (the voter is the responder: openraft's reply names no sender).
pub open spec fn vote_resp_view(u: Set<u64>, resp: VoteResponse, voter: int) -> LRaftMessage {
    LRaftMessage::VoteResponse { term: enc(u, resp.vote.leader_id.term, resp.vote.leader_id.node_id), granted: resp.vote_granted, voter }
}

/// A Pre-Vote reply as the spec's share message (S1: Pre-Vote is invisible; the reply carries the responder's term,
/// which the requester adopts, so it is the commit share at 0/0).
pub open spec fn prevote_resp_view(u: Set<u64>, resp: VoteResponse) -> LRaftMessage {
    LRaftMessage::CommitInfo { term: enc(u, resp.vote.leader_id.term, resp.vote.leader_id.node_id), commit: 0, commit_term: 0 }
}

/// A vote request as the spec's `RequestVote`.
pub open spec fn vote_req_view(u: Set<u64>, req: VoteRequest) -> LRaftMessage {
    LRaftMessage::RequestVote {
        term: enc(u, req.vote.leader_id.term, req.vote.leader_id.node_id),
        candidate: rank(u, req.vote.leader_id.node_id),
        last_log_index: log_id_index(req.last_log_id),
        last_log_term: log_id_term(u, req.last_log_id),
    }
}

/// [O10-10] A follower's AppendEntries reply (the `Respond` command's value, sent by the host after the io
/// flushed) as the spec's `AppendResponse`: a success carries the last log id the follower holds of the request
/// (the leader reads its match index off it), a conflict is a failure at the request's term, a higher vote a
/// failure at this node's term. What `append_entries` records (`fae_resp`, `reject_resp`) is this message.
pub open spec fn ae_reply_view(u: Set<u64>, me: int, vote: VoteOf, r: crate::ports::openraft::raft::stream_append::StreamAppendResult) -> LRaftMessage {
    match r {
        Ok(lid) => LRaftMessage::AppendResponse { term: enc(u, vote.leader_id.term, vote.leader_id.node_id), success: true, match_index: log_id_index(lid), follower: me, read_ctx: 0 },
        Err(crate::ports::openraft::raft::StreamAppendError::Conflict(_)) =>
            LRaftMessage::AppendResponse { term: enc(u, vote.leader_id.term, vote.leader_id.node_id), success: false, match_index: 0, follower: me, read_ctx: 0 },
        Err(crate::ports::openraft::raft::StreamAppendError::HigherVote(v)) =>
            LRaftMessage::AppendResponse { term: enc(u, v.leader_id.term, v.leader_id.node_id), success: false, match_index: 0, follower: me, read_ctx: 0 },
    }
}

/// [O10-10] `RejectAppendEntries` as the stream's error (`From<RejectAppendEntries> for StreamAppendError`, in spec).
pub open spec fn stream_of(r: Result<Option<LogIdOf>, crate::ports::openraft::errors::RejectAppendEntries>) -> crate::ports::openraft::raft::stream_append::StreamAppendResult {
    match r {
        Ok(x) => Ok(x),
        Err(crate::ports::openraft::errors::RejectAppendEntries::RejectVote(rv)) => Err(crate::ports::openraft::raft::StreamAppendError::HigherVote(rv.higher)),
        Err(crate::ports::openraft::errors::RejectAppendEntries::ConflictingLogId(cl)) => Err(crate::ports::openraft::raft::StreamAppendError::Conflict(cl.expect)),
    }
}

/// The commands that carry a spec message (E1's coverage grows step by step: O4-2 the vote request).
pub open spec fn is_msg_cmd(c: Command) -> bool {
    c is SendVote
}

/// [O14] The commands that carry a network message: a vote request, a Pre-Vote request, a reply. They enter the
/// queue through `EngineOutput::hand_out` only.
pub open spec fn net_cmd(c: Command) -> bool {
    c is SendVote || c is SendPreVote || c is Respond
}

/// [OCH-1, A26's kinds] The commands that go to the node's storage: the log store's (append, save the vote, truncate,
/// purge) and the state machine's (apply, build or install a snapshot). They enter the queue through
/// `EngineOutput::push_command`, which records them (`EngineOutput::gstore`).
pub open spec fn store_cmd(c: Command) -> bool {
    c is AppendEntries || c is SaveVote || c is TruncateLog || c is PurgeLog || c is SaveCommittedAndApply || c is StateMachine
}

/// [OCH-1] What a queued command adds to the storage record: itself when it is a storage command.
pub open spec fn store_part(c: Command) -> Seq<Command> {
    if store_cmd(c) { seq![c] } else { Seq::empty() }
}

/// [OCH-2] A storage command says what the node's state says when it is queued: the vote to save is the node's
/// vote; the purge is up to the node's purge target; the entries to append end at the last id of the node's log.
/// (The node's state is the replay of its log: `coupling.md` §2.16, StateMatch.) A truncation's certificate reads the
/// state before the cut too (`trunc_cert`); the state machine's commands carry none yet.
pub open spec fn store_cert(st: RaftState, c: Command) -> bool {
    match c {
        Command::SaveVote { vote } => vote == st.vote.data,
        Command::PurgeLog { upto } => st.purge_upto == Some(upto),
        Command::AppendEntries { entries, .. } => entries@.len() > 0 ==> st.log_ids.last_spec() == Some(entries@[entries@.len() - 1].log_id),
        _ => true,
    }
}

/// [OCH-5] What a leader's append put on the storage record: at the position the record had before the call, an
/// `AppendEntries` whose entries are the batch's, one per payload, with the ids the leader assigned (its committed
/// leader id, the indices from `first` on) and the payloads handed in.
pub open spec fn batch_stored(pre: EngineOutput, post: EngineOutput, lid: crate::ports::openraft::type_config::alias::CommittedLeaderIdOf, first: u64, ps: Seq<crate::ports::openraft::type_config::alias::PayloadOf>) -> bool {
    let j = pre.gstore@@.len() as int;
    &&& j < post.gstore@@.len()
    &&& post.gstore@@[j] matches Command::AppendEntries { entries, .. } && entries@.len() == ps.len()
        && forall|k: int| #![trigger entries@[k]] 0 <= k < ps.len() ==>
            entries@[k].log_id == (crate::ports::openraft::log_id::LogId { leader_id: lid, index: (first + k) as u64 }) && entries@[k].payload == ps[k]
}

/// [OCH-3] A truncation's certificate, over the node's state before the cut (`pre`) and after it (`st`): `after` is an id
/// the log held (none: the log is cut to nothing), the ids up to it stand and nothing is held past it. Under the
/// premises the list's own contract has (well formed, the last index below `u64::MAX`).
pub open spec fn trunc_cert(pre: RaftState, st: RaftState, after: Option<crate::ports::openraft::type_config::alias::LogIdOf>) -> bool {
    (pre.wf() && pre.log_ids.last_index_view() < u64::MAX) ==> match after {
        Some(a) => pre.log_ids.at_view(a.index as int) == Some(a)
            && forall|j: int| #![trigger st.log_ids.at_view(j)] st.log_ids.at_view(j) == (if j <= a.index { pre.log_ids.at_view(j) } else { None }),
        None => forall|j: int| #![trigger st.log_ids.at_view(j)] st.log_ids.at_view(j) is None,
    }
}

/// [A24] The message `m` to each of the destinations `ds`: what one command hands the runtime, as the run model's
/// components.
pub open spec fn to_each(ds: Seq<int>, m: LRaftMessage) -> Seq<(int, LRaftMessage)> {
    Seq::new(ds.len(), |k: int| (ds[k], m))
}

/// [A24] Every rank of the universe: where the runtime sends a broadcast (a vote request goes to every other member;
/// a rank that is not one, this node's among them, is handed nothing it could read, and the record says no less).
pub open spec fn all_ranks(u: Set<u64>) -> Seq<int> {
    Seq::new(u.len(), |k: int| k)
}

/// [O14] The send rule: the command's message `m` is certified. It stands in the view, where every record belongs to
/// a certified group (a ticket is its action from its place when it is opened, `tl_group_open`), and it is the
/// command's reading. A snapshot reply's reading is not defined by the port: `m` is then the message its step
/// records. A Pre-Vote request is not a message of the specification (it changes no state at its receiver): the
/// one exception, as in O12.
pub open spec fn msg_cert(st: RaftState, c: Command, m: LRaftMessage) -> bool {
    match c {
        Command::SendVote { vote_req } => m == vote_req_view(st.universe(), vote_req) && recorded(st.glog(), m),
        Command::Respond { when, resp } => recorded(st.glog(), m) && (match resp {
            Respond::AppendEntries(vs) => exists|v: VoteOf| #![auto] m == ae_reply_view(st.universe(), st.gc().my_id, v, vs.value),
            Respond::Vote(vs) => m == vote_resp_view(st.universe(), vs.value, st.gc().my_id),
            _ => true,
        }),
        Command::SendPreVote { .. } => true,
        _ => false,
    }
}

/// A command's messages are recorded in the ghost log.
pub open spec fn cmd_ok(u: Set<u64>, log: Seq<Entry>, c: Command) -> bool {
    match c {
        Command::SendVote { vote_req } => recorded(log, vote_req_view(u, vote_req)),
        _ => true,
    }
}

/// A function that outputs no message and no reply: every message command and every `Respond` in the queue was
/// there before, and the pending replies are as they were ([O10-13]: the replies' bindings are an invariant, so a
/// step may add a reply only through `out_frame_but_last`).
/// The frame of a step that queued no message: the commands. ([A24] `out_frame` adds that nothing was handed out;
/// the invariant's lemmas need this part only, so they also serve a step that changed the send record alone.)
pub open spec fn out_frame0(pre: EngineOutput, post: EngineOutput) -> bool {
    &&& forall|i: int| #![trigger post.commands@[i]] 0 <= i < post.commands@.len() && (is_msg_cmd(post.commands@[i]) || post.commands@[i] is Respond) ==>
        exists|j: int| #![trigger pre.commands@[j]] 0 <= j < pre.commands@.len() && pre.commands@[j] == post.commands@[i]
    &&& post.pending_responds == pre.pending_responds
}

pub open spec fn out_frame(pre: EngineOutput, post: EngineOutput) -> bool {
    &&& out_frame0(pre, post)
    &&& post.gsent == pre.gsent && crate::protocol::ghost_log_io::sent_same(pre.gsent@@, post.gsent@@)   // [A24] nothing handed out
    &&& post.grecvd == pre.grecvd && crate::protocol::ghost_log_io::recvd_same(pre.grecvd@@, post.grecvd@@)   // [A24] nothing handed in
    &&& (post.gstore == pre.gstore || crate::protocol::ghost_log_exec::grows(pre.gstore@@, post.gstore@@))   // [OCH-5] the storage record stays or grows
    &&& post.greq == pre.greq   // [OCH-6] no request handed in
}

/// [O10-13] A step that queued one reply, last: everything else as `out_frame`.
pub open spec fn out_frame_but_last(pre: EngineOutput, post: EngineOutput) -> bool {
    &&& post.commands@.len() > 0 && post.commands@.last() is Respond
    &&& forall|i: int| #![trigger post.commands@[i]] 0 <= i < post.commands@.len() - 1 && (is_msg_cmd(post.commands@[i]) || post.commands@[i] is Respond) ==>
        exists|j: int| #![trigger pre.commands@[j]] 0 <= j < pre.commands@.len() && pre.commands@[j] == post.commands@[i]
    &&& post.pending_responds == pre.pending_responds
}

// ---------------------------------------------------------------
// The state view α
// ---------------------------------------------------------------

/// The role: a leader, a candidate, or else a follower (a pre-candidate is a follower: S1).
pub open spec fn role_view(leader: LeaderState, candidate: CandidateState) -> LServerRole {
    if leader is Some { LServerRole::Leader } else if candidate is Some { LServerRole::Candidate } else { LServerRole::Follower }
}

impl RaftState {
    pub open spec fn universe(&self) -> Set<u64> { self.gs.universe@ }

    /// The current term: the vote's leader id, encoded (§2.2).
    pub open spec fn term_view(&self) -> int {
        enc(self.universe(), self.vote.data.leader_id.term, self.vote.data.leader_id.node_id)
    }

    /// The local committed index (§2.4).
    /// [O4-3] A log id of this node's log, as far as the log ids still say: at most the last index, the leader of its
    /// index while held, and a leader at most the current vote's (an id the leader handed out, or an acknowledgement
    /// of one).
    pub open spec fn lid_in(&self, m: LogIdOf) -> bool {
        &&& m.index as int <= self.log_ids.last_index_view()
        &&& self.log_ids.holds_index(m.index as int) ==> self.log_ids.leader_at(m.index as int) == m.leader_id
        &&& enc(self.universe(), m.leader_id.term, m.leader_id.node_id) <= self.term_view()
        &&& self.universe().contains(m.leader_id.node_id)
        &&& (m.index == 0 ==> m.leader_id.term == 0)
        &&& (m.index > 0 ==> m.leader_id.term > 0)   // [O4-4 (d)] a well-formed log id
        // below the purged id, a leader at most the purged id's (the leaders of a log do not decrease)
        &&& match self.log_ids.purged {
                Some(p) => (m.index as int) < (p.index as int) ==> enc(self.universe(), m.leader_id.term, m.leader_id.node_id) <= enc(self.universe(), p.leader_id.term, p.leader_id.node_id),
                None => true,
            }
    }

    /// [O4-3] The log's terms do not decrease, and stay at most the current term: the shape clause and the tie,
    /// together, as the lemmas state them.
    pub open spec fn log_mono(&self, s: LState) -> bool {
        &&& log_order(s)
        &&& self.log_term_bound(s)
    }

    /// [O4-3; `tie_log`] The log's terms are at most the code's term. when: always; relation: le.
    pub open spec fn log_term_bound(&self, s: LState) -> bool {
        forall|i: int| #![trigger s.log[i]] 0 <= i < s.log.len() ==> s.log[i].term <= self.term_view()
    }

    /// [O4-3] The committed id is a log id of the log, and the purged prefix lies within it.
    /// [O4-5] The snapshot's last log id and the purge target are committed log ids of this log (a snapshot holds
    /// applied entries; openraft purges only what a snapshot holds).
    pub open spec fn snap_in(&self) -> bool {
        &&& match self.snapshot_meta.last_log_id { Some(x) => self.low_in(x), None => true }
        &&& match self.purge_upto { Some(x) => self.low_in(x), None => true }
        // [contract audit, rows 19 and 20] the scheduled purge target is a log id of this log, and nothing is purged
        // before a target is scheduled (upstream's `RaftState::validate`: `last_purged_log_id <= purge_upto`)
        &&& match self.purge_upto { Some(x) => self.log_ids.at_view(x.index as int) == Some(x), None => self.log_ids.purged is None }
        // and it is at most the snapshot (`purge_upto <= snapshot_last_log_id`; without a snapshot, at most the commit,
        // which `low_in` states)
        &&& match (self.purge_upto, self.snapshot_meta.last_log_id) { (Some(u), Some(x)) => u.index <= x.index, _ => true }
    }

    /// [O4-5] `x` is at most the commit and this log's id at its index, or at most the purged index.
    pub open spec fn low_in(&self, x: LogIdOf) -> bool {
        &&& (x.index as int) <= self.commit_view()
        &&& (self.log_ids.at_view(x.index as int) == Some(x) || (self.log_ids.purged matches Some(p) && x.index <= p.index))
    }

    /// [O4-7] S7's contexts: every pending and every served context lies in `1..next_ctx_g` (a request takes the
    /// counter, so its context is fresh).
    pub open spec fn ctx_ok(&self, s: LState) -> bool {
        let g = self.gs;
        &&& g.next_ctx_g@ >= 1
        &&& forall|j: int| #![trigger s.pending_reads[j]] 0 <= j < s.pending_reads.len() ==> 1 <= s.pending_reads[j].ctx < g.next_ctx_g@
                && s.pending_reads[j].acks.contains(self.gc().my_id) && g.rkeys_g@.contains_key(s.pending_reads[j].ctx)   // [O4-7] the leader's own acknowledgement, the key
                && !s.pending_reads[j].has_origin   // [O4-7] a local read
        &&& forall|a: int, b: int| #![trigger s.pending_reads[a], s.pending_reads[b]] 0 <= a < b < s.pending_reads.len() ==> s.pending_reads[a].ctx < s.pending_reads[b].ctx
                && !ilt(g.rkeys_g@[s.pending_reads[b].ctx], g.rkeys_g@[s.pending_reads[a].ctx])   // [O4-7] queue order: contexts ascend, keys do not descend
        &&& forall|x: int| #![trigger s.served_ctxs.contains(x)] s.served_ctxs.contains(x) ==> 1 <= x < g.next_ctx_g@
    }

    pub open spec fn commit_in(&self) -> bool {
        &&& match self.io_state.apply_progress.accepted { Some(c) => self.lid_in(c), None => true }
        &&& match self.log_ids.purged { Some(p) => p.index as int <= self.commit_view(), None => true }
        // [contract audit, B row 26] a commit at the initialization entry: the log holds it (or is purged), as `acc_ok`
        // says of the accepted id (index 0 is outside the view: `lid_in` alone admits it over an empty log)
        &&& self.zero_held(self.io_state.apply_progress.accepted)
    }

    /// [contract audit, B row 26] `commit_in` reads the log ids, the commit, the universe and the vote only (for a
    /// step that hides it: `ghost_learn_commit`).
    pub proof fn lemma_commit_in_frame(a: RaftState, b: RaftState)
        requires a.commit_in(), b.log_ids == a.log_ids, b.io_state.apply_progress == a.io_state.apply_progress,
            b.gs.universe == a.gs.universe, b.vote == a.vote,
        ensures b.commit_in(),
    {
    }

    /// [O4-4] The accepted io is the spec's accepted prefix (S6): an io of the current vote (a vote change resets it),
    /// whose log id is a log id of this log, at the shadow log's term, at the spec's accepted position; 0 when it
    /// names no log id.
    pub open spec fn acc_ok(&self, s: LState) -> bool {
        match self.io_state.log_progress.accepted {
            None => s.accepted == 0,
            Some(io) => {
                &&& io.io_vote_parts() == (self.vote.data.leader_id, self.vote.data.committed) || crate::ports::openraft::shims::verus_glue::io_demoted(self.io_state.log_progress.accepted, self.vote.data)   // [fix, F-O2] or the stored vote's io above the demoted vote
                &&& match io.last_log_id_spec() {
                        None => s.accepted == 0,
                        Some(a) => {
                            &&& self.lid_in(a)
                            &&& s.accepted == a.index as int
                            &&& a.index >= 1 ==> s.log[a.index - 1].term == enc(self.universe(), a.leader_id.term, a.leader_id.node_id)
                            &&& a.index == 0 ==> (self.log_ids.purged is Some || self.log_ids.at_view(0) is Some)   // [O4-4 (d)]
                        }
                    }
            }
        }
    }

    /// [O4-4 (d)] The accepted io's log id, and the cluster commit's.
    pub open spec fn acc_lid(&self) -> Option<LogIdOf> {
        match self.io_state.log_progress.accepted { Some(io) => io.last_log_id_spec(), None => None }
    }

    pub open spec fn cc_lid(&self) -> Option<LogIdOf> {
        match self.io_state.cluster_committed.value { Some(c) => c.log_id, None => None }
    }

    /// [O4-4 (d)] `x` lies in one log with the accepted log id `a`: this log's at or below it, of a leader at least its
    /// above it.
    pub open spec fn agree_with(&self, a: LogIdOf, x: LogIdOf) -> bool {
        &&& (x.index >= 1 && x.index <= a.index) ==> self.id_here(x)
        &&& x.index > a.index ==> enc(self.universe(), x.leader_id.term, x.leader_id.node_id) >= enc(self.universe(), a.leader_id.term, a.leader_id.node_id)
    }

    /// [O4-4 (d)] The cluster commit's log id is of a leader at most its vote's, a node of the universe, index 0 only
    /// at term 0.
    pub open spec fn cc_lid_le(&self) -> bool {
        match self.io_state.cluster_committed.value {
            Some(cc) => match cc.log_id {
                Some(y) => enc(self.universe(), y.leader_id.term, y.leader_id.node_id) <= enc(self.universe(), cc.committed_vote.leader_id.term, cc.committed_vote.leader_id.node_id)
                    && log_id_wf(self.universe(), Some(y)) && self.universe().contains(cc.committed_vote.leader_id.node_id),
                None => self.universe().contains(cc.committed_vote.leader_id.node_id),
            },
            None => true,
        }
    }

    /// [O4-4 (d)] The cluster commit's vote is at most the current vote.
    pub open spec fn cc_le(&self) -> bool {
        match self.io_state.cluster_committed.value {
            Some(c) => crate::ports::openraft::shims::verus_glue::is_le(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(c.committed_vote.leader_id, true, self.vote.data.leader_id, self.vote.data.committed)),
            None => true,
        }
    }

    pub open spec fn cc_ok(&self) -> bool {
        (self.acc_lid() matches Some(a) && self.cc_lid() matches Some(c)) ==> self.agree_with(self.acc_lid().unwrap(), self.cc_lid().unwrap())
    }

    pub open spec fn cc_vote_ok(&self) -> bool {
        &&& match (self.io_state.log_progress.accepted, self.io_state.cluster_committed.value) {
            (Some(crate::ports::openraft::raft_state::IOId::Log(al)), Some(c)) =>
                (<crate::ports::openraft::type_config::alias::CommittedVoteOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&c.committed_vote, &al.committed_vote) == Some(core::cmp::Ordering::Less)
                    && al.log_id is Some) ==> al.log_id.unwrap().index as int <= self.commit_view(),
            // no cluster commit yet: nothing owed either
            (Some(crate::ports::openraft::raft_state::IOId::Log(al)), None) => al.log_id is Some ==> al.log_id.unwrap().index as int <= self.commit_view(),
            _ => true,
        }
        &&& self.commit_not_due()   // [contract audit, B row 24]
    }

    /// [contract audit, B row 24] A cluster commit of the accepted io's own vote leaves no commit owed either: the
    /// local commit is at least the smaller of the two log ids, which is what `update_committed` would compute
    /// (`fcommit::local_commit_spec`). The commit step that follows every accepted request establishes it; a vote
    /// change resets the accepted io to one with no log id; a snapshot's install sets the commit to its own id.
    pub open spec fn commit_not_due(&self) -> bool {
        match (self.io_state.log_progress.accepted, self.io_state.cluster_committed.value) {
            (Some(crate::ports::openraft::raft_state::IOId::Log(al)), Some(c)) =>
                (c.committed_vote.leader_id == al.committed_vote.leader_id && al.log_id is Some) ==> !crate::ports::openraft::coupling::quorum::p_gt(crate::ports::openraft::coupling::fcommit::min_spec(al.log_id, c.log_id), self.io_state.apply_progress.accepted),
            _ => true,
        }
    }

    /// [O4-4 (d)] A leader's accepted io: a log io of its vote naming its last log id (or none yet), or an earlier
    /// vote io (the candidacy's, until the vote is committed).
    pub open spec fn lead_io_ok(&self) -> bool {
        match self.io_state.log_progress.accepted {
            Some(crate::ports::openraft::raft_state::IOId::Log(l)) => l.committed_vote.leader_id == self.vote.data.leader_id
                && (l.log_id is None || l.log_id == self.log_ids.last_spec()),
            Some(crate::ports::openraft::raft_state::IOId::Vote(x)) => crate::ports::openraft::shims::verus_glue::is_le(
                crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(x.leader_id, false, self.vote.data.leader_id, true)),
            None => true,
        }
    }

    pub open spec fn commit_view(&self) -> int {
        match self.io_state.apply_progress.accepted { Some(l) => l.index as int, None => 0 }
    }

    /// A change of the ghost state alone keeps the state's invariant.
    pub proof fn lemma_wf_gs(pre: &RaftState, post: &RaftState)
        requires pre.wf(), *post == (RaftState { gs: post.gs, ..*pre }),
        ensures post.wf(), post.has_room() == pre.has_room(),
    {
        reveal(RaftState::wf);
    }

    /// The gate on the shadow log: no entry carries a membership change (static voters; a membership payload
    /// reads as `NoChange`, §2.1), and the durable prefix lies within the log.
    pub open spec fn gate_log(&self, s: LState) -> bool {
        // [O8-3d] the static gate's no-change clause is gone: configuration entries are read by `mem_ok`
        &&& gate_shape(s)
        &&& self.gate_ids()
    }

    /// [`gate_log`'s code part] The log ids at the ends are well formed, and an unpurged log that holds anything
    /// holds the initialization entry. Reads no replay field.
    pub open spec fn gate_ids(&self) -> bool {
        &&& log_id_wf(self.universe(), self.log_ids.last_spec())
        &&& log_id_wf(self.universe(), self.log_ids.at_view(0))   // [O4-4] the initialization entry is at term 0
        &&& (self.log_ids.purged is None && (self.log_ids.last_index_view() >= 1 || self.io_state.apply_progress.accepted is Some)) ==> self.log_ids.at_view(0) is Some   // [O4-4] an unpurged log that holds anything holds the initialization entry
    }

    /// The grant record names the vote's node (§2.3): a grant, or a campaign, sets the vote to its candidate.
    pub open spec fn grant_ok(&self, s: LState) -> bool {
        s.has_voted ==> s.voted_for == rank(self.universe(), self.vote.data.leader_id.node_id) && self.vote.data.leader_id.term > 0
    }

    /// The shadow log agrees with the log ids: as long as the held prefix, and the term of every held
    /// entry is its leader id, encoded (§2.1). The purged prefix is kept in the shadow log (A10).
    pub open spec fn log_ids_agree(&self, s: LState) -> bool {
        let g = s.log;
        let l = self.log_ids;
        &&& g.len() == l.last_index_view()
        &&& forall|p: int| #![trigger g[p]] 0 <= p < g.len() && l.holds_index(p + 1) ==>
                g[p].term == enc(self.universe(), l.leader_at(p + 1).term, l.leader_at(p + 1).node_id)
                && self.universe().contains(l.leader_at(p + 1).node_id) && l.leader_at(p + 1).term > 0   // [O4-4] a held entry's leader is a node of the universe, above term 0
    }

    /// [contract audit, B row 15] What makes `next_send`'s probe range non-empty: nothing is purged past the scheduled
    /// purge target (upstream's `RaftState::validate`: `last_purged_log_id <= purge_upto`), and the leaders of the log do
    /// not decrease (the id the log states at a lower index has a leader at most the one at a higher index).
    pub open spec fn probe_ok(&self) -> bool {
        probe_ok_of(self.log_ids, self.purge_upto)
    }

    /// [contract audit, B row 15] A leader's append keeps `probe_ok`: the purge stays, the old ids stay, and the new ones
    /// are at a leader at least the last one's (`log_below_vote`).
    pub proof fn lemma_probe_ok_append(pre: RaftState, post: RaftState, x: LogIdOf)
        requires
            pre.probe_ok(), pre.log_ids.wf(),
            crate::ports::openraft::coupling::view::appended_view(pre.log_ids, post.log_ids, x),
            post.purge_upto == pre.purge_upto, post.log_ids.purged == pre.log_ids.purged,
            pre.log_ids.last_spec() matches Some(l) ==> crate::ports::openraft::coupling::quorum::p_ge(x.leader_id, l.leader_id),
        ensures post.probe_ok(),
    {
        reveal(LogIdList::wf);
        reveal(probe_ok_of);
        reveal(crate::ports::openraft::coupling::view::appended_view);
        broadcast use vstd::laws_cmp::group_laws_cmp;
        assert(vstd::laws_cmp::obeys_cmp::<u64>());
        crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
        let (l0, l1) = (pre.log_ids, post.log_ids);
        lemma_at_view_last(l0);
        assert forall|a: int, b: int| #![trigger l1.at_view(a), l1.at_view(b)]
            0 <= a < b && l1.at_view(a) is Some && l1.at_view(b) is Some
            implies crate::ports::openraft::coupling::quorum::p_ge(l1.at_view(b).unwrap().leader_id, l1.at_view(a).unwrap().leader_id) by {
            if b > x.index as int { assert(l1.at_view(b) is None); }
            match l0.last_spec() {
                None => {}
                Some(l) => {
                    if b <= l.index as int {
                        assert(l1.at_view(a) == l0.at_view(a) && l1.at_view(b) == l0.at_view(b));
                    } else if a <= l.index as int {
                        assert(l1.at_view(a) == l0.at_view(a));
                        assert(l0.at_view(l.index as int) == Some(l));
                        if a < l.index as int { assert(crate::ports::openraft::coupling::quorum::p_ge(l.leader_id, l0.at_view(a).unwrap().leader_id)); }
                    }
                }
            }
        }
    }

    /// [contract audit, B row 15] The invariant states `probe_ok`: the purge target is a log id of the log (`snap_in`),
    /// and the shadow log's terms, which encode the leaders (`log_ids_agree`), do not decrease (`log_mono`).
    pub proof fn lemma_probe_ok(&self)
        requires
            self.log_ids.wf(), self.log_ids_agree(self.gview()), self.gate_log(self.gview()), self.log_mono(self.gview()), self.snap_in(), self.universe().finite(),
        ensures self.probe_ok(),
    {
        reveal(LogIdList::wf);
        reveal(probe_ok_of);
        broadcast use vstd::laws_cmp::group_laws_cmp;
        let l = self.log_ids;
        let g = replay(self.glog()).log;
        let u = self.universe();
        assert(keys_ascend(l.key_log_ids@));
        assert forall|a: int, b: int| #![trigger l.at_view(a), l.at_view(b)]
            0 <= a < b && l.at_view(a) is Some && l.at_view(b) is Some
            implies crate::ports::openraft::coupling::quorum::p_ge(l.at_view(b).unwrap().leader_id, l.at_view(a).unwrap().leader_id) by {
            lemma_at_view_holds(l, b);
            let lb = l.leader_at(b);
            assert(g[b - 1].term == enc(u, lb.term, lb.node_id) && u.contains(lb.node_id) && lb.term > 0);
            if a == 0 {
                assert(log_id_wf(u, l.at_view(0)));   // the initialization entry, at term 0
            } else {
                lemma_at_view_holds(l, a);
                let la = l.leader_at(a);
                assert(g[a - 1].term == enc(u, la.term, la.node_id) && u.contains(la.node_id));
                assert(g[a - 1].term <= g[b - 1].term);
                lemma_enc_order(u, la.term, la.node_id, lb.term, lb.node_id);
            }
        }
    }
}

/// [contract audit, B row 15] `RaftState::probe_ok` on the two fields it reads.
#[verifier::opaque]
pub open spec fn probe_ok_of(l: LogIdList<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf>, purge_upto: Option<LogIdOf>) -> bool {
    &&& match purge_upto {
            None => l.purged is None,
            Some(u) => match l.purged { Some(p) => p.index <= u.index, None => true },
        }
    &&& forall|a: int, b: int| #![trigger l.at_view(a), l.at_view(b)]
            0 <= a < b && l.at_view(a) is Some && l.at_view(b) is Some
            ==> crate::ports::openraft::coupling::quorum::p_ge(l.at_view(b).unwrap().leader_id, l.at_view(a).unwrap().leader_id)
}

/// [O4-7] The instants' order: `a` before `b`.
pub open spec fn ilt(a: crate::ports::openraft::type_config::alias::InstantOf, b: crate::ports::openraft::type_config::alias::InstantOf) -> bool {
    crate::ports::openraft::shims::verus_glue::instant_cmp(a, b) == core::cmp::Ordering::Less
}

/// [replay's shape, `replay_shape_inv`] The log's terms do not decrease.
pub open spec fn log_order(s: LState) -> bool {
    forall|i: int, j: int| #![trigger s.log[i], s.log[j]] 0 <= i < j < s.log.len() ==> s.log[i].term <= s.log[j].term
}

/// [replay's shape, `replay_shape_inv`] The durable prefix lies within the log, and every entry's term is at least 1.
pub open spec fn gate_shape(s: LState) -> bool {
    &&& 0 <= s.durable_len <= s.log.len()
    &&& forall|p: int| #![trigger s.log[p]] 0 <= p < s.log.len() ==> s.log[p].term >= 1
}

/// α: the spec state `LState`, field by field from the code (`[code]`: executable fields, read through the K
/// constants, the universe and `gc`) or from the replay of the ghost log (`[replay]`: the fields the code does not
/// determine; `Engine::replay_fields_inv` ties them to the code). `theory/contract-framework.md` §8.4.
pub open spec fn state_view(state: RaftState, leader: LeaderState, candidate: CandidateState) -> LState {
    view_with_role(state, role_view(leader, candidate))
}

/// α at a given role (a handler sees the leader, not the Engine's role fields).
pub open spec fn view_with_role(state: RaftState, role: LServerRole) -> LState {
    let g = state.gs;
    LState {
        current_term: state.term_view(),   // [code]
        role: role,   // [code]
        has_voted: replay(state.glog()).has_voted,   // [replay]
        voted_for: replay(state.glog()).voted_for,   // [replay]
        log: replay(state.glog()).log,   // [replay]
        commit_index: state.commit_view(),   // [code]
        votes_granted: replay(state.glog()).votes_granted,   // [replay]
        match_index: replay(state.glog()).match_index,   // [replay]
        next_index: replay(state.glog()).next_index,   // [replay]
        pending_reads: replay(state.glog()).pending_reads,   // [replay]
        served_ctxs: replay(state.glog()).served_ctxs,   // [replay]
        config: state.active_conf().0,   // [code] [O8-3] the effective membership (coupling.md §2.13)
        outgoing: state.active_conf().1,   // [code]
        conf_index: state.eff_index(),   // [code]
        conf_committed: state.com_index(),   // [code] [S9 §4f] openraft's committed membership
        accepted: replay(state.glog()).accepted,   // [replay]
        durable_len: replay(state.glog()).durable_len,   // [replay]
        sent_len: replay(state.glog()).sent_len,   // [replay]
    }
}

// ---------------------------------------------------------------
// The invariant
// ---------------------------------------------------------------

impl Engine {
    /// The gate's static part and the constants (K1): a finite universe holding this node, every node a
    /// voter (static voters), the spec's ids the ranks.
    pub(crate) open spec fn universe_ok(&self) -> bool {
        let u = self.state.universe();
        let c = self.state.gc();
        &&& u.finite()
        &&& u.len() <= u64::MAX   // [O4-3] (K1) a rank fits a u64 (the spec's `match_index` keys)
        &&& u.contains(self.config.id)
        &&& c.servers == Set::<int>::range(0, u.len() as int)
        &&& c.init_config.subset_of(c.servers) && c.init_config.len() > 0 && c.init_config.finite()   // [O8-4] the initial configuration: a non-empty set of nodes of the universe (K1; was every node)
        &&& c.conf_eager   // [S9] openraft's configuration is used at once
        &&& c.my_id == rank(u, self.config.id)
        &&& u.contains(self.state.vote.data.leader_id.node_id)
    }

    pub(crate) open spec fn alpha(&self) -> LState {
        state_view(self.state, self.leader, self.candidate)
    }

    /// The ghost log replays to the view.
    pub(crate) open spec fn coupled(&self) -> bool {
        replay(self.state.glog()) == self.alpha()
    }

    /// E1: every message command in the output queue is recorded in the ghost log.
    pub(crate) open spec fn wire_ok(&self) -> bool {
        forall|i: int| #![trigger self.output.commands@[i]] 0 <= i < self.output.commands@.len() ==>
            cmd_ok(self.state.universe(), self.state.glog(), self.output.commands@[i])
    }

    /// [O10-13] A queued reply's binding under its condition: an append reply is a recorded or owed `AppendResponse`
    /// of its value at some vote (the term the reply carries is the request's, which the queue does not keep); a
    /// vote reply is the recorded or owed `VoteResponse` of its value. Snapshot and initialize replies are outside
    /// the binding (their messages have no recorded clause yet).
    pub(crate) open spec fn resp_bound(&self, when: Option<Condition>, resp: Respond) -> bool {
        Engine::resp_bound_at(self.state.gs.tl@@, self.state.universe(), self.state.gc(), when, resp)
    }

    /// [O10-13] The binding over its arguments (the ticket history, the universe, the constants): a step that keeps
    /// them keeps the binding by equality of arguments, whatever else it changed.
    pub(crate) open spec fn reply_bound_when_at(tl: crate::ports::openraft::coupling::tickets::TLog, when: Option<Condition>, m: LRaftMessage) -> bool {
        match when {
            None => crate::ports::openraft::coupling::tickets::raw_recorded(tl, m),
            Some(Condition::IOFlushed { io_id }) => crate::ports::openraft::coupling::tickets::raw_recorded(tl, m) || crate::ports::openraft::coupling::gstate::tl_owed_by(tl, Some(io_id), m),
            Some(_) => recorded(crate::ports::openraft::coupling::tickets::view(tl), m),
        }
    }

    pub(crate) open spec fn resp_bound_at(tl: crate::ports::openraft::coupling::tickets::TLog, u: Set<u64>, c: LConstants, when: Option<Condition>, resp: Respond) -> bool {
        match resp {
            Respond::AppendEntries(vs) => exists|v: VoteOf| #![auto] Engine::reply_bound_when_at(tl, when, ae_reply_view(u, c.my_id, v, vs.value)),
            // [OCH-11] a vote reply; or a Pre-Vote reply, which is the same Rust value read as the spec's share message
            // (`prevote_resp_view`), queued with no condition and recorded in the log by its request's step
            Respond::Vote(vs) => Engine::reply_bound_when_at(tl, when, vote_resp_view(u, vs.value, c.my_id))
                || (when is None && recorded(crate::ports::openraft::coupling::tickets::view(tl), prevote_resp_view(u, vs.value))),
            _ => true,
        }
    }

    /// [O10-13] Every reply in the command queue, and every reply waiting on a log io, is bound. Opaque: one atom in
    /// every step's context; the lemmas below reveal it.
    #[verifier::opaque]
    pub(crate) open spec fn resp_ok_at(tl: crate::ports::openraft::coupling::tickets::TLog, u: Set<u64>, c: LConstants, cmds: Seq<Command>, pend: Seq<crate::ports::openraft::engine::respond_command::PendingRespond<crate::ports::openraft::raft_state::IOId>>) -> bool {
        &&& forall|i: int| 0 <= i < cmds.len() ==> (match #[trigger] cmds[i] { Command::Respond { when, resp } => Engine::resp_bound_at(tl, u, c, when, resp), _ => true })
        &&& forall|j: int| 0 <= j < pend.len() ==> Engine::resp_bound_at(tl, u, c, Some(Condition::IOFlushed { io_id: (#[trigger] pend[j]).wait_for }), pend[j].respond)
    }

    pub(crate) open spec fn resp_ok(&self) -> bool {
        Engine::resp_ok_at(self.state.gs.tl@@, self.state.universe(), self.state.gc(), self.output.commands@, self.output.pending_responds.on_log_io@)
    }

    /// [O10-13] The last queued command is a reply, bound at this state.
    pub(crate) open spec fn last_resp_bound(&self) -> bool {
        self.output.commands@.len() > 0 && (self.output.commands@.last() matches Command::Respond { when, resp } && self.resp_bound(when, resp))
    }

    /// [O10-13] The output frame of a step that may queue one reply, last: nothing else is new, and the reply is
    /// bound at `e` (the engine right after the push).
    pub(crate) open spec fn out_frame_resp(pre: Engine, e: Engine) -> bool {
        ||| out_frame(pre.output, e.output)
        ||| out_frame_but_last(pre.output, e.output) && e.last_resp_bound()
    }

    /// [O10-13] A reply's binding reads the ticket history, the universe and the constants only.
    pub(crate) proof fn lemma_resp_bound_same_tl(a: Engine, b: Engine, when: Option<Condition>, resp: Respond)
        requires a.resp_bound(when, resp), b.state.gs.tl == a.state.gs.tl, b.state.universe() == a.state.universe(), b.state.gc() == a.state.gc(),
        ensures b.resp_bound(when, resp),
    {
        let u = a.state.universe();
        let me = a.state.gc().my_id;
        assert(b.state.glog() == a.state.glog());
        match resp {
            Respond::AppendEntries(vs) => {
                let v = choose|v: VoteOf| #![auto] a.reply_bound_when(when, ae_reply_view(u, me, v, vs.value));
                assert(b.reply_bound_when(when, ae_reply_view(u, me, v, vs.value)));
            }
            Respond::Vote(vs) => {}   // [OCH-11] either disjunct reads the ticket history only
            _ => {}
        }
    }

    /// [O10-13] `resp_ok` across a step: the output moved by `out_frame_resp` at `e` (the ticket history still the
    /// step's start), the ticket history then moved by ticket operations to `post`.
    pub(crate) proof fn lemma_resp_ok_step(pre: Engine, e: Engine, post: Engine)
        requires
            pre.resp_ok(),
            Engine::out_frame_resp(pre, e),
            e.state.gs.tl == pre.state.gs.tl, e.state.universe() == pre.state.universe(), e.state.gc() == pre.state.gc(),
            post.output == e.output,
            post.state.universe() == pre.state.universe(), post.state.gc() == pre.state.gc(),
            RaftState::raw_grows(&pre.state, &post.state), RaftState::bounds_kept(&pre.state, &post.state),
            pre.state.glog().is_prefix_of(post.state.glog()),
        ensures post.resp_ok(),
    {
        if out_frame(pre.output, e.output) {
            Engine::lemma_resp_ok_kept(pre, post);
        } else {
            match e.output.commands@.last() {
                Command::Respond { when, resp } => {
                    Engine::lemma_resp_bound_same_tl(e, pre, when, resp);
                    Engine::lemma_resp_bound_kept(pre, post, when, resp);
                }
                _ => {}
            }
            Engine::lemma_resp_ok_push(pre, post);
        }
    }

    /// [O10-13] One reply pushed last is `out_frame_but_last`.
    pub(crate) proof fn lemma_out_frame_push_last(a: EngineOutput, b: EngineOutput)
        requires b.commands@.len() == a.commands@.len() + 1, b.commands@.last() is Respond,
            forall|i: int| 0 <= i < a.commands@.len() ==> b.commands@[i] == #[trigger] a.commands@[i],
            b.pending_responds == a.pending_responds,
        ensures out_frame_but_last(a, b),
    {
        assert forall|i: int| #![trigger b.commands@[i]] 0 <= i < b.commands@.len() - 1 && (is_msg_cmd(b.commands@[i]) || b.commands@[i] is Respond) implies
            exists|j: int| #![trigger a.commands@[j]] 0 <= j < a.commands@.len() && a.commands@[j] == b.commands@[i] by {
            assert(a.commands@[i] == b.commands@[i]);
        }
    }

    /// [O10-13] The host's move of a queued reply into the pending queue (`pop_command` then `postpone_command`)
    /// keeps the binding: the reply waits on the io its condition named.
    pub(crate) proof fn lemma_resp_ok_postpone(pre: Engine, post: Engine)
        requires
            pre.resp_ok(),
            pre.output.commands@.len() > 0,
            pre.output.commands@[0] matches Command::Respond { when: Some(Condition::IOFlushed { .. }), .. },
            post.state == pre.state,
            post.output.commands@ == pre.output.commands@.skip(1),
            ({ let c = pre.output.commands@[0]; c matches Command::Respond { when: Some(Condition::IOFlushed { io_id }), resp }
                && post.output.pending_responds.on_log_io@ == pre.output.pending_responds.on_log_io@.push(crate::ports::openraft::engine::respond_command::PendingRespond { wait_for: io_id, respond: resp }) }),
        ensures post.resp_ok(),
    {
        reveal(Engine::resp_ok_at);
        assert forall|i: int| 0 <= i < post.output.commands@.len() implies (match #[trigger] post.output.commands@[i] { Command::Respond { when, resp } => post.resp_bound(when, resp), _ => true }) by {
            assert(post.output.commands@[i] == pre.output.commands@[i + 1]);
        }
        let pend = post.output.pending_responds.on_log_io@;
        let pend0 = pre.output.pending_responds.on_log_io@;
        assert forall|j: int| 0 <= j < pend.len() implies post.resp_bound(Some(Condition::IOFlushed { io_id: (#[trigger] pend[j]).wait_for }), pend[j].respond) by {
            if j < pend0.len() { assert(pend[j] == pend0[j]); }
            else { assert(pend[j] == pend.last()); }
        }
    }

    /// [O10-13] The host's pop of a command that is no reply keeps the binding.
    pub(crate) proof fn lemma_resp_ok_pop(pre: Engine, post: Engine)
        requires
            pre.resp_ok(),
            pre.output.commands@.len() > 0,
            post.state == pre.state,
            post.output.commands@ == pre.output.commands@.skip(1),
            post.output.pending_responds == pre.output.pending_responds,
        ensures post.resp_ok(),
    {
        reveal(Engine::resp_ok_at);
        assert forall|i: int| 0 <= i < post.output.commands@.len() implies (match #[trigger] post.output.commands@[i] { Command::Respond { when, resp } => post.resp_bound(when, resp), _ => true }) by {
            assert(post.output.commands@[i] == pre.output.commands@[i + 1]);
        }
    }

    /// [O10-13] A reply bound before a step is bound after it: the ghost log is unchanged or moved by ticket
    /// operations (`tick_post`), and the view only grew.
    pub(crate) proof fn lemma_resp_bound_kept(pre: Engine, post: Engine, when: Option<Condition>, resp: Respond)
        requires
            pre.resp_bound(when, resp),
            post.state.universe() == pre.state.universe(), post.state.gc() == pre.state.gc(),
            RaftState::raw_grows(&pre.state, &post.state), RaftState::bounds_kept(&pre.state, &post.state),
            pre.state.glog().is_prefix_of(post.state.glog()),
        ensures post.resp_bound(when, resp),
    {
        let u = pre.state.universe();
        let me = pre.state.gc().my_id;
        match resp {
            Respond::AppendEntries(vs) => {
                let v = choose|v: VoteOf| #![auto] pre.reply_bound_when(when, ae_reply_view(u, me, v, vs.value));
                Engine::lemma_reply_bound_when_kept(pre, post, when, ae_reply_view(u, me, v, vs.value));
            }
            Respond::Vote(vs) => {
                if pre.reply_bound_when(when, vote_resp_view(u, vs.value, me)) {
                    Engine::lemma_reply_bound_when_kept(pre, post, when, vote_resp_view(u, vs.value, me));
                } else {
                    // [OCH-11] a Pre-Vote reply: recorded in the log, which only grew
                    crate::ports::openraft::coupling::gstate::lemma_recorded_prefix(pre.state.glog(), post.state.glog(), prevote_resp_view(u, vs.value));
                }
            }
            _ => {}
        }
    }

    pub(crate) proof fn lemma_reply_bound_when_kept(pre: Engine, post: Engine, when: Option<Condition>, m: LRaftMessage)
        requires
            pre.reply_bound_when(when, m),
            RaftState::raw_grows(&pre.state, &post.state), RaftState::bounds_kept(&pre.state, &post.state),
            pre.state.glog().is_prefix_of(post.state.glog()),
        ensures post.reply_bound_when(when, m),
    {
        match when {
            None => {}
            Some(Condition::IOFlushed { io_id }) => {}
            Some(_) => { lemma_recorded_prefix(pre.state.glog(), post.state.glog(), m); }
        }
    }

    /// [O10-13] A step that leaves the ghost log alone keeps every bound trivially.
    pub(crate) proof fn lemma_same_tl_grows(pre: Engine, post: Engine)
        requires post.state.gs.tl == pre.state.gs.tl,
        ensures RaftState::raw_grows(&pre.state, &post.state), RaftState::bounds_kept(&pre.state, &post.state),
    {
    }

    /// [O10-13] `resp_ok` across a step that queued no reply (`out_frame`).
    pub(crate) proof fn lemma_resp_ok_kept(pre: Engine, post: Engine)
        requires
            pre.resp_ok(),
            post.state.universe() == pre.state.universe(), post.state.gc() == pre.state.gc(),
            RaftState::raw_grows(&pre.state, &post.state), RaftState::bounds_kept(&pre.state, &post.state),
            pre.state.glog().is_prefix_of(post.state.glog()),
            out_frame0(pre.output, post.output),
        ensures post.resp_ok(),
    {
        reveal(Engine::resp_ok_at);
        assert forall|i: int| 0 <= i < post.output.commands@.len() implies (match #[trigger] post.output.commands@[i] { Command::Respond { when, resp } => post.resp_bound(when, resp), _ => true }) by {
            if post.output.commands@[i] is Respond {
                let j = choose|j: int| #![trigger pre.output.commands@[j]] 0 <= j < pre.output.commands@.len() && pre.output.commands@[j] == post.output.commands@[i];
                match post.output.commands@[i] { Command::Respond { when, resp } => { Engine::lemma_resp_bound_kept(pre, post, when, resp); }, _ => {} }
            }
        }
        let pend = post.output.pending_responds.on_log_io@;
        assert forall|j: int| 0 <= j < pend.len() implies post.resp_bound(Some(Condition::IOFlushed { io_id: (#[trigger] pend[j]).wait_for }), pend[j].respond) by {
            Engine::lemma_resp_bound_kept(pre, post, Some(Condition::IOFlushed { io_id: pend[j].wait_for }), pend[j].respond);
        }
    }

    /// [O10-13] `resp_ok` across a step that queued one reply, last, and bound it.
    pub(crate) proof fn lemma_resp_ok_push(pre: Engine, post: Engine)
        requires
            pre.resp_ok(),
            post.state.universe() == pre.state.universe(), post.state.gc() == pre.state.gc(),
            RaftState::raw_grows(&pre.state, &post.state), RaftState::bounds_kept(&pre.state, &post.state),
            pre.state.glog().is_prefix_of(post.state.glog()),
            out_frame_but_last(pre.output, post.output),
            ({ let c = post.output.commands@.last(); c matches Command::Respond { when, resp } && post.resp_bound(when, resp) }),
        ensures post.resp_ok(),
    {
        reveal(Engine::resp_ok_at);
        let n = post.output.commands@.len() - 1;
        assert forall|i: int| 0 <= i < post.output.commands@.len() implies (match #[trigger] post.output.commands@[i] { Command::Respond { when, resp } => post.resp_bound(when, resp), _ => true }) by {
            if i < n && post.output.commands@[i] is Respond {
                let j = choose|j: int| #![trigger pre.output.commands@[j]] 0 <= j < pre.output.commands@.len() && pre.output.commands@[j] == post.output.commands@[i];
                match post.output.commands@[i] { Command::Respond { when, resp } => { Engine::lemma_resp_bound_kept(pre, post, when, resp); }, _ => {} }
            }
        }
        let pend = post.output.pending_responds.on_log_io@;
        assert forall|j: int| 0 <= j < pend.len() implies post.resp_bound(Some(Condition::IOFlushed { io_id: (#[trigger] pend[j]).wait_for }), pend[j].respond) by {
            Engine::lemma_resp_bound_kept(pre, post, Some(Condition::IOFlushed { io_id: pend[j].wait_for }), pend[j].respond);
        }
    }

    /// [O10-13] `resp_ok` across a step whose one new command, last, is no reply (a message command the step sends):
    /// every earlier reply was queued before.
    pub(crate) proof fn lemma_resp_ok_kept_but_last_cmd(pre: Engine, post: Engine)
        requires
            pre.resp_ok(),
            post.state.universe() == pre.state.universe(), post.state.gc() == pre.state.gc(),
            RaftState::raw_grows(&pre.state, &post.state), RaftState::bounds_kept(&pre.state, &post.state),
            pre.state.glog().is_prefix_of(post.state.glog()),
            post.output.pending_responds == pre.output.pending_responds,
            post.output.commands@.len() > 0, !(post.output.commands@.last() is Respond),
            forall|i: int| #![trigger post.output.commands@[i]] 0 <= i < post.output.commands@.len() - 1 && post.output.commands@[i] is Respond ==>
                exists|j: int| #![trigger pre.output.commands@[j]] 0 <= j < pre.output.commands@.len() && pre.output.commands@[j] == post.output.commands@[i],
        ensures post.resp_ok(),
    {
        reveal(Engine::resp_ok_at);
        let n = post.output.commands@.len() - 1;
        assert forall|i: int| 0 <= i < post.output.commands@.len() implies (match #[trigger] post.output.commands@[i] { Command::Respond { when, resp } => post.resp_bound(when, resp), _ => true }) by {
            if i < n && post.output.commands@[i] is Respond {
                let j = choose|j: int| #![trigger pre.output.commands@[j]] 0 <= j < pre.output.commands@.len() && pre.output.commands@[j] == post.output.commands@[i];
                match post.output.commands@[i] { Command::Respond { when, resp } => { Engine::lemma_resp_bound_kept(pre, post, when, resp); }, _ => {} }
            }
        }
        let pend = post.output.pending_responds.on_log_io@;
        assert forall|j: int| 0 <= j < pend.len() implies post.resp_bound(Some(Condition::IOFlushed { io_id: (#[trigger] pend[j]).wait_for }), pend[j].respond) by {
            Engine::lemma_resp_bound_kept(pre, post, Some(Condition::IOFlushed { io_id: pend[j].wait_for }), pend[j].respond);
        }
    }

    /// [O10-13] The theorem at the host's release: a reply waiting on a log io the host has flushed is a message in
    /// the raw history (what `send_satisfied_responds` relies on: the host sends a pending reply only once its io
    /// is at or below the flushed cursor, `pop_if_satisfied`).
    pub(crate) proof fn theorem_respond_release(&self, p: crate::ports::openraft::engine::respond_command::PendingRespond<crate::ports::openraft::raft_state::IOId>)
        requires
            self.inv(),   // [OCH-12] quietness is the invariant's
            self.output.pending_responds.on_log_io@.contains(p),
            crate::ports::openraft::coupling::tickets::releasable(Some(p.wait_for), self.state.flushed_now()),
        ensures match p.respond {
            Respond::AppendEntries(vs) => exists|v: VoteOf| #![auto] crate::ports::openraft::coupling::tickets::raw_recorded(self.state.gs.tl@@, ae_reply_view(self.state.universe(), self.state.gc().my_id, v, vs.value)),
            Respond::Vote(vs) => crate::ports::openraft::coupling::tickets::raw_recorded(self.state.gs.tl@@, vote_resp_view(self.state.universe(), vs.value, self.state.gc().my_id)),
            _ => true,
        },
    {
        reveal(Engine::resp_ok_at);
        assert(self.state.quiet()) by { reveal(Engine::wf); reveal(RaftState::wf); }   // [OCH-12]
        let pend = self.output.pending_responds.on_log_io@;
        let j = choose|j: int| 0 <= j < pend.len() && pend[j] == p;
        let when = Some(Condition::IOFlushed { io_id: p.wait_for });
        assert(self.resp_bound(when, p.respond));
        match p.respond {
            Respond::AppendEntries(vs) => {
                let v = choose|v: VoteOf| #![auto] self.reply_bound_when(when, ae_reply_view(self.state.universe(), self.state.gc().my_id, v, vs.value));
                RaftState::lemma_bound_released(self.state, Some(p.wait_for), ae_reply_view(self.state.universe(), self.state.gc().my_id, v, vs.value));
            }
            Respond::Vote(vs) => { RaftState::lemma_bound_released(self.state, Some(p.wait_for), vote_resp_view(self.state.universe(), vs.value, self.state.gc().my_id)); }
            _ => {}
        }
    }

    /// [OCH-10] What a released reply is: its message is in the raw history (the conclusion of
    /// `theorem_respond_release`, by the reply's kind).
    pub(crate) open spec fn released_msg(&self, resp: Respond) -> bool {
        match resp {
            Respond::AppendEntries(vs) => exists|v: VoteOf| #![auto] crate::ports::openraft::coupling::tickets::raw_recorded(self.state.gs.tl@@, ae_reply_view(self.state.universe(), self.state.gc().my_id, v, vs.value)),
            Respond::Vote(vs) => crate::ports::openraft::coupling::tickets::raw_recorded(self.state.gs.tl@@, vote_resp_view(self.state.universe(), vs.value, self.state.gc().my_id)),
            _ => true,
        }
    }

    /// [OCH-10] IOMatch at the exit of the deferred replies: the first `k` replies of the log-io queue left, each
    /// with its io at or below the flushed cursor (`releasable`), and each a message of the raw history ([OCH-12]
    /// in every state of the invariant: quietness is part of it).
    pub(crate) open spec fn taken_ok(&self, k: int) -> bool {
        let p0 = self.output.pending_responds.on_log_io@;
        &&& 0 <= k <= p0.len()
        &&& forall|j: int| #![trigger p0[j]] 0 <= j < k ==>
                crate::ports::openraft::coupling::tickets::releasable(Some(p0[j].wait_for), self.state.flushed_now())
                && self.released_msg(p0[j].respond)
    }

    /// [OCH-10] Taking replies off the front of the pending queues keeps the invariant: the replies that stay
    /// were bound before, and nothing else reads the queues.
    pub(crate) proof fn lemma_inv_pend_taken(pre: Engine, post: Engine, k: int)
        requires
            pre.inv(),
            post == (Engine { output: EngineOutput { pending_responds: post.output.pending_responds, ..pre.output }, ..pre }),
            0 <= k <= pre.output.pending_responds.on_log_io@.len(),
            post.output.pending_responds.on_log_io@ == pre.output.pending_responds.on_log_io@.skip(k),
        ensures
            post.inv(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        assert(post.alpha() == pre.alpha());
        assert(post.wire_ok());
        assert(post.resp_ok()) by {
            reveal(Engine::resp_ok_at);
            let p0 = pre.output.pending_responds.on_log_io@;
            let p1 = post.output.pending_responds.on_log_io@;
            assert forall|j: int| 0 <= j < p1.len() implies post.resp_bound(Some(Condition::IOFlushed { io_id: (#[trigger] p1[j]).wait_for }), p1[j].respond) by {
                assert(p1[j] == p0[j + k]);
            }
        }
    }

    /// [OCH-10] The replies taken are released: from `pop_if_satisfied`'s order to `releasable`, and
    /// `theorem_respond_release` for each.
    pub(crate) proof fn lemma_taken_ok(&self, k: int)
        requires
            self.inv(),
            0 <= k <= self.output.pending_responds.on_log_io@.len(),
            self.state.io_state.log_progress.flushed is Some,
            forall|j: int| #![trigger self.output.pending_responds.on_log_io@[j]] 0 <= j < k ==>
                (<crate::ports::openraft::raft_state::IOId as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&self.state.io_state.log_progress.flushed.unwrap(), &self.output.pending_responds.on_log_io@[j].wait_for)
                    matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal)),
        ensures self.taken_ok(k),
    {
        let p0 = self.output.pending_responds.on_log_io@;
        let f = self.state.io_state.log_progress.flushed.unwrap();
        assert forall|j: int| #![trigger p0[j]] 0 <= j < k implies
            crate::ports::openraft::coupling::tickets::releasable(Some(p0[j].wait_for), self.state.flushed_now())
            && self.released_msg(p0[j].respond) by {
            crate::ports::openraft::shims::verus_glue::lemma_io_id_order(f, p0[j].wait_for);
            crate::ports::openraft::shims::verus_glue::lemma_io_id_order(p0[j].wait_for, f);
            crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
            assert(crate::ports::openraft::coupling::tickets::io_le(p0[j].wait_for, f));
            assert(p0.contains(p0[j]));
            self.theorem_respond_release(p0[j]);
        }
    }

    /// Every entry point requires and ensures it (§3; conjuncts are added step by step: O4-2 ..).
    pub(crate) open spec fn inv(&self) -> bool {
        &&& self.wf()
        &&& self.inv_g()
        &&& self.noop_in(self.state.gview())   // [O4-7] the leader's blank entry is in its log
    }

    /// [contract audit, B row 23] Under the invariant a voter of the effective membership is one of its nodes
    /// (`mem_ok`'s memberships are `mem_wf`).
    pub(crate) proof fn lemma_inv_voter_member(&self, id: u64)
        requires self.inv_g1(),
        ensures self.state.voter_noded(id),
            crate::ports::openraft::coupling::member::voters_noded(crate::ports::openraft::coupling::member::eff_mem(self.state)),   // [contract audit, B row 13]
    {
        self.state.lemma_voter_member(id, self.state.gview());
        self.state.lemma_eff_voters_noded(self.state.gview());
    }

    /// [contract audit, B row 31] Under the invariant a node of the effective membership, or a voter of the committed
    /// one, holds a log (a campaigner is one: `candidate_wf`).
    pub(crate) proof fn lemma_inv_member_holds_log(&self, id: u64)
        requires self.inv_g1(),
            self.state.membership_state.contains_spec(id) || (*self.state.membership_state.committed).membership.is_voter_spec(id),
        ensures self.state.log_ids.last_spec() is Some,
    {
        self.state.lemma_member_holds_log(id, self.state.gview());
    }

    /// [contract audit, B row 15] The invariant gives `probe_ok` (`next_send`'s probe range).
    pub(crate) proof fn lemma_inv_probe_ok(&self)
        requires self.inv_g1(), self.wf(),
        ensures self.state.probe_ok(),
    {
        reveal(Engine::wf);
        reveal(RaftState::wf);
        self.state.lemma_probe_ok();
    }

    /// [O4-7] The leader's blank entry (`noop_log_id`, the floor of its read index): an id of its vote's leader, in
    /// the shadow log at the current term, or (between the election and the blank's append) at the next index.
    pub(crate) open spec fn noop_e(&self, s: LState) -> bool {
        self.leader is Some ==> {
            let n = self.leader.unwrap().noop_log_id;
            let g = s.log;
            &&& n.leader_id == self.state.vote.data.leader_id
            &&& 1 <= n.index as int <= g.len() + 1
            &&& (n.index as int) <= g.len() ==> g[n.index as int - 1].term == self.state.term_view()
        }
    }

    /// [O4-7] The leader's read clock (§2.11): a node whose clock entry is past a pending read's key acknowledged that
    /// read ([O8-3d] per entry, a learner's too: a membership change may promote it, keeping its clock).
    pub(crate) open spec fn clock_ok(&self, s: LState) -> bool {
        self.leader is Some ==> {
            let cp = self.leader.unwrap().clock_progress;
            let rs = s.pending_reads;
            let ks = self.state.gs.rkeys_g@;
            forall|p: int, t: int| #![trigger rs[p], cp.entries@[t]]
                0 <= p < rs.len() && 0 <= t < cp.entries@.len() && cp.entries@[t].val is Some && ilt(ks[rs[p].ctx], cp.entries@[t].val.unwrap())
                ==> rs[p].acks.contains(rank(self.state.universe(), cp.entries@[t].id))
        }
    }

    /// [O4-7] Outside a step, the leader's blank entry is in its log.
    pub(crate) open spec fn noop_in(&self, s: LState) -> bool {
        self.leader is Some ==> (self.leader.unwrap().noop_log_id.index as int) <= s.log.len()
    }

    /// The invariant's ghost part (it also holds in the middle of a step whose code has not restored `wf` yet).
    pub(crate) open spec fn inv_g(&self) -> bool {
        &&& self.inv_g0()
        &&& crate::ports::openraft::coupling::sends::sends_ok(self.state.glog(), self.state.gc())   // [O4-3] E1 for the streams (§2.7)
    }

    /// The invariant's ghost part but the streams' sends (it holds between a leader's change and its eager sends).
    pub(crate) open spec fn inv_g0(&self) -> bool {
        &&& self.inv_g1()
        &&& self.cc_vote_e(None)   // [O4-4 (d)] an older cluster commit leaves no commit owed
    }

    /// [O4-4 (d)] The invariant between `append_entries` and the carrier's commit step at the request's vote `v`.
    pub(crate) open spec fn inv_owed(&self, v: VoteOf) -> bool {
        &&& self.wf()
        &&& self.inv_g1()
        &&& self.noop_in(self.state.gview())   // [O4-7]
        &&& self.cc_vote_e(Some(v))
        &&& v == self.state.vote.data ==> self.pre_candidate is None   // [contract audit, B row 24] a request at the current vote was accepted: it closed the Pre-Vote round
        &&& crate::ports::openraft::coupling::sends::sends_ok(self.state.glog(), self.state.gc())
    }

    /// [O4-4 (d)] Nothing owed is less than something owed.
    pub(crate) proof fn lemma_inv_owed(&self, v: VoteOf)
        requires self.inv(), v == self.state.vote.data ==> self.pre_candidate is None,
        ensures self.inv_owed(v),
    {
    }

    /// The ghost invariant but the owed commit step.
    pub(crate) open spec fn inv_g1(&self) -> bool {
        &&& self.universe_ok()
        &&& self.state.log_ok()
        &&& fully_closed(self.state.glog())
        &&& self.coupled()
        &&& self.replay_fields_inv(self.state.gview())   // [StateMatch] the ties, here only
        &&& self.replay_shape_inv(self.state.gview())
        &&& self.state.gate_ids()
        &&& self.state.mem_ids_in()   // [contract audit] the memberships' log ids are this log's
        &&& self.wire_ok()
        &&& self.roles_ok()
        &&& self.qs_inv()   // [O8-3c]
        &&& self.leader_ids_ok()
        &&& self.state.commit_in()
        &&& self.state.snap_in()   // [O4-5] the snapshot and the purge target
        &&& self.cc_e()   // [O4-4 (d)] the cluster commit lies in one log with the accepted id
        &&& self.lead_cc_e()   // [O4-4 (d)] a leader's own cluster commit is within its commit
        &&& self.resp_ok()   // [O10-13] every queued reply is bound
    }

    /// [O4-4 (d)] A leader's cluster commit of its own vote is at most its local commit (both move together,
    /// `try_commit_quorum_accepted`).
    pub(crate) open spec fn lead_cc_e(&self) -> bool {
        self.leader is Some ==> {
            &&& match self.state.io_state.cluster_committed.value {
                    Some(cc) => cc.committed_vote.leader_id == self.state.vote.data.leader_id
                        ==> !crate::ports::openraft::coupling::quorum::p_gt(cc.log_id, self.state.io_state.apply_progress.accepted),
                    None => true,
                }
        }
    }

    /// [O4-4 (d)] Not a leader: the cluster commit lies in one log with the accepted id (coupling.md §2.9).
    pub(crate) open spec fn cc_e(&self) -> bool {
        &&& self.state.cc_lid_le()
        &&& self.leader is None ==> self.state.cc_ok()
    }

    /// [O4-4 (d)] Not a leader: a cluster commit of a vote below the accepted io's leaves the accepted id at most the
    /// local commit, unless a commit step at the request's vote `owed` is still to come (between `append_entries` and
    /// the carrier's `update_committed`).
    pub(crate) open spec fn cc_vote_e(&self, owed: Option<VoteOf>) -> bool {
        self.leader is None ==> (self.state.cc_vote_ok() || owed == Some(self.state.vote.data))
    }

    /// [O4-4] A leader's accepted prefix is its log (`LBecomeLeader`, `LClientRequest`; its accepted io follows a step
    /// later, once its vote is committed); another node's is its accepted io (`acc_ok`).
    pub(crate) open spec fn acc_ok_e(&self, s: LState) -> bool {
        if self.leader is Some {
            &&& s.accepted == s.log.len()
            &&& self.state.lead_io_ok()   // [O4-4 (d)] its accepted io is of its vote and names its last log id
        } else { self.state.acc_ok(s) }
    }

    /// [O4-3] V2: what the leader's progress says a node (a voter or, [O8-3d], a learner: a membership change may
    /// promote it, keeping its matching) matches is a log id of the leader's log, and the spec knows at least as
    /// much: this node's own entry is durable that far, another node's `match_index` is at least that far. The value
    /// a quorum accepted is a log id of the log too.
    pub(crate) open spec fn leader_ok(&self, s: LState) -> bool {
        &&& self.leader_ids_ok()
        &&& self.leader_durable_ok(s)
        &&& self.leader_match_ok(s)
        &&& self.leader_held_ok(s)
    }

    /// [`leader_ok`'s code part] Every matching, and the value a quorum accepted, is a log id of the leader's log.
    /// Reads no replay field.
    pub(crate) open spec fn leader_ids_ok(&self) -> bool {
        self.leader is Some ==> {
            let vp = self.leader.unwrap().progress;
            &&& forall|j: int| #![trigger vp.entries@[j]] 0 <= j < vp.entries@.len() && vp.entries@[j].matching is Some ==>
                    self.state.lid_in(vp.entries@[j].matching.unwrap())
            &&& vp.quorum_accepted is Some ==> self.state.lid_in(vp.quorum_accepted.unwrap())
        }
    }

    /// [`tie_durable_len`] The leader's own matching is at most the durable prefix. when: Leader; relation: le.
    pub(crate) open spec fn leader_durable_ok(&self, s: LState) -> bool {
        self.leader is Some ==> {
            let vp = self.leader.unwrap().progress;
            forall|j: int| #![trigger vp.entries@[j]] 0 <= j < vp.entries@.len() && vp.entries@[j].matching is Some ==>
                (vp.entries@[j].id == self.config.id ==> vp.entries@[j].matching.unwrap().index as int <= s.durable_len)
        }
    }

    /// [`tie_match_index`] Another node's matching is at most its `match_index`. when: Leader; relation: le.
    pub(crate) open spec fn leader_match_ok(&self, s: LState) -> bool {
        self.leader is Some ==> {
            let vp = self.leader.unwrap().progress;
            let u = self.state.universe();
            forall|j: int| #![trigger vp.entries@[j]] 0 <= j < vp.entries@.len() && vp.entries@[j].matching is Some ==> {
                let e = vp.entries@[j];
                let m = e.matching.unwrap();
                (e.id != self.config.id && u.contains(e.id)) ==> s.match_index.contains_key(rank(u, e.id) as u64)
                    && m.index <= s.match_index[rank(u, e.id) as u64]
            }
        }
    }

    /// [`tie_log`; O10-15, K row 34] A follower's matching is in the log, at its term. when: Leader; relation: eq
    /// at one position.
    pub(crate) open spec fn leader_held_ok(&self, s: LState) -> bool {
        self.leader is Some ==> {
            let vp = self.leader.unwrap().progress;
            forall|j: int| #![trigger vp.entries@[j]] 0 <= j < vp.entries@.len() && vp.entries@[j].matching is Some ==>
                (vp.entries@[j].id != self.config.id ==> crate::ports::openraft::coupling::stream::held_prev(self.state, Some(vp.entries@[j].matching.unwrap()), s))
        }
    }

    // ---------------------------------------------------------------
    // [StateMatch] The ties: what connects the fields `view_with_role` reads from the replay to the code
    // (`theory/contract-framework.md` §8.4). One per `[replay]` field, in the view's order.
    // ---------------------------------------------------------------

    /// when: -; relation: true. reason: `has_voted` has no clause of its own; it is the condition of `tie_voted_for`.
    pub(crate) open spec fn tie_has_voted(&self, s: LState) -> bool { true }

    /// `grant_ok`: the grant names the vote's node. when: `has_voted`; relation: eq.
    pub(crate) open spec fn tie_voted_for(&self, s: LState) -> bool { self.state.grant_ok(s) }

    /// - `log_ids_agree`: the length is the last index; the term of every held position. when: always; relation: eq, window-eq.
    /// - `log_term_bound`: terms at most the code's term. when: always; relation: le.
    /// - `mem_ok`: the membership state is the log's configuration entries. when: always; relation: eq at two positions, window.
    /// - `noop_e`: the leader's blank entry's term. when: Leader; relation: eq at one position.
    /// - `leader_held_ok`: a follower's matching is in the log at its term. when: Leader; relation: eq at one position.
    /// Named here, held elsewhere: `acc_ok`'s term clause (the term at the accepted index), under `tie_accepted`, from
    /// which it cannot be split; `noop_in`, which holds between steps only, in `inv`. The entries' values and the
    /// purged positions have no clause.
    pub(crate) open spec fn tie_log(&self, s: LState) -> bool {
        &&& self.state.log_ids_agree(s)
        &&& self.state.log_term_bound(s)
        &&& self.state.mem_ok(s)   // [O8-3] the membership state against the log
        &&& self.noop_e(s)   // [O4-7] the leader's blank entry
        &&& self.leader_held_ok(s)
    }

    /// `tally_ok`: this node's vote and every voter the candidate's progress marks granted. when: Candidate; relation: subset.
    pub(crate) open spec fn tie_votes_granted(&self, s: LState) -> bool { self.tally_ok(s) }

    /// `leader_match_ok`. when: Leader; relation: le.
    pub(crate) open spec fn tie_match_index(&self, s: LState) -> bool { self.leader_match_ok(s) }

    /// when: -; relation: true. reason: no clause connects `next_index` to the code (the leader's `Inflight` is not tied).
    pub(crate) open spec fn tie_next_index(&self, s: LState) -> bool { true }

    /// `clock_ok`: a node whose clock passed a read's key acknowledged it. when: Leader; relation: subset.
    pub(crate) open spec fn tie_pending_reads(&self, s: LState) -> bool { self.clock_ok(s) }

    /// when: -; relation: true. reason: the code keeps no record of the served contexts (`ctx_ok` bounds them by the
    /// AUX counter only, a shape clause).
    pub(crate) open spec fn tie_served_ctxs(&self, s: LState) -> bool { true }

    /// `acc_ok_e`: at a leader the log's length, elsewhere the accepted io's index (`acc_ok`). when: by role; relation: eq.
    /// It carries a code clause (`lead_io_ok`) and a clause about `log` (`acc_ok`'s term at the accepted index).
    pub(crate) open spec fn tie_accepted(&self, s: LState) -> bool { self.acc_ok_e(s) }

    /// `leader_durable_ok`. when: Leader; relation: le.
    pub(crate) open spec fn tie_durable_len(&self, s: LState) -> bool { self.leader_durable_ok(s) }

    /// when: -; relation: true. reason: no clause connects `sent_len` to the code.
    pub(crate) open spec fn tie_sent_len(&self, s: LState) -> bool { true }

    /// The ties, together: all the invariant says of the replay's fields against the code.
    pub(crate) open spec fn replay_fields_inv(&self, s: LState) -> bool {
        &&& self.tie_has_voted(s)
        &&& self.tie_voted_for(s)
        &&& self.tie_log(s)
        &&& self.tie_votes_granted(s)
        &&& self.tie_match_index(s)
        &&& self.tie_next_index(s)
        &&& self.tie_pending_reads(s)
        &&& self.tie_served_ctxs(s)
        &&& self.tie_accepted(s)
        &&& self.tie_durable_len(s)
        &&& self.tie_sent_len(s)
    }

    /// The replay's own shape (no executable field; rule 4): the log's order, the durable prefix inside the log and
    /// terms from 1, the read contexts against the AUX counter and keys.
    pub(crate) open spec fn replay_shape_inv(&self, s: LState) -> bool {
        &&& log_order(s)
        &&& gate_shape(s)
        &&& self.state.ctx_ok(s)   // [O4-7] the read contexts
    }

    /// [O8-3c] The quorum sets (was the static voters of boundary row 30): the candidate's and the leader's are the
    /// effective membership; the candidate's two copies of its quorum set are the same.
    pub(crate) open spec fn qs_inv(&self) -> bool {
        &&& self.candidate is Some ==> crate::ports::openraft::coupling::member::qs_ok(self.candidate.unwrap().progress.quorum_set, self.state)
                && self.candidate.unwrap().quorum_set == self.candidate.unwrap().progress.quorum_set
        &&& self.leader is Some ==> crate::ports::openraft::coupling::member::qs_ok(self.leader.unwrap().progress.quorum_set, self.state)
        &&& self.leader is Some ==> crate::ports::openraft::coupling::member::mem_same(*self.leader.unwrap().clock_progress.quorum_set, *self.leader.unwrap().progress.quorum_set)   // [O4-7] the read clock counts the same voters ([O8-3d] a copy: `rebuild_progresses` clones the membership twice)
    }

    /// [O4-Q] V1: the candidate's tally is in the spec's: its own vote, and every voter its progress marks granted
    /// (a node of the universe) at its rank.
    pub(crate) open spec fn tally_ok(&self, s: LState) -> bool {
        self.candidate is Some ==> {
            &&& s.votes_granted.contains(rank(self.state.universe(), self.config.id))
            &&& forall|n: u64| #[trigger] self.candidate.unwrap().progress.at_least(true).contains(n)
                    ==> self.state.universe().contains(n) && s.votes_granted.contains(rank(self.state.universe(), n))
        }
    }

    /// A leader's or a candidate's ballot is above term 0 (a campaign is at `T + 1`), and a leader's log holds at
    /// least the initialization entry (a member's membership comes from the log).
    pub(crate) open spec fn roles_ok(&self) -> bool {
        &&& (self.leader is Some || self.candidate is Some) ==> self.state.vote.data.leader_id.term > 0
        &&& self.leader is Some ==> self.state.log_ids.last_spec() is Some
        &&& self.leader is Some ==> self.state.vote.data.leader_id.node_id == self.config.id   // [O4-4] a leader leads its own ballot
        // [O4-6] a committed vote of this node above term 0 is a leader's (only `establish_leader` commits it; the
        // leader goes only with the vote). At term 0 it is `initialize`'s, with no leader (coupling.md §7).
        &&& (self.state.vote.data.committed && self.state.vote.data.leader_id.node_id == self.config.id
                && self.state.vote.data.leader_id.term > 0) ==> self.leader is Some
    }

    /// [K row 29] A vote request from the network is well formed: a candidate's (uncommitted) vote above term 0, from
    /// another node of the universe, with a well-formed last log id.
    pub(crate) open spec fn vote_req_ok(&self, req: VoteRequest) -> bool {
        let u = self.state.universe();
        &&& !req.vote.committed
        &&& req.vote.leader_id.term > 0
        &&& u.contains(req.vote.leader_id.node_id)
        &&& req.vote.leader_id.node_id != self.config.id
        &&& log_id_wf(u, req.last_log_id)
    }

    /// [K row 32] A vote response is well formed: from a node of the universe (this node's own vote arrives as a reply
    /// from itself, after its vote is saved: openraft's `run_save_vote`), its vote's node in the universe, and a vote naming this node at most this node's own vote, committed flag included (only this
    /// node makes and commits such votes, and its vote never decreases).
    pub(crate) open spec fn vote_resp_ok(&self, target: u64, resp: VoteResponse) -> bool {
        let u = self.state.universe();
        &&& u.contains(target)
        &&& u.contains(resp.vote.leader_id.node_id)
        &&& resp.vote.leader_id.node_id == self.config.id ==> crate::ports::openraft::shims::verus_glue::is_le(
                crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(resp.vote.leader_id, resp.vote.committed, self.state.vote.data.leader_id, self.state.vote.data.committed))
    }

    /// No new message across two steps.
    pub(crate) proof fn lemma_out_frame_trans(a: EngineOutput, b: EngineOutput, c: EngineOutput)
        requires out_frame(a, b), out_frame(b, c),
        ensures out_frame(a, c),
    {
        assert forall|i: int| #![trigger c.commands@[i]] 0 <= i < c.commands@.len() && (is_msg_cmd(c.commands@[i]) || c.commands@[i] is Respond) implies
            exists|j: int| #![trigger a.commands@[j]] 0 <= j < a.commands@.len() && a.commands@[j] == c.commands@[i] by {
            let jb = choose|j: int| #![trigger b.commands@[j]] 0 <= j < b.commands@.len() && b.commands@[j] == c.commands@[i];
            assert(is_msg_cmd(b.commands@[jb]) || b.commands@[jb] is Respond);
        }
    }

    /// [O10-13] `out_frame` then one queued reply.
    pub(crate) proof fn lemma_out_frame_but_last_trans(a: EngineOutput, b: EngineOutput, c: EngineOutput)
        requires out_frame0(a, b), out_frame_but_last(b, c),
        ensures out_frame_but_last(a, c),
    {
        assert forall|i: int| #![trigger c.commands@[i]] 0 <= i < c.commands@.len() - 1 && (is_msg_cmd(c.commands@[i]) || c.commands@[i] is Respond) implies
            exists|j: int| #![trigger a.commands@[j]] 0 <= j < a.commands@.len() && a.commands@[j] == c.commands@[i] by {
            let jb = choose|j: int| #![trigger b.commands@[j]] 0 <= j < b.commands@.len() && b.commands@[j] == c.commands@[i];
            assert(is_msg_cmd(b.commands@[jb]) || b.commands@[jb] is Respond);
        }
    }



    pub(crate) proof fn lemma_out_frame_refl(a: EngineOutput)
        ensures out_frame(a, a),
    {
    }

    /// E1 survives a step that outputs no new message and only extends the ghost log.
    pub(crate) proof fn lemma_wire_ok_frame(pre: Engine, post: Engine)
        requires
            pre.wire_ok(),
            out_frame0(pre.output, post.output),
            pre.state.glog().is_prefix_of(post.state.glog()),
            post.state.universe() == pre.state.universe(),
        ensures
            post.wire_ok(),
    {
        Engine::lemma_wire_ok_out(pre, post);
    }

    /// [O10-13] The same when the step queued one reply last (a reply is no message command).
    pub(crate) proof fn lemma_wire_ok_out(pre: Engine, post: Engine)
        requires
            pre.wire_ok(),
            out_frame0(pre.output, post.output) || out_frame_but_last(pre.output, post.output),
            pre.state.glog().is_prefix_of(post.state.glog()),
            post.state.universe() == pre.state.universe(),
        ensures
            post.wire_ok(),
    {
        let u = pre.state.universe();
        assert forall|i: int| 0 <= i < post.output.commands@.len() implies
            cmd_ok(u, post.state.glog(), #[trigger] post.output.commands@[i]) by {
            let cm = post.output.commands@[i];
            if is_msg_cmd(cm) {
                let j = choose|j: int| #![trigger pre.output.commands@[j]] 0 <= j < pre.output.commands@.len() && pre.output.commands@[j] == cm;
                assert(cmd_ok(u, pre.state.glog(), pre.output.commands@[j]));
                match cm { Command::SendVote { vote_req } => { lemma_recorded_prefix(pre.state.glog(), post.state.glog(), vote_req_view(u, vote_req)); }, _ => {} }
            }
        }
    }

    // ---- [A24] IOMatch's send half at a step (roadmap.md 0.10): what the Engine handed out during the step is what its
    // send record gained, and every component of it is recorded in the log, to its destination

    /// The step handed out some components `ws` (none: the record is as it was), each recorded in the view after it.
    /// The wrappers say which (`EngineOutput::hand_out`, a returned reply, the heartbeats); this is what every step
    /// states and what the run model reads. [A24, phase 2, step 3] Each is tagged with its physical message, and the
    /// gain holds every payload reading of each message it hands out (`wire::closed`).
    pub(crate) open spec fn sent_step(pre: Engine, post: Engine) -> bool {
        // [IOMatch at a step, the library's send half, among] the record only grew and every component it gained is
        // recorded in the log after the step, to its destination
        &&& crate::protocol::ghost_log_io::sent_among(pre.output.gsent@@, post.output.gsent@@,
                |w: crate::ports::openraft::coupling::wire::TIo| crate::ports::openraft_exec_bridge::recorded_to(post.state.glog(), w.0, w.1))
        // every payload reading of each message handed out is in the gain
        &&& crate::ports::openraft::coupling::wire::closed(pre.state.universe(), pre.state.gc().my_id, crate::protocol::ghost_log_io::gain(pre.output.gsent@@, post.output.gsent@@))
    }

    /// `sent_step` as the proofs use it: some gain `ws`, recorded and closed.
    pub(crate) open spec fn sent_parts(pre: Engine, post: Engine) -> bool {
        exists|ws: Seq<crate::ports::openraft::coupling::wire::TIo>| #![trigger crate::protocol::ghost_log_io::sent_gains(pre.output.gsent@@, post.output.gsent@@, ws)]
            crate::protocol::ghost_log_io::sent_gains(pre.output.gsent@@, post.output.gsent@@, ws) && crate::ports::openraft_exec_bridge::outs_recorded(post.state.glog(), crate::ports::openraft::coupling::wire::proj(ws))
            && crate::ports::openraft::coupling::wire::closed(pre.state.universe(), pre.state.gc().my_id, ws)
    }

    /// The two say the same.
    pub(crate) proof fn lemma_sent_step_parts(pre: Engine, post: Engine)
        ensures Engine::sent_step(pre, post) <==> Engine::sent_parts(pre, post),
    {
        let s0 = pre.output.gsent@@;
        let s1 = post.output.gsent@@;
        let l = post.state.glog();
        if Engine::sent_step(pre, post) {
            let ws = crate::protocol::ghost_log_io::gain(s0, s1);
            crate::protocol::ghost_log_io::lemma_gain_crossed(s0, s1);
            let ps = crate::ports::openraft::coupling::wire::proj(ws);
            assert forall|x: int| 0 <= x < ps.len() implies crate::ports::openraft_exec_bridge::recorded_to(l, (#[trigger] ps[x]).0, ps[x].1) by {
                assert(ps[x] == (ws[x].0, ws[x].1));
            }
            assert(crate::protocol::ghost_log_io::sent_gains(s0, s1, ws));
        }
        if Engine::sent_parts(pre, post) {
            let ws = choose|ws: Seq<crate::ports::openraft::coupling::wire::TIo>| #![trigger crate::protocol::ghost_log_io::sent_gains(s0, s1, ws)]
                crate::protocol::ghost_log_io::sent_gains(s0, s1, ws) && crate::ports::openraft_exec_bridge::outs_recorded(l, crate::ports::openraft::coupling::wire::proj(ws)) && crate::ports::openraft::coupling::wire::closed(pre.state.universe(), pre.state.gc().my_id, ws);
            crate::protocol::ghost_log_io::lemma_gain_of(s0, s1, ws);
            let ps = crate::ports::openraft::coupling::wire::proj(ws);
            assert forall|k: int| 0 <= k < ws.len() implies crate::ports::openraft_exec_bridge::recorded_to(l, (#[trigger] ws[k]).0, ws[k].1) by {
                assert(ps[k] == (ws[k].0, ws[k].1));
            }
        }
    }

    /// A step that handed nothing out.
    pub(crate) broadcast proof fn lemma_sent_step_same(pre: Engine, post: Engine)
        requires post.output.gsent@@ == pre.output.gsent@@,
        ensures #[trigger] Engine::sent_step(pre, post),
    {
        Engine::lemma_sent_step_parts(pre, post);
        let ws = Seq::<crate::ports::openraft::coupling::wire::TIo>::empty();
        crate::protocol::ghost_log_io::lemma_crossed_none(pre.output.gsent@@, post.output.gsent@@);
        assert(crate::protocol::ghost_log_io::sent_gains(pre.output.gsent@@, post.output.gsent@@, ws));
        assert(crate::ports::openraft::coupling::wire::proj(ws) =~= Seq::<(int, LRaftMessage)>::empty());
        crate::ports::openraft::coupling::wire::lemma_closed_empty(pre.state.universe(), pre.state.gc().my_id);
    }

    /// A step that handed out `ws`.
    pub(crate) proof fn lemma_sent_step_of(pre: Engine, post: Engine, ws: Seq<crate::ports::openraft::coupling::wire::TIo>)
        requires crate::protocol::ghost_log_io::sent_gains(pre.output.gsent@@, post.output.gsent@@, ws), crate::ports::openraft_exec_bridge::outs_recorded(post.state.glog(), crate::ports::openraft::coupling::wire::proj(ws)),
            crate::ports::openraft::coupling::wire::closed(pre.state.universe(), pre.state.gc().my_id, ws),
        ensures Engine::sent_step(pre, post),
    {
        Engine::lemma_sent_step_parts(pre, post);
    }

    /// A step that handed out one message `m`, to `d`, tagged with `pm`.
    pub(crate) proof fn lemma_sent_step_one(pre: Engine, post: Engine, d: int, m: LRaftMessage, pm: crate::ports::openraft::coupling::wire::PMsg)
        requires crate::protocol::ghost_log_io::sent_gains(pre.output.gsent@@, post.output.gsent@@, crate::ports::openraft::coupling::wire::tg(seq![(d, m)], pm)),
            crate::ports::openraft_exec_bridge::recorded_to(post.state.glog(), d, m),
            crate::ports::openraft::coupling::wire::closed(pre.state.universe(), pre.state.gc().my_id, crate::ports::openraft::coupling::wire::tg(seq![(d, m)], pm)),
        ensures Engine::sent_step(pre, post),
    {
        crate::ports::openraft::coupling::wire::lemma_proj_tg(seq![(d, m)], pm);
        assert(seq![(d, m)][0] == (d, m));
        Engine::lemma_sent_step_of(pre, post, crate::ports::openraft::coupling::wire::tg(seq![(d, m)], pm));
    }

    /// Two steps in a row.
    pub(crate) proof fn lemma_sent_step_trans(a: Engine, b: Engine, c: Engine)
        requires Engine::sent_step(a, b), Engine::sent_step(b, c), b.state.glog().is_prefix_of(c.state.glog()),
            b.state.universe() == a.state.universe(), b.state.gc() == a.state.gc(),
        ensures Engine::sent_step(a, c),
    {
        Engine::lemma_sent_step_parts(a, b); Engine::lemma_sent_step_parts(b, c); Engine::lemma_sent_step_parts(a, c);
        let w1 = choose|ws: Seq<crate::ports::openraft::coupling::wire::TIo>| #![trigger crate::protocol::ghost_log_io::sent_gains(a.output.gsent@@, b.output.gsent@@, ws)]
            crate::protocol::ghost_log_io::sent_gains(a.output.gsent@@, b.output.gsent@@, ws) && crate::ports::openraft_exec_bridge::outs_recorded(b.state.glog(), crate::ports::openraft::coupling::wire::proj(ws))
            && crate::ports::openraft::coupling::wire::closed(a.state.universe(), a.state.gc().my_id, ws);
        let w2 = choose|ws: Seq<crate::ports::openraft::coupling::wire::TIo>| #![trigger crate::protocol::ghost_log_io::sent_gains(b.output.gsent@@, c.output.gsent@@, ws)]
            crate::protocol::ghost_log_io::sent_gains(b.output.gsent@@, c.output.gsent@@, ws) && crate::ports::openraft_exec_bridge::outs_recorded(c.state.glog(), crate::ports::openraft::coupling::wire::proj(ws))
            && crate::ports::openraft::coupling::wire::closed(b.state.universe(), b.state.gc().my_id, ws);
        crate::protocol::ghost_log_io::lemma_crossed_then(a.output.gsent@@, b.output.gsent@@, c.output.gsent@@, w1, w2);
        crate::ports::openraft::coupling::wire::lemma_closed_add(a.state.universe(), a.state.gc().my_id, w1, w2);
        crate::ports::openraft::coupling::wire::lemma_proj_add(w1, w2);
        let p1 = crate::ports::openraft::coupling::wire::proj(w1);
        let p2 = crate::ports::openraft::coupling::wire::proj(w2);
        let l = c.state.glog();
        assert forall|x: int| 0 <= x < (p1 + p2).len() implies crate::ports::openraft_exec_bridge::recorded_to(l, (#[trigger] (p1 + p2)[x]).0, (p1 + p2)[x].1) by {
            if x < p1.len() {
                assert((p1 + p2)[x] == p1[x]);
                crate::ports::openraft_exec_bridge::lemma_recorded_to_grows(b.state.glog(), l, p1[x].0, p1[x].1);
            } else {
                assert((p1 + p2)[x] == p2[x - p1.len()]);
            }
        }
        assert(crate::protocol::ghost_log_io::sent_gains(a.output.gsent@@, c.output.gsent@@, w1 + w2));
    }

    /// A broadcast component handed to every node is recorded to each.
    pub(crate) proof fn lemma_bcast_wires(l: Seq<Entry>, u: Set<u64>, m: LRaftMessage)
        requires recorded(l, m), crate::ports::openraft_exec_bridge::bcast_kind(m),
        ensures crate::ports::openraft_exec_bridge::outs_recorded(l, to_each(all_ranks(u), m)),
    {
        let ws = to_each(all_ranks(u), m);
        assert forall|x: int| 0 <= x < ws.len() implies crate::ports::openraft_exec_bridge::recorded_to(l, (#[trigger] ws[x]).0, ws[x].1) by {
            crate::ports::openraft_exec_bridge::lemma_recorded_bcast(l, m, ws[x].0);
        }
    }

    /// [A24] The send record alone changed (a message handed out through a wrapper): the invariant does not read it.
    pub(crate) proof fn lemma_inv_gsent(pre: Engine, post: Engine)
        requires
            pre.inv(),
            post == (Engine { output: EngineOutput { gsent: post.output.gsent, ..pre.output }, ..pre }),
        ensures
            post.inv(),
    {
        assert(out_frame0(pre.output, post.output)) by {
            assert forall|i: int| #![trigger post.output.commands@[i]] 0 <= i < post.output.commands@.len() implies
                0 <= i < pre.output.commands@.len() && pre.output.commands@[i] == post.output.commands@[i] by {}
        }
        Engine::lemma_inv_out(pre, post);
    }

    /// [A24] A change of the receive record alone keeps the invariant.
    pub(crate) proof fn lemma_inv_grecvd(pre: Engine, post: Engine)
        requires
            pre.inv(),
            post == (Engine { output: EngineOutput { grecvd: post.output.grecvd, ..pre.output }, ..pre }),
        ensures
            post.inv(),
    {
        assert(out_frame0(pre.output, post.output)) by {
            assert forall|i: int| #![trigger post.output.commands@[i]] 0 <= i < post.output.commands@.len() implies
                0 <= i < pre.output.commands@.len() && pre.output.commands@[i] == post.output.commands@[i] by {}
        }
        Engine::lemma_inv_out(pre, post);
    }

    /// [OCH-6] A change of the request record alone keeps the invariant.
    pub(crate) proof fn lemma_inv_greq(pre: Engine, post: Engine)
        requires
            pre.inv(),
            post == (Engine { output: EngineOutput { greq: post.output.greq, ..pre.output }, ..pre }),
        ensures
            post.inv(),
    {
        assert(out_frame0(pre.output, post.output)) by {
            assert forall|i: int| #![trigger post.output.commands@[i]] 0 <= i < post.output.commands@.len() implies
                0 <= i < pre.output.commands@.len() && pre.output.commands@[i] == post.output.commands@[i] by {}
        }
        Engine::lemma_inv_out(pre, post);
    }

    /// A change of the ghost state alone keeps the code's invariant.
    /// [O4-7] A step that outputs no message command and changes nothing else keeps the invariant.
    pub(crate) proof fn lemma_inv_out(pre: Engine, post: Engine)
        requires
            pre.inv(),
            post == (Engine { output: post.output, ..pre }),
            out_frame0(pre.output, post.output),
        ensures
            post.inv(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        Engine::lemma_wire_ok_frame(pre, post);
        crate::ports::openraft::coupling::segment::lemma_prefix_refl(pre.state.glog());
        Engine::lemma_same_tl_grows(pre, post);
        Engine::lemma_resp_ok_kept(pre, post);
    }

    /// [O14] A step that hands out one bound reply, last, and changes nothing else keeps the invariant: what a
    /// reply's hand-out leaves once its segment was recorded first.
    pub(crate) proof fn lemma_inv_out_resp(pre: Engine, post: Engine)
        requires
            pre.inv(),
            post == (Engine { output: post.output, ..pre }),
            out_frame_but_last(pre.output, post.output),
            post.last_resp_bound(),
        ensures
            post.inv(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        crate::ports::openraft::coupling::segment::lemma_prefix_refl(pre.state.glog());
        Engine::lemma_wire_ok_out(pre, post);
        Engine::lemma_same_tl_grows(pre, post);
        Engine::lemma_resp_ok_push(pre, post);
    }

    /// [O4-7] The io progress beyond the accepted ids (what was submitted and flushed, the snapshot's) is no part of
    /// the invariant.
    /// [O10-13] IOMatch for a queued reply under its condition: a reply the host sends at once is in the raw
    /// history; one it holds for an io's flush is in the raw history or owed by a ticket on that io (recorded at
    /// the flush report, where the host sends it); one held for another cursor (a snapshot) is recorded early.
    pub(crate) open spec fn reply_bound_when(&self, when: Option<Condition>, m: LRaftMessage) -> bool {
        Engine::reply_bound_when_at(self.state.gs.tl@@, when, m)
    }

    /// [O10-13] A ghost-only change that keeps the view (a settle: tickets closed, nothing in the view moved)
    /// keeps the invariant.
    pub(crate) proof fn lemma_inv_same_view(pre: Engine, post: Engine)
        requires
            pre.inv(),
            post == (Engine { state: RaftState { gs: GhostState { tl: post.state.gs.tl, ..pre.state.gs }, ..pre.state }, ..pre }),
            post.state.log_ok(),
            post.state.glog() == pre.state.glog(),
            RaftState::raw_grows(&pre.state, &post.state), RaftState::bounds_kept(&pre.state, &post.state),   // [O10-13] the replies' bindings
        ensures
            post.inv(),
    {
        Engine::lemma_wf_ghost_only(&pre, &post);
        assert(post.alpha() == pre.alpha());
        Engine::lemma_out_frame_refl(pre.output);
        crate::ports::openraft::coupling::segment::lemma_prefix_refl(pre.state.glog());
        Engine::lemma_wire_ok_frame(pre, post);
        Engine::lemma_resp_ok_kept(pre, post);
    }

    pub(crate) proof fn lemma_inv_io_flush(pre: Engine, post: Engine)
        requires
            pre.inv(),
            post == (Engine { state: RaftState { io_state: post.state.io_state, ..pre.state }, ..pre }),
            post.state.io_state.log_progress.accepted == pre.state.io_state.log_progress.accepted,
            post.state.io_state.apply_progress.accepted == pre.state.io_state.apply_progress.accepted,
            post.state.io_state.cluster_committed == pre.state.io_state.cluster_committed,
            post.state.io_state.log_progress.flushed == pre.state.io_state.log_progress.flushed,   // [OCH-12] the flushed cursor stays (its move is the flush report's: `lemma_inv_flush_settled`)
        ensures
            post.inv(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(RaftState::wf);
        assert(post.alpha() == pre.alpha());
        Engine::lemma_out_frame_refl(pre.output);
        Engine::lemma_wire_ok_frame(pre, post);
        crate::ports::openraft::coupling::segment::lemma_prefix_refl(pre.state.glog());
        Engine::lemma_same_tl_grows(pre, post);
        Engine::lemma_resp_ok_kept(pre, post);
    }

    /// [OCH-12] The flush report: the flushed cursor moved (`mid`), then the settle restored quietness and left the
    /// view alone (`post`). The invariant holds again.
    pub(crate) proof fn lemma_inv_flush_settled(pre: Engine, mid: Engine, post: Engine)
        requires
            pre.inv(),
            mid == (Engine { state: RaftState { io_state: mid.state.io_state, ..pre.state }, ..pre }),
            mid.state.io_state.log_progress.accepted == pre.state.io_state.log_progress.accepted,
            mid.state.io_state.apply_progress.accepted == pre.state.io_state.apply_progress.accepted,
            mid.state.io_state.cluster_committed == pre.state.io_state.cluster_committed,
            post == (Engine { state: RaftState { gs: GhostState { tl: post.state.gs.tl, ..mid.state.gs }, ..mid.state }, ..mid }),
            post.state.log_ok(),
            post.state.glog() == mid.state.glog(),
            RaftState::raw_grows(&mid.state, &post.state), RaftState::bounds_kept(&mid.state, &post.state),
        ensures
            post.inv(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(RaftState::wf);
        assert(post.alpha() == pre.alpha());
        Engine::lemma_out_frame_refl(pre.output);
        crate::ports::openraft::coupling::segment::lemma_prefix_refl(pre.state.glog());
        Engine::lemma_wire_ok_frame(pre, post);
        Engine::lemma_resp_ok_kept(pre, post);
    }

    /// [O4-7] A leader whose replication progress keeps its values, and whose vote and last log id stay, keeps the
    /// invariant (its clocks, inflight data and timers are no part of it).
    pub(crate) proof fn lemma_inv_leader_same(pre: Engine, post: Engine)
        requires
            pre.inv(),
            pre.leader is Some,
            post == (Engine { leader: post.leader, ..pre }),
            post.leader matches Some(l2) && (*l2).wf()
                && (*l2).progress.same_values((*pre.leader.unwrap()).progress)
                && (*l2).committed_vote == (*pre.leader.unwrap()).committed_vote
                && (*l2).last_log_id == (*pre.leader.unwrap()).last_log_id
                && (*l2).noop_log_id == (*pre.leader.unwrap()).noop_log_id   // [O4-7]
                && (*l2).clock_progress == (*pre.leader.unwrap()).clock_progress,   // [O4-7] the read clock
        ensures
            post.inv(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        let l1 = *pre.leader.unwrap();
        let l2 = *post.leader.unwrap();
        assert(post.alpha() == pre.alpha());
        assert forall|j: int| #![trigger l2.progress.entries@[j]]
            0 <= j < l2.progress.entries@.len() && l2.progress.entries@[j].matching is Some
            implies l1.progress.entries@[j].matching == l2.progress.entries@[j].matching
                && l1.progress.entries@[j].id == l2.progress.entries@[j].id by {
            assert(l2.progress.entries@[j].progress_spec() == l1.progress.entries@[j].progress_spec());
            assert(l2.progress.entries@[j].id_spec() == l1.progress.entries@[j].id_spec());
        }
        Engine::lemma_out_frame_refl(pre.output);
        Engine::lemma_wire_ok_frame(pre, post);
        crate::ports::openraft::coupling::segment::lemma_prefix_refl(pre.state.glog());
        Engine::lemma_same_tl_grows(pre, post);
        Engine::lemma_resp_ok_kept(pre, post);
    }

    /// [O4-7] What the invariant does not read: the vote's lease, the server state, a pre-candidate, the leader's
    /// timers and transfer target, the io beyond the accepted ids, non-message commands.
    pub(crate) proof fn lemma_inv_frame_misc(pre: Engine, post: Engine)
        requires
            pre.inv(),
            post.wf(),
            post.config == pre.config,
            post.candidate == pre.candidate,
            post.state.gs == pre.state.gs,
            post.state.io_state.log_progress.flushed == pre.state.io_state.log_progress.flushed,   // [OCH-12]
            post.state.snapshot_meta == pre.state.snapshot_meta, post.state.purge_upto == pre.state.purge_upto,   // [O4-5]
            post.state.vote.data == pre.state.vote.data,
            post.state.log_ids == pre.state.log_ids,
            post.state.io_state.log_progress.accepted == pre.state.io_state.log_progress.accepted,
            post.state.io_state.apply_progress.accepted == pre.state.io_state.apply_progress.accepted,
            post.state.io_state.cluster_committed == pre.state.io_state.cluster_committed,
            (post.leader is None) == (pre.leader is None),
            post.leader matches Some(l2) ==> ((*l2).progress.same_values((*pre.leader.unwrap()).progress)
                && (*l2).last_log_id == (*pre.leader.unwrap()).last_log_id
                && (*l2).committed_vote.leader_id == (*pre.leader.unwrap()).committed_vote.leader_id
                && (*l2).noop_log_id == (*pre.leader.unwrap()).noop_log_id   // [O4-7]
                && (*l2).clock_progress == (*pre.leader.unwrap()).clock_progress),   // [O4-7] the read clock
            out_frame(pre.output, post.output),
            post.state.membership_state == pre.state.membership_state,   // [O8-3]
        ensures
            post.inv(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(RaftState::wf);
        RaftState::lemma_mem_keep(pre.state, post.state, pre.state.gview(), post.state.gview());   // [O8-3d]
        assert(post.alpha() == pre.alpha());
        if let Some(l2) = post.leader {
            let l1 = *pre.leader.unwrap();
            assert forall|j: int| #![trigger (*l2).progress.entries@[j]]
                0 <= j < (*l2).progress.entries@.len() && (*l2).progress.entries@[j].matching is Some
                implies l1.progress.entries@[j].matching == (*l2).progress.entries@[j].matching
                    && l1.progress.entries@[j].id == (*l2).progress.entries@[j].id by {
                assert((*l2).progress.entries@[j].progress_spec() == l1.progress.entries@[j].progress_spec());
                assert((*l2).progress.entries@[j].id_spec() == l1.progress.entries@[j].id_spec());
            }
        }
        Engine::lemma_wire_ok_frame(pre, post);
        crate::ports::openraft::coupling::segment::lemma_prefix_refl(pre.state.glog());
        Engine::lemma_same_tl_grows(pre, post);
        Engine::lemma_resp_ok_kept(pre, post);
    }

    /// [O4-7] `initialize` is a stutter of the view (§1): the vote moves from a term-0 ballot to the committed term-0
    /// ballot of this node (both read as term 0), and the log gains the initialization entry at index 0 (outside the
    /// view); the ghost state, the io and the commit are kept.
    pub(crate) proof fn lemma_inv_initialize(pre: Engine, post: Engine)
        requires
            pre.inv(),
            pre.leader is None,
            pre.state.vote.data.leader_id.term == 0,
            pre.state.log_ids.last_spec() is None,
            pre.state.io_state.log_progress.accepted is None,   // K2: a fresh store
            post.wf(),
            post.config == pre.config, post.leader is None, post.candidate == pre.candidate, post.output == post.output,
            post.state.gs == pre.state.gs,
            post.state.snapshot_meta == pre.state.snapshot_meta, post.state.purge_upto == pre.state.purge_upto,
            post.state.io_state == pre.state.io_state,
            post.state.vote.data.leader_id.term == 0, post.state.vote.data.leader_id.node_id == pre.config.id,
            post.state.log_ids.purged == pre.state.log_ids.purged,
            post.state.log_ids.last_spec() == Some(LogId { leader_id: post.state.vote.data.leader_id, index: 0u64 }),
            post.state.log_ids.at_view(0) == Some(LogId { leader_id: post.state.vote.data.leader_id, index: 0u64 }),
            out_frame(pre.output, post.output),
            // [O8-3] the initialization entry's membership is the effective one, the initial configuration
            post.state.membership_state.committed == pre.state.membership_state.effective,
            (*pre.state.membership_state.effective).log_id is None,
            (*post.state.membership_state.effective).log_id matches Some(l) && l.index == 0 && l.leader_id.term == 0,   // [contract audit] at term 0
            crate::ports::openraft::coupling::member::mem_wf(pre.state.universe(), (*post.state.membership_state.effective).membership),
            crate::ports::openraft::coupling::member::mem_view(pre.state.universe(), (*post.state.membership_state.effective).membership) == (pre.state.gc().init_config, Set::<int>::empty()),
        ensures
            post.inv(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(RaftState::wf);
        assert(post.state.eff_index() == 0 && post.state.com_index() == 0);   // [O8-3] the initialization entry
        assert(post.state.mem_ok(post.state.gview()));
        assert(post.state.term_view() == 0 && pre.state.term_view() == 0);
        RaftState::lemma_log_ok_revote(pre.state, post.state);   // [O12-2] nothing accepted yet: the coverage invariant at the new vote
        assert(post.alpha() == pre.alpha());
        Engine::lemma_wire_ok_frame(pre, post);
        crate::ports::openraft::coupling::segment::lemma_prefix_refl(pre.state.glog());
        Engine::lemma_same_tl_grows(pre, post);
        Engine::lemma_resp_ok_kept(pre, post);
        crate::ports::openraft::coupling::sends::lemma_sends_frame(pre.state.glog(), post.state.glog(), pre.state.gc());
    }

    /// [O4-6] The server state is no part of the invariant.
    /// [O12-2] The log invariant after the code moved the state under the same vote (an accepted io,
    /// a log id, a commit), the ghost state as it was: the accepted io is still bounded by the vote (`wf`).
    pub(crate) proof fn lemma_log_ok_moved(pre: Engine, post: Engine)
        requires
            pre.state.log_ok(), post.wf(),
            post.state.gs == pre.state.gs, post.state.vote.data == pre.state.vote.data,
            post.state.io_state.log_progress.flushed == pre.state.io_state.log_progress.flushed,   // [OCH-12]
            crate::ports::openraft::coupling::tickets::dep_le(pre.state.io_state.log_progress.accepted, post.state.io_state.log_progress.accepted),   // [O12-3, S1] the accepted io only grows
        ensures post.state.log_ok(),
    {
        assert(post.state.wf()) by { reveal(Engine::wf); }
        RaftState::lemma_log_ok_wf(pre.state, post.state);
    }

    pub(crate) proof fn lemma_inv_server_state(pre: Engine, post: Engine)
        requires
            pre.inv(),
            post == (Engine { state: RaftState { server_state: post.state.server_state, ..pre.state }, ..pre }),
        ensures
            post.inv(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(RaftState::wf);
        assert(post.alpha() == pre.alpha());
        Engine::lemma_out_frame_refl(pre.output);
        Engine::lemma_wire_ok_frame(pre, post);
        crate::ports::openraft::coupling::segment::lemma_prefix_refl(pre.state.glog());
        Engine::lemma_same_tl_grows(pre, post);
        Engine::lemma_resp_ok_kept(pre, post);
    }

    /// [fix, F-O2] The vote's lease (its timestamp, its duration) is no part of the invariant: only its data is read.
    pub(crate) proof fn lemma_inv_vote_lease(pre: Engine, post: Engine)
        requires
            pre.inv(),
            post == (Engine { state: RaftState { vote: crate::ports::openraft::utime::Leased { data: pre.state.vote.data, ..post.state.vote }, ..pre.state }, ..pre }),
        ensures
            post.inv(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(RaftState::wf);
        assert(post.alpha() == pre.alpha());
        Engine::lemma_out_frame_refl(pre.output);
        Engine::lemma_wire_ok_frame(pre, post);
        crate::ports::openraft::coupling::segment::lemma_prefix_refl(pre.state.glog());
        Engine::lemma_same_tl_grows(pre, post);
        Engine::lemma_resp_ok_kept(pre, post);
    }

    pub(crate) proof fn lemma_wf_ghost_only(pre: &Engine, post: &Engine)
        requires
            pre.wf(),
            *post == (Engine { state: RaftState { gs: post.state.gs, ..pre.state }, ..*pre }),
        ensures
            post.wf(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(RaftState::wf);
    }

    /// [O4-1] The base case (raft-rs `load_config`): a fresh node enters the model. The host calls it
    /// once, right after `Engine::new` on a fresh store (a K row: the fresh state), with the static node
    /// set; it closes one spontaneous segment `Tick, Set(Config), Close(LoadConfig)` on the empty log
    /// (LInit, then LLoadConfig), after which the node is coupled.
    pub(crate) fn ghost_init(&mut self, Ghost(u): Ghost<Set<u64>>, Ghost(cfg0): Ghost<Set<int>>)
        requires
            cfg0.subset_of(Set::<int>::range(0, u.len() as int)) && cfg0.len() > 0,   // [O8-4, K1] the initial configuration: a non-empty set of ranks of the universe (`initialize`'s membership, K2)
            old(self).wf(),
            old(self).state.gs.fresh(),
            u.finite(),
            u.len() <= u64::MAX,   // [K1] a rank fits a u64
            u.contains(old(self).config.id),
            // [K row] a fresh node: no role, the initial vote, no log, nothing committed or written
            old(self).leader is None,
            old(self).candidate is None,
            old(self).state.vote.data.leader_id.term == 0,
            old(self).state.vote.data.leader_id.node_id == old(self).config.id,
            old(self).state.log_ids.last_spec() is None,
            old(self).state.snapshot_meta.last_log_id is None, old(self).state.purge_upto is None,   // [O4-5] no snapshot, nothing to purge
            old(self).state.io_state.apply_progress.accepted is None,
            old(self).state.io_state.log_progress.accepted is None,
            old(self).state.io_state.cluster_committed.value is None,   // [O4-4 (d)]
            (*old(self).state.membership_state.effective).log_id is None, (*old(self).state.membership_state.committed).log_id is None,   // [O8-3] no membership entry yet
            crate::ports::openraft::coupling::member::mem_empty((*old(self).state.membership_state.effective).membership),   // [O8-3c] the default membership
            crate::ports::openraft::coupling::member::mem_empty((*old(self).state.membership_state.committed).membership),
            old(self).output.commands@ == Seq::<Command>::empty(),
            old(self).output.pending_responds.on_log_io@ == Seq::<crate::ports::openraft::engine::respond_command::PendingRespond<crate::ports::openraft::raft_state::IOId>>::empty(),   // [O10-13] no reply waits
        ensures
            self.inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
    {
        let ghost id = self.config.id;
        let ghost servers = Set::<int>::range(0, u.len() as int);
        let ghost c = LConstants { servers, init_config: cfg0, my_id: rank(u, id), conf_eager: true };   // [S9] use-at-once; [O8-4] the initial configuration is given (K1), not every node
        self.state.gs.universe = Ghost(u);
        self.state.gs.c = Ghost(c);
        let ghost sets = seq![(LogField::Config, LogValue::VIntSet(c.init_config))];
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        proof {
            lemma_empty_log_refines(c);
            lemma_routed_empty();
            crate::ports::openraft::coupling::tickets::lemma_tl_empty(c);   // [O10-13] the empty history
            crate::ports::openraft::coupling::tickets::lemma_view_ok(self.state.gs.tl@@, c);
            assert(replay(Seq::<Entry>::empty()) == init_state());
            crate::ports::openraft::coupling::keep::lemma_keep_no_opens(self.state.gs.tl@@);   // [O12-3]
            crate::ports::openraft::coupling::cover::lemma_cover_no_opens(self.state.gs.tl@@, self.state.vote.data, self.state.io_state.log_progress.accepted);   // [O12-2] nothing accepted, nothing open
            assert(self.state.log_ok());
            assert(sets.drop_last() =~= Seq::<(LogField, LogValue)>::empty());
            crate::ports::openraft::coupling::segment::lemma_apply_sets_empty(init_state());
            assert(crate::ports::openraft::coupling::segment::apply_sets(init_state(), sets) == (LState { config: c.init_config, ..init_state() }));
            assert(LLoadConfig(init_state(), LState { config: c.init_config, ..init_state() }, c, Seq::<LRaftMessage>::empty()));
            assert(crate::ports::openraft::coupling::segment::segment_ok(init_state(), c, Entry::Tick, sets, no_sends, ActionLabel::LoadConfig));
        }
        self.state.record_segment_if(Ghost(true), Ghost(Entry::Tick), Ghost(sets), Ghost(no_sends), Ghost(ActionLabel::LoadConfig), Ghost(None));
        proof {
            Engine::lemma_wf_ghost_only(old(self), self);
            assert(self.alpha() == replay(self.state.glog()));
            reveal(Engine::resp_ok_at);   // [O10-13] no reply queued or waiting
        }
    }
}

} // verus!

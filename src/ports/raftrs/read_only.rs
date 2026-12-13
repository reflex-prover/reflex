//! Port of raft-rs `src/read_only.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

// Copyright 2019 TiKV Project Authors. Licensed under Apache-2.0.

// Copyright 2016 The etcd Authors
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

use std::collections::VecDeque;

use crate::ports::raftrs::shims::slog::Logger;

use crate::ports::raftrs::eraftpb::Message;
use crate::ports::raftrs::{HashMap, HashSet};

/// Determines the relative safety of and consistency of read only requests.
use vstd::prelude::*;

verus! {

// [port, T7] the hasher's validity axiom and (A8) the byte-vector key model
broadcast use {
    crate::ports::raftrs::shims::fx::axiom_fx_builds_valid_hashers,
    crate::ports::raftrs::shims::axiom_vec_u8_obeys_key_model,
    vstd::std_specs::hash::group_hash_axioms,
    vstd::std_specs::vecdeque::group_vec_dequeue_axioms, crate::ports::raftrs::shims::group_get_mut,
    crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs

// [port, A2] Only this enum is verified (config.rs needs it); the rest of the
// module is gated (ReadIndex) and stays external. Derived `Default` is
// external to Verus, so it is written out below.
#[derive(Debug, PartialEq, Eq, Clone, Copy, Structural)] // [port, T9] Structural: exec `==` visible to specs
pub enum ReadOnlyOption {
    /// Safe guarantees the linearizability of the read only request by
    /// communicating with the quorum. It is the default and suggested option.
    Safe,
    /// LeaseBased ensures linearizability of the read only request by
    /// relying on the leader lease. It can be affected by clock drift.
    /// If the clock drift is unbounded, leader might keep the lease longer than it
    /// should (clock can move backward/pause without any bound). ReadIndex is not safe
    /// in that case.
    LeaseBased,
}

impl Default for ReadOnlyOption {
    fn default() -> (out: ReadOnlyOption)
        ensures out == ReadOnlyOption::Safe,
    {
        ReadOnlyOption::Safe
    }
}

} // verus!

/// ReadState provides state for read only query.
///
/// It's caller's responsibility to send MsgReadIndex first before getting
/// this state from ready. It's also caller's duty to differentiate if this
/// state is what it requests through request_ctx, e.g. given a unique id as
/// request_ctx.
verus! {

// [port, A8] The three types below are fields of RaftCore; the queue and the
// map are verified (A8: the leader's read bookkeeping is coupled to the
// spec's `pending_reads`). Derived `Clone` stays external.
#[derive(Debug, PartialEq, Eq, Clone)]
pub struct ReadState {
    /// The index of the read state.
    pub index: u64,
    /// A datagram consisting of context about the request.
    pub request_ctx: Vec<u8>,
}

#[derive(Debug, Clone)]
pub struct ReadIndexStatus {
    pub req: Message,
    pub index: u64,
    pub acks: HashSet<u64>,
}

#[derive(Debug, Clone)]
pub struct ReadOnly {
    pub option: ReadOnlyOption,
    pub pending_read_index: HashMap<Vec<u8>, ReadIndexStatus>,
    pub read_index_queue: VecDeque<Vec<u8>>,
    /// The ids of the pending requests, by request context.
    pub pending_ids: HashMap<Vec<u8>, Vec<u8>>, // [fix F9] ([port] `pub`, as `next_id`)
    /// The id the next read request is queued under.
    pub next_id: u64, // [fix F9] ([port] `pub`: the coupling reads it; upstream's patch keeps it private)
}

/// [fix F9] The context a request id is queued under: its eight little-endian bytes
/// (raft-rs `u64::to_le_bytes`).
pub open spec fn id_bytes(n: u64) -> Seq<u8> {
    seq![n as u8, (n >> 8u64) as u8, (n >> 16u64) as u8, (n >> 24u64) as u8,
         (n >> 32u64) as u8, (n >> 40u64) as u8, (n >> 48u64) as u8, (n >> 56u64) as u8]
}

/// [fix F9] Distinct ids are queued under distinct contexts.
pub proof fn lemma_id_bytes_injective(a: u64, b: u64)
    requires id_bytes(a) == id_bytes(b),
    ensures a == b,
{
    assert(id_bytes(a)[0] == id_bytes(b)[0]);
    assert(id_bytes(a)[1] == id_bytes(b)[1]);
    assert(id_bytes(a)[2] == id_bytes(b)[2]);
    assert(id_bytes(a)[3] == id_bytes(b)[3]);
    assert(id_bytes(a)[4] == id_bytes(b)[4]);
    assert(id_bytes(a)[5] == id_bytes(b)[5]);
    assert(id_bytes(a)[6] == id_bytes(b)[6]);
    assert(id_bytes(a)[7] == id_bytes(b)[7]);
    assert(a == b) by (bit_vector)
        requires
            a as u8 == b as u8, (a >> 8u64) as u8 == (b >> 8u64) as u8,
            (a >> 16u64) as u8 == (b >> 16u64) as u8, (a >> 24u64) as u8 == (b >> 24u64) as u8,
            (a >> 32u64) as u8 == (b >> 32u64) as u8, (a >> 40u64) as u8 == (b >> 40u64) as u8,
            (a >> 48u64) as u8 == (b >> 48u64) as u8, (a >> 56u64) as u8 == (b >> 56u64) as u8;
}

impl ReadOnly {
    /// [A8] The number of pending reads.
    pub open spec fn len(&self) -> int { self.read_index_queue@.len() as int }

    /// [A8] The context of the i-th pending read (its bytes).
    pub open spec fn ctx_at(&self, i: int) -> Seq<u8> { self.read_index_queue@[i]@ }

    /// [A8] The status of the i-th pending read.
    pub open spec fn status_at(&self, i: int) -> ReadIndexStatus {
        self.pending_read_index@[self.read_index_queue@[i]]
    }

    /// [fix F9] A pending request carries the requester's context `tag`.
    pub open spec fn has_tag(&self, tag: Seq<u8>) -> bool {
        exists|i: int| 0 <= i < self.len() && #[trigger] self.status_at(i).req.entries@[0].data@ == tag
    }

    /// [A8] A context is pending.
    pub open spec fn has_ctx(&self, ctx: Seq<u8>) -> bool {
        exists|i: int| 0 <= i < self.len() && #[trigger] self.ctx_at(i) == ctx
    }

    /// [A8] The position of a pending context (unique under `wf`).
    pub open spec fn pos_of(&self, ctx: Seq<u8>) -> int {
        choose|i: int| 0 <= i < self.len() && #[trigger] self.ctx_at(i) == ctx
    }

    /// [A8] The bookkeeping's shape: the queue lists exactly the map's keys,
    /// once each, and every status keeps its request (what the answer is built
    /// from). [fix F9] Every request is filed under an id below the next one, not
    /// under its payload.
    pub open spec fn wf(&self) -> bool {
        &&& forall|i: int| 0 <= i < self.len() ==> self.pending_read_index@.contains_key(#[trigger] self.read_index_queue@[i])
        &&& forall|i: int, j: int| 0 <= i < self.len() && 0 <= j < self.len() && i != j
                ==> #[trigger] self.ctx_at(i) != #[trigger] self.ctx_at(j)
        &&& forall|k: Vec<u8>| #[trigger] self.pending_read_index@.contains_key(k)
                ==> exists|i: int| 0 <= i < self.len() && #[trigger] self.read_index_queue@[i] == k
        &&& forall|i: int| 0 <= i < self.len() ==> {
                &&& (#[trigger] self.status_at(i)).req.entries@.len() > 0
                &&& exists|n: u64| #![trigger id_bytes(n)] n < self.next_id && self.ctx_at(i) == id_bytes(n)
            }
        // [fix F9] `pending_ids` indexes the pending requests by their payload, one entry each
        &&& self.ids_ok()
    }

    /// [fix F9] `pending_ids` indexes the pending requests by their payload (the requester's context), one entry
    /// each, with the request's id. Opaque: only the functions that touch the index read it.
    #[verifier::opaque]
    pub open spec fn ids_ok(&self) -> bool {
        &&& forall|i: int| 0 <= i < self.len() ==> #[trigger] self.indexed(i)
        &&& forall|k: Vec<u8>| #![trigger self.pending_ids@.contains_key(k)] self.pending_ids@.contains_key(k) ==>
                exists|i: int| #![trigger self.read_index_queue@[i]]
                    0 <= i < self.len() && k@ == self.tag_at(i) && self.pending_ids@[k] == self.read_index_queue@[i]
    }

    /// [fix F9] The i-th pending request's payload is in the index, with the request's id.
    pub open spec fn indexed(&self, i: int) -> bool {
        exists|k: Vec<u8>| #![trigger self.pending_ids@.contains_key(k)]
            self.pending_ids@.contains_key(k) && k@ == self.tag_at(i) && self.pending_ids@[k] == self.read_index_queue@[i]
    }

    /// [fix F9] A step that keeps the index, the queue and every payload keeps `ids_ok`.
    pub proof fn lemma_ids_ok_frame(pre: ReadOnly, post: ReadOnly)
        requires
            pre.ids_ok(), post.pending_ids@ == pre.pending_ids@, post.len() == pre.len(),
            forall|i: int| #![trigger post.read_index_queue@[i]] 0 <= i < post.len() ==> post.read_index_queue@[i] == pre.read_index_queue@[i]
                && post.tag_at(i) == pre.tag_at(i),
        ensures post.ids_ok(),
    {
        reveal(ReadOnly::ids_ok);
        assert forall|i: int| 0 <= i < post.len() implies #[trigger] post.indexed(i) by {
            assert(pre.read_index_queue@[i] == post.read_index_queue@[i]);
            assert(pre.indexed(i));
            let k = choose|k: Vec<u8>| #![trigger pre.pending_ids@.contains_key(k)]
                pre.pending_ids@.contains_key(k) && k@ == pre.tag_at(i) && pre.pending_ids@[k] == pre.read_index_queue@[i];
            assert(post.pending_ids@.contains_key(k));
        }
        assert forall|k: Vec<u8>| #![trigger post.pending_ids@.contains_key(k)] post.pending_ids@.contains_key(k) implies
            exists|i: int| #![trigger post.read_index_queue@[i]]
                0 <= i < post.len() && k@ == post.tag_at(i) && post.pending_ids@[k] == post.read_index_queue@[i] by {
            assert(pre.pending_ids@.contains_key(k));
            let i = choose|i: int| #![trigger pre.read_index_queue@[i]]
                0 <= i < pre.len() && k@ == pre.tag_at(i) && pre.pending_ids@[k] == pre.read_index_queue@[i];
            assert(post.read_index_queue@[i] == pre.read_index_queue@[i]);
        }
    }

    /// [fix F9] `add_request` queues a request whose payload was not pending: its entry joins the index.
    pub proof fn lemma_ids_ok_push(pre: ReadOnly, post: ReadOnly, key: Vec<u8>)
        requires
            pre.ids_ok(), !pre.pending_ids@.contains_key(key),
            post.len() == pre.len() + 1,
            forall|i: int| #![trigger post.read_index_queue@[i]] 0 <= i < pre.len() ==> post.read_index_queue@[i] == pre.read_index_queue@[i]
                && post.tag_at(i) == pre.tag_at(i),
            post.tag_at(pre.len()) == key@,
            post.pending_ids@ == pre.pending_ids@.insert(key, post.read_index_queue@[pre.len()]),
        ensures post.ids_ok(),
    {
        reveal(ReadOnly::ids_ok);
        let n = pre.len();
        assert forall|i: int| 0 <= i < post.len() implies #[trigger] post.indexed(i) by {
            if i < n {
                assert(pre.read_index_queue@[i] == post.read_index_queue@[i]);
                assert(pre.indexed(i));
                let k = choose|k: Vec<u8>| #![trigger pre.pending_ids@.contains_key(k)]
                    pre.pending_ids@.contains_key(k) && k@ == pre.tag_at(i) && pre.pending_ids@[k] == pre.read_index_queue@[i];
                assert(k != key);
                assert(post.pending_ids@.contains_key(k) && post.pending_ids@[k] == pre.pending_ids@[k]);
            } else {
                assert(post.pending_ids@.contains_key(key));
            }
        }
        assert forall|k: Vec<u8>| #![trigger post.pending_ids@.contains_key(k)] post.pending_ids@.contains_key(k) implies
            exists|i: int| #![trigger post.read_index_queue@[i]]
                0 <= i < post.len() && k@ == post.tag_at(i) && post.pending_ids@[k] == post.read_index_queue@[i] by {
            if k == key {
                assert(post.read_index_queue@[n] == post.read_index_queue@[n]);
            } else {
                assert(pre.pending_ids@.contains_key(k));
                let i = choose|i: int| #![trigger pre.read_index_queue@[i]]
                    0 <= i < pre.len() && k@ == pre.tag_at(i) && pre.pending_ids@[k] == pre.read_index_queue@[i];
                assert(post.read_index_queue@[i] == pre.read_index_queue@[i]);
            }
        }
    }

    /// [fix F9] `advance` pops the front request: its payload's entry leaves the index. The other payloads differ
    /// from it, so their entries stay.
    pub proof fn lemma_ids_ok_pop(cur: ReadOnly, post: ReadOnly, tk: Vec<u8>)
        requires
            cur.ids_ok(), cur.len() >= 1, post.len() == cur.len() - 1,
            forall|t: int| #![trigger cur.tag_at(t)] 1 <= t < cur.len() ==> cur.tag_at(t) != cur.tag_at(0),
            forall|t: int| #![trigger post.read_index_queue@[t]] 0 <= t < post.len() ==> post.read_index_queue@[t] == cur.read_index_queue@[t + 1]
                && post.tag_at(t) == cur.tag_at(t + 1),
            tk@ == cur.tag_at(0),
            post.pending_ids@ == cur.pending_ids@.remove(tk),
        ensures post.ids_ok(),
    {
        reveal(ReadOnly::ids_ok);
        assert forall|t: int| 0 <= t < post.len() implies #[trigger] post.indexed(t) by {
            let t1 = t + 1;
            assert(cur.read_index_queue@[t1] == post.read_index_queue@[t]);
            assert(cur.indexed(t1));
            let k = choose|k: Vec<u8>| #![trigger cur.pending_ids@.contains_key(k)]
                cur.pending_ids@.contains_key(k) && k@ == cur.tag_at(t1) && cur.pending_ids@[k] == cur.read_index_queue@[t1];
            assert(cur.tag_at(0) != cur.tag_at(t1));
            assert(k != tk);
            assert(post.pending_ids@.contains_key(k) && post.pending_ids@[k] == cur.pending_ids@[k]);
        }
        assert forall|k: Vec<u8>| #![trigger post.pending_ids@.contains_key(k)] post.pending_ids@.contains_key(k) implies
            exists|t: int| #![trigger post.read_index_queue@[t]]
                0 <= t < post.len() && k@ == post.tag_at(t) && post.pending_ids@[k] == post.read_index_queue@[t] by {
            assert(cur.pending_ids@.contains_key(k) && k != tk);
            let i = choose|i: int| #![trigger cur.read_index_queue@[i]]
                0 <= i < cur.len() && k@ == cur.tag_at(i) && cur.pending_ids@[k] == cur.read_index_queue@[i];
            if i == 0 { crate::ports::raftrs::shims::lemma_vec_u8_same_key(k, tk); }
            assert(i != 0);
            let t = i - 1;
            assert(post.read_index_queue@[t] == cur.read_index_queue@[t + 1]);
            assert(t + 1 == i);
        }
    }

    /// [fix F9] The payload (the requester's context) of the i-th pending read.
    pub open spec fn tag_at(&self, i: int) -> Seq<u8> { self.status_at(i).req.entries@[0].data@ }

    /// [fix F9] The index answers exactly for the pending payloads, with the request's id.
    pub proof fn lemma_tag_key(&self, key: Vec<u8>)
        requires self.wf(),
        ensures
            self.pending_ids@.contains_key(key) <==> self.has_tag(key@),
            self.pending_ids@.contains_key(key) ==> exists|i: int| 0 <= i < self.len() && key@ == self.tag_at(i)
                && self.pending_ids@[key] == #[trigger] self.read_index_queue@[i],
    {
        reveal(ReadOnly::ids_ok);
        if self.has_tag(key@) {
            let i = choose|i: int| 0 <= i < self.len() && #[trigger] self.status_at(i).req.entries@[0].data@ == key@;
            assert(self.indexed(i));
            let k = choose|k: Vec<u8>| #![trigger self.pending_ids@.contains_key(k)]
                self.pending_ids@.contains_key(k) && k@ == self.tag_at(i) && self.pending_ids@[k] == self.read_index_queue@[i];
            crate::ports::raftrs::shims::lemma_vec_u8_same_key(k, key);
        }
        if self.pending_ids@.contains_key(key) {
            let i = choose|i: int| #![trigger self.read_index_queue@[i]]
                0 <= i < self.len() && key@ == self.tag_at(i) && self.pending_ids@[key] == self.read_index_queue@[i];
            assert(self.status_at(i).req.entries@[0].data@ == key@);
        }
    }

    /// [fix F9] The pending payloads are distinct: the index maps each to its own request.
    pub proof fn lemma_tags_distinct(&self, a: int, b: int)
        requires self.wf(), 0 <= a < self.len(), 0 <= b < self.len(), a != b,
        ensures self.tag_at(a) != self.tag_at(b),
    {
        reveal(ReadOnly::ids_ok);
        if self.tag_at(a) == self.tag_at(b) {
            assert(self.indexed(a));
            assert(self.indexed(b));
            let ka = choose|k: Vec<u8>| #![trigger self.pending_ids@.contains_key(k)]
                self.pending_ids@.contains_key(k) && k@ == self.tag_at(a) && self.pending_ids@[k] == self.read_index_queue@[a];
            let kb = choose|k: Vec<u8>| #![trigger self.pending_ids@.contains_key(k)]
                self.pending_ids@.contains_key(k) && k@ == self.tag_at(b) && self.pending_ids@[k] == self.read_index_queue@[b];
            crate::ports::raftrs::shims::lemma_vec_u8_same_key(ka, kb);
            assert(self.ctx_at(a) != self.ctx_at(b));
        }
    }

    /// [A8] The queue positions of a context: none, or the one.
    pub proof fn lemma_pos(&self, ctx: Seq<u8>)
        requires self.wf(), self.has_ctx(ctx),
        ensures 0 <= self.pos_of(ctx) < self.len(), self.ctx_at(self.pos_of(ctx)) == ctx,
            forall|i: int| 0 <= i < self.len() && #[trigger] self.ctx_at(i) == ctx ==> i == self.pos_of(ctx),
    {
        let k = self.pos_of(ctx);
        assert forall|i: int| 0 <= i < self.len() && #[trigger] self.ctx_at(i) == ctx implies i == k by {
            if i != k { assert(self.ctx_at(i) != self.ctx_at(k)); }
        }
    }

    /// [A8] A key is in the map iff its bytes are a pending context.
    pub proof fn lemma_key_pending(&self, k: Vec<u8>)
        requires self.wf(),
        ensures self.pending_read_index@.contains_key(k) <==> self.has_ctx(k@),
    {
        if self.pending_read_index@.contains_key(k) {
            let i = choose|i: int| 0 <= i < self.len() && #[trigger] self.read_index_queue@[i] == k;
            assert(self.ctx_at(i) == k@);
        }
        if self.has_ctx(k@) {
            let i = choose|i: int| 0 <= i < self.len() && #[trigger] self.ctx_at(i) == k@;
            crate::ports::raftrs::shims::lemma_vec_u8_same_key(self.read_index_queue@[i], k);
            assert(self.pending_read_index@.contains_key(self.read_index_queue@[i]));
        }
    }

    pub fn new(option: ReadOnlyOption) -> (out: ReadOnly)
        ensures out.option == option, out.len() == 0, out.wf(),
    {
        let out = ReadOnly {
            option,
            pending_read_index: HashMap::default(),
            read_index_queue: VecDeque::new(),
            pending_ids: HashMap::default(), // [fix F9]
            next_id: 0, // [fix F9]
        };
        proof { reveal(ReadOnly::ids_ok); } // [fix F9] the empty index
        out
    }
}

// [port, A8] The read bookkeeping, verified against the shape above; the
// spec's `pending_reads` is its view (coupling.rs `reads_view`).
impl ReadOnly {

    /// Adds a read only request into readonly struct and returns the context
    /// that the heartbeats confirming it carry.
    ///
    /// A request is queued under an id unique within this `ReadOnly` (one
    /// leader term), not under its request context: a heartbeat response to an
    /// earlier round must not confirm a later request, even one that reuses the
    /// context. A request whose context is already pending is not queued again;
    /// the pending request's id is returned.
    ///
    /// `index` is the commit index of the raft state machine when it received
    /// the read only request.
    ///
    /// `m` is the original read only request message from the local or remote node.
    // [fix F9] the whole function (raft-rs queued a request under its context)
    pub fn add_request(&mut self, index: u64, req: Message, self_id: u64) -> (id: Vec<u8>)
        requires old(self).wf(), req.entries@.len() > 0, old(self).next_id < u64::MAX,
        ensures
            self.wf(), self.option == old(self).option, self.has_ctx(id@),
            self.next_id >= old(self).next_id,
            old(self).has_tag(req.entries@[0].data@) ==> *self == *old(self),
            !old(self).has_tag(req.entries@[0].data@) ==> {
                &&& id@ == id_bytes(old(self).next_id)
                &&& self.next_id == old(self).next_id + 1
                &&& self.len() == old(self).len() + 1
                &&& forall|i: int| 0 <= i < old(self).len() ==>
                        #[trigger] self.read_index_queue@[i] == old(self).read_index_queue@[i]
                        && self.status_at(i) == old(self).status_at(i)
                &&& self.ctx_at(old(self).len()) == id@
                &&& self.status_at(old(self).len()).req == req
                &&& self.status_at(old(self).len()).index == index
                &&& self.status_at(old(self).len()).acks@ == Set::<u64>::empty().insert(self_id)
            },
    {
        // [port, T2, T3] `Bytes` derefs to the slice; the lookup goes through an owned copy of the key
        let key: Vec<u8> = crate::ports::raftrs::shims::slice_to_vec(req.entries[0].data.as_slice());
        proof { self.lemma_tag_key(key); }
        match self.pending_ids.get(&key) {
            Some(id) => {
                let out = id.clone();
                proof {
                    let i = choose|i: int| 0 <= i < self.len() && key@ == self.tag_at(i)
                        && self.pending_ids@[key] == #[trigger] self.read_index_queue@[i];
                    assert(out@ == self.ctx_at(i));
                }
                return out;
            }
            None => {}
        }
        let ghost pre = *self;
        let id = crate::ports::raftrs::shims::u64_le_bytes(self.next_id); // [port, T3] `self.next_id.to_le_bytes().to_vec()`
        self.next_id += 1;
        let key3 = key.clone();
        proof { assert(key3@ =~= key@); crate::ports::raftrs::shims::lemma_vec_u8_same_key(key3, key); }
        self.pending_ids.insert(key3, id.clone()); // [port, T3] upstream's key is `request_ctx.to_vec()`, the same bytes
        // the new id is no pending request's: those are below `pre.next_id`
        proof {
            assert(!pre.has_ctx(id@)) by {
                if pre.has_ctx(id@) {
                    let j = choose|j: int| 0 <= j < pre.len() && #[trigger] pre.ctx_at(j) == id@;
                    assert(pre.status_at(j).req.entries@.len() > 0);
                    let m = choose|m: u64| #![trigger id_bytes(m)] m < pre.next_id && pre.ctx_at(j) == id_bytes(m);
                    lemma_id_bytes_injective(m, pre.next_id);
                }
            }
        }
        let mut acks = HashSet::<u64>::default();
        acks.insert(self_id);
        let status = ReadIndexStatus { req, index, acks };
        let key2 = id.clone();
        proof {
            assert(key2@ =~= id@);
            crate::ports::raftrs::shims::lemma_vec_u8_same_key(key2, id);
            pre.lemma_key_pending(id);
        }
        self.pending_read_index.insert(key2, status);
        self.read_index_queue.push_back(id.clone());
        proof {
            let n = pre.len();
            let idc = self.read_index_queue@[n];
            assert(idc@ == id@);
            crate::ports::raftrs::shims::lemma_vec_u8_same_key(idc, id);
            assert forall|i: int| 0 <= i < n implies
                #[trigger] self.read_index_queue@[i] == pre.read_index_queue@[i]
                && self.status_at(i) == pre.status_at(i) by {
                assert(pre.read_index_queue@[i] != id) by {
                    if pre.read_index_queue@[i] == id { assert(pre.ctx_at(i) == id@); assert(pre.has_ctx(id@)); }
                }
            }
            assert forall|i: int, j: int| 0 <= i < self.len() && 0 <= j < self.len() && i != j
                implies #[trigger] self.ctx_at(i) != #[trigger] self.ctx_at(j) by {
                if i < n && j < n {
                    assert(pre.ctx_at(i) != pre.ctx_at(j));
                } else if i < n {
                    assert(self.ctx_at(j) == id@);
                    if pre.ctx_at(i) == id@ { assert(pre.has_ctx(id@)); }
                } else {
                    assert(self.ctx_at(i) == id@);
                    if pre.ctx_at(j) == id@ { assert(pre.has_ctx(id@)); }
                }
            }
            assert forall|k: Vec<u8>| #[trigger] self.pending_read_index@.contains_key(k)
                implies exists|i: int| 0 <= i < self.len() && #[trigger] self.read_index_queue@[i] == k by {
                if k == id {
                    assert(self.read_index_queue@[n] == k);
                } else {
                    assert(pre.pending_read_index@.contains_key(k));
                    let i = choose|i: int| 0 <= i < pre.len() && #[trigger] pre.read_index_queue@[i] == k;
                    assert(self.read_index_queue@[i] == k);
                }
            }
            assert forall|i: int| 0 <= i < self.len() implies {
                &&& (#[trigger] self.status_at(i)).req.entries@.len() > 0
                &&& exists|m: u64| #![trigger id_bytes(m)] m < self.next_id && self.ctx_at(i) == id_bytes(m)
            } by {
                if i < n {
                    assert(pre.status_at(i).req.entries@.len() > 0);
                    let m = choose|m: u64| #![trigger id_bytes(m)] m < pre.next_id && pre.ctx_at(i) == id_bytes(m);
                    assert(self.ctx_at(i) == id_bytes(m));
                } else {
                    assert(self.ctx_at(i) == id_bytes(pre.next_id));
                }
            }
            assert(self.has_ctx(id@)) by { assert(self.ctx_at(n) == id@); }
            // [fix F9] the index gains the new request's payload, which was not pending
            assert(!pre.pending_ids@.contains_key(key3)) by { pre.lemma_tag_key(key3); }
            let vid = self.pending_ids@[key3];
            assert(vid@ =~= id@);
            crate::ports::raftrs::shims::lemma_vec_u8_same_key(vid, idc);
            assert(self.pending_ids@ == pre.pending_ids@.insert(key3, self.read_index_queue@[n]));
            assert forall|i: int| 0 <= i < pre.len() implies #[trigger] self.read_index_queue@[i] == pre.read_index_queue@[i]
                && self.tag_at(i) == pre.tag_at(i) by {
                assert(self.status_at(i) == pre.status_at(i));
            }
            assert(self.status_at(n).req == req);
            ReadOnly::lemma_ids_ok_push(pre, *self, key3);
        }
        id
    }

    /// Notifies the ReadOnly struct that the raft state machine received
    /// an acknowledgment of the heartbeat that attached with the read only request
    /// context.
    // [port, T3] the acknowledger set is returned by copy, not by reference
    // (a borrow out of `get_mut`'s result has no Verus form); the lookup goes
    // through an owned copy of the key
    pub fn recv_ack(&mut self, id: u64, ctx: &[u8]) -> (r: Option<HashSet<u64>>)
        requires old(self).wf(),
        ensures
            self.wf(), self.option == old(self).option, self.next_id == old(self).next_id, // [fix F9]
            self.read_index_queue@ == old(self).read_index_queue@,
            (r is None) == !old(self).has_ctx(ctx@),
            r is None ==> self.pending_read_index@ == old(self).pending_read_index@,
            r is Some ==> ({
                let k = old(self).pos_of(ctx@);
                &&& forall|i: int| 0 <= i < self.len() && i != k ==> #[trigger] self.status_at(i) == old(self).status_at(i)
                &&& self.status_at(k).req == old(self).status_at(k).req
                &&& self.status_at(k).index == old(self).status_at(k).index
                &&& self.status_at(k).acks@ == old(self).status_at(k).acks@.insert(id)
                &&& r.unwrap()@ == self.status_at(k).acks@
            }),
    {
        let key: Vec<u8> = crate::ports::raftrs::shims::slice_to_vec(ctx);
        proof {
            self.lemma_key_pending(key);
            crate::ports::raftrs::shims::axiom_key_of::<Vec<u8>>(&key);
        }
        let ghost pre = *self;
        let r = match self.pending_read_index.get_mut(&key) {
            Some(rs) => {
                let ghost rs0 = *rs;
                rs.acks.insert(id);
                proof { assert(*rs == (ReadIndexStatus { acks: rs.acks, ..rs0 })); }
                Some(crate::ports::raftrs::shims::clone_id_set(&rs.acks))
            }
            None => None,
        };
        proof {
            assert forall|i: int, j: int| 0 <= i < self.len() && 0 <= j < self.len() && i != j
                implies #[trigger] self.ctx_at(i) != #[trigger] self.ctx_at(j) by {
                assert(pre.ctx_at(i) != pre.ctx_at(j));
            }
            if r is None {
                assert(!pre.pending_read_index@.contains_key(key));
                assert(self.pending_read_index@ == pre.pending_read_index@);
                assert forall|i: int| 0 <= i < self.len() implies self.pending_read_index@.contains_key(#[trigger] self.read_index_queue@[i]) by {
                    assert(pre.pending_read_index@.contains_key(pre.read_index_queue@[i]));
                }
                assert forall|kk: Vec<u8>| #[trigger] self.pending_read_index@.contains_key(kk)
                    implies exists|i: int| 0 <= i < self.len() && #[trigger] self.read_index_queue@[i] == kk by {
                    assert(pre.pending_read_index@.contains_key(kk));
                }
                assert forall|i: int| 0 <= i < self.len() implies {
                    &&& (#[trigger] self.status_at(i)).req.entries@.len() > 0
                    &&& exists|m: u64| #![trigger id_bytes(m)] m < self.next_id && self.ctx_at(i) == id_bytes(m)
                } by {
                    assert(pre.status_at(i).req.entries@.len() > 0);
                    let m = choose|m: u64| #![trigger id_bytes(m)] m < pre.next_id && pre.ctx_at(i) == id_bytes(m);
                    assert(self.ctx_at(i) == id_bytes(m));
                }
                // [fix F9] the index is untouched and every request keeps its payload
                assert forall|i: int| 0 <= i < self.len() implies #[trigger] self.read_index_queue@[i] == pre.read_index_queue@[i]
                    && self.tag_at(i) == pre.tag_at(i) by {
                    assert(self.status_at(i) == pre.status_at(i));
                }
                ReadOnly::lemma_ids_ok_frame(pre, *self);
            } else {
                assert(pre.pending_read_index@.contains_key(key));
                assert(pre.has_ctx(ctx@));
                pre.lemma_pos(ctx@);
                let k = pre.pos_of(ctx@);
                let qk = pre.read_index_queue@[k];
                crate::ports::raftrs::shims::lemma_vec_u8_same_key(qk, key);
                assert(qk == key);
                let st = self.pending_read_index@[key];
                assert(self.pending_read_index@ == pre.pending_read_index@.insert(key, st));
                assert(st.req == pre.pending_read_index@[key].req);
                assert(st.index == pre.pending_read_index@[key].index);
                assert(st.acks@ == pre.pending_read_index@[key].acks@.insert(id));
                assert(self.status_at(k) == st);
                assert forall|i: int| 0 <= i < self.len() implies self.pending_read_index@.contains_key(#[trigger] self.read_index_queue@[i]) by {
                    assert(pre.pending_read_index@.contains_key(pre.read_index_queue@[i]));
                }
                assert forall|i: int| 0 <= i < self.len() && i != k implies #[trigger] self.status_at(i) == pre.status_at(i) by {
                    assert(pre.read_index_queue@[i] != key) by {
                        if pre.read_index_queue@[i] == key { assert(pre.ctx_at(i) == ctx@); }
                    }
                }
                assert forall|kk: Vec<u8>| #[trigger] self.pending_read_index@.contains_key(kk)
                    implies exists|i: int| 0 <= i < self.len() && #[trigger] self.read_index_queue@[i] == kk by {
                    assert(pre.pending_read_index@.contains_key(kk));
                }
                assert forall|i: int| 0 <= i < self.len() implies {
                    &&& (#[trigger] self.status_at(i)).req.entries@.len() > 0
                    &&& exists|m: u64| #![trigger id_bytes(m)] m < self.next_id && self.ctx_at(i) == id_bytes(m)
                } by {
                    assert(pre.status_at(i).req.entries@.len() > 0);
                    if i == k { assert(self.status_at(i).req == pre.status_at(i).req); }
                    let m = choose|m: u64| #![trigger id_bytes(m)] m < pre.next_id && pre.ctx_at(i) == id_bytes(m);
                    assert(self.ctx_at(i) == id_bytes(m));
                }
                // [fix F9] the index is untouched and every request keeps its payload
                assert forall|i: int| 0 <= i < self.len() implies #[trigger] self.read_index_queue@[i] == pre.read_index_queue@[i]
                    && self.tag_at(i) == pre.tag_at(i) by {
                    if i == k { assert(self.status_at(i).req == pre.status_at(i).req); } else { assert(self.status_at(i) == pre.status_at(i)); }
                }
                ReadOnly::lemma_ids_ok_frame(pre, *self);
            }
        }
        r
    }

    /// Advances the read only request queue kept by the ReadOnly struct.
    /// It dequeues the requests until it finds the read only request that has
    /// the same context as the given `ctx`.
    // [port, T3] `iter().position(closure)` as an index loop (the closure's
    // `fatal!` stays: a queued context is always pending under `wf`); the
    // popped statuses are moved out in queue order
    pub fn advance(&mut self, ctx: &[u8], logger: &Logger) -> (rss: Vec<ReadIndexStatus>)
        requires old(self).wf(),
        ensures
            self.wf(), self.option == old(self).option, self.next_id == old(self).next_id, // [fix F9]
            !old(self).has_ctx(ctx@) ==> self.pending_read_index@ == old(self).pending_read_index@
                && self.read_index_queue@ == old(self).read_index_queue@ && rss@.len() == 0,
            old(self).has_ctx(ctx@) ==> ({
                let k = old(self).pos_of(ctx@);
                &&& rss@.len() == k + 1
                &&& self.len() == old(self).len() - (k + 1)
                &&& forall|i: int| 0 <= i <= k ==> #[trigger] rss@[i] == old(self).status_at(i)
                &&& forall|i: int| 0 <= i < self.len() ==>
                        #[trigger] self.read_index_queue@[i] == old(self).read_index_queue@[i + k + 1]
                        && self.status_at(i) == old(self).status_at(i + k + 1)
            }),
    {
        let ghost pre = *self;
        let mut rss: Vec<ReadIndexStatus> = Vec::new();
        let mut found: Option<usize> = None;
        let mut i: usize = 0;
        let n = self.read_index_queue.len();
        proof { assert(n as int == pre.len()); }
        while i < n && found.is_none()
            invariant
                *self == pre, self.wf(), n as int == pre.len(),
                0 <= i <= n,
                found is None ==> forall|j: int| 0 <= j < i ==> #[trigger] self.ctx_at(j) != ctx@,
                found is Some ==> (found.unwrap() as int) < self.len() && self.ctx_at(found.unwrap() as int) == ctx@,
            decreases n - i,
        {
            let x = &self.read_index_queue[i];
            if !self.pending_read_index.contains_key(x) {
                fatal!(logger, "cannot find correspond read state from pending map");
            }
            if crate::ports::raftrs::shims::bytes_eq(x.as_slice(), ctx) {
                found = Some(i);
            }
            i += 1;
        }
        proof {
            if found is None {
                assert(i == n);
                assert(!pre.has_ctx(ctx@)) by {
                    if pre.has_ctx(ctx@) {
                        let j = choose|j: int| 0 <= j < pre.len() && #[trigger] pre.ctx_at(j) == ctx@;
                        assert(pre.ctx_at(j) != ctx@);
                    }
                }
            } else {
                assert(pre.has_ctx(ctx@));
                pre.lemma_pos(ctx@);
            }
        }
        if let Some(i) = found {
            let ghost k = pre.pos_of(ctx@);
            proof {
                assert(i as int == k);
                assert forall|a: int, b: int| 0 <= a < pre.len() && 0 <= b < pre.len() && a != b
                    implies #[trigger] pre.tag_at(a) != #[trigger] pre.tag_at(b) by {
                    pre.lemma_tags_distinct(a, b);
                }
            }
            let mut j: usize = 0;
            while j <= i
                invariant
                    j <= i + 1, (i as int) == k, 0 <= k < pre.len(), pre.len() <= usize::MAX,
                    pre.wf(),
                    self.option == pre.option,
                    self.len() == pre.len() - j,
                    rss@.len() == j,
                    forall|t: int| 0 <= t < j ==> #[trigger] rss@[t] == pre.status_at(t),
                    forall|t: int| 0 <= t < self.len() ==> #[trigger] self.read_index_queue@[t] == pre.read_index_queue@[t + j],
                    forall|kk: Vec<u8>| #[trigger] self.pending_read_index@.contains_key(kk) ==> pre.pending_read_index@.contains_key(kk)
                        && self.pending_read_index@[kk] == pre.pending_read_index@[kk],
                    forall|kk: Vec<u8>| #[trigger] self.pending_read_index@.contains_key(kk) ==>
                        exists|t: int| 0 <= t < self.len() && #[trigger] self.read_index_queue@[t] == kk,
                    forall|t: int| 0 <= t < self.len() ==> self.pending_read_index@.contains_key(#[trigger] self.read_index_queue@[t]),
                    // [fix F9] the index holds exactly the requests still queued
                    self.next_id == pre.next_id,
                    self.ids_ok(),
                    forall|t: int| 0 <= t < self.len() ==> #[trigger] self.tag_at(t) == pre.tag_at(t + j),
                    forall|a: int, b: int| 0 <= a < pre.len() && 0 <= b < pre.len() && a != b
                        ==> #[trigger] pre.tag_at(a) != #[trigger] pre.tag_at(b),
                decreases i + 1 - j,
            {
                let ghost pre_j = *self;
                let ghost jj = j as int;
                let rs = self.read_index_queue.pop_front().unwrap();
                proof {
                    assert(pre_j.read_index_queue@[0] == rs);
                    assert(rs == pre.read_index_queue@[jj]);
                    assert(pre_j.pending_read_index@.contains_key(rs));
                    assert(self.read_index_queue@ == pre_j.read_index_queue@.subrange(1, pre_j.read_index_queue@.len() as int));
                    crate::ports::raftrs::shims::axiom_key_of::<Vec<u8>>(&rs);
                }
                let status = self.pending_read_index.remove(&rs).unwrap();
                proof {
                    assert(status == pre_j.pending_read_index@[rs]);
                    assert(status == pre.status_at(jj));
                    assert(pre.status_at(jj).req.entries@.len() > 0);
                }
                // [port, T3] the owned key of `status.req.entries[0].data.as_ref()`
                let tk: Vec<u8> = crate::ports::raftrs::shims::slice_to_vec(status.req.entries[0].data.as_slice());
                proof { crate::ports::raftrs::shims::axiom_key_of::<Vec<u8>>(&tk); }
                self.pending_ids.remove(&tk); // [fix F9]
                proof {
                    assert(tk@ == pre.tag_at(jj));
                    assert(pre_j.tag_at(0) == pre.tag_at(jj));
                    assert(self.pending_ids@ == pre_j.pending_ids@.remove(tk));
                    assert(self.pending_read_index@ == pre_j.pending_read_index@.remove(rs));
                    assert forall|t: int| #![trigger self.read_index_queue@[t]] 0 <= t < self.len() implies
                        self.read_index_queue@[t] == pre_j.read_index_queue@[t + 1] && self.tag_at(t) == pre_j.tag_at(t + 1) by {
                        assert(self.read_index_queue@[t] == pre_j.read_index_queue@[t + 1]);
                        assert(pre_j.read_index_queue@[t + 1] == pre.read_index_queue@[t + 1 + jj]);
                        assert(pre.ctx_at(jj) != pre.ctx_at(t + 1 + jj));
                        assert(self.read_index_queue@[t] != rs);
                    }
                    assert forall|t: int| #![trigger pre_j.tag_at(t)] 1 <= t < pre_j.len() implies
                        pre_j.tag_at(t) != pre_j.tag_at(0) by {
                        assert(pre.tag_at(t + jj) != pre.tag_at(jj));
                    }
                    ReadOnly::lemma_ids_ok_pop(pre_j, *self, tk);
                    assert forall|t: int| 0 <= t < self.len() implies #[trigger] self.tag_at(t) == pre.tag_at(t + (jj + 1)) by {
                        assert(self.read_index_queue@[t] == pre_j.read_index_queue@[t + 1]);
                        assert(pre_j.tag_at(t + 1) == pre.tag_at(t + 1 + jj));
                    }
                }
                rss.push(status);
                proof {
                    assert(self.pending_read_index@ == pre_j.pending_read_index@.remove(rs));
                    assert(status == pre_j.pending_read_index@[rs]);
                    assert(status == pre.status_at(jj));
                    assert(self.len() == pre.len() - (jj + 1));
                    assert forall|t: int| 0 <= t < self.len() implies
                        #[trigger] self.read_index_queue@[t] == pre.read_index_queue@[t + (jj + 1)] by {
                        assert(self.read_index_queue@[t] == pre_j.read_index_queue@[t + 1]);
                    }
                    assert forall|kk: Vec<u8>| #[trigger] self.pending_read_index@.contains_key(kk) implies
                        exists|t: int| 0 <= t < self.len() && #[trigger] self.read_index_queue@[t] == kk by {
                        assert(pre_j.pending_read_index@.contains_key(kk));
                        let t = choose|t: int| 0 <= t < pre_j.len() && #[trigger] pre_j.read_index_queue@[t] == kk;
                        assert(kk != rs);
                        assert(t != 0);
                        assert(self.read_index_queue@[t - 1] == kk);
                    }
                    assert forall|t: int| 0 <= t < self.len() implies
                        self.pending_read_index@.contains_key(#[trigger] self.read_index_queue@[t]) by {
                        let kk = self.read_index_queue@[t];
                        assert(kk == pre.read_index_queue@[t + (jj + 1)]);
                        assert(pre_j.read_index_queue@[t + 1] == kk);
                        assert(pre_j.pending_read_index@.contains_key(kk));
                        // the popped key is another context: the queue's contexts are distinct
                        assert(pre.ctx_at(jj) != pre.ctx_at(t + (jj + 1)));
                        assert(kk != rs);
                    }
                }
                j += 1;
            }
            proof {
                assert(self.len() == pre.len() - (k + 1));
                assert forall|t: int| 0 <= t < self.len() implies
                    #[trigger] self.read_index_queue@[t] == pre.read_index_queue@[t + k + 1]
                    && self.status_at(t) == pre.status_at(t + k + 1) by {
                    assert(self.pending_read_index@.contains_key(self.read_index_queue@[t]));
                }
                assert forall|a: int, b: int| 0 <= a < self.len() && 0 <= b < self.len() && a != b
                    implies #[trigger] self.ctx_at(a) != #[trigger] self.ctx_at(b) by {
                    assert(self.ctx_at(a) == pre.ctx_at(a + k + 1));
                    assert(self.ctx_at(b) == pre.ctx_at(b + k + 1));
                    assert(pre.ctx_at(a + k + 1) != pre.ctx_at(b + k + 1));
                }
                assert forall|t: int| 0 <= t < self.len() implies {
                    &&& (#[trigger] self.status_at(t)).req.entries@.len() > 0
                    &&& exists|m: u64| #![trigger id_bytes(m)] m < self.next_id && self.ctx_at(t) == id_bytes(m)
                } by {
                    assert(self.status_at(t) == pre.status_at(t + k + 1));
                    assert(pre.status_at(t + k + 1).req.entries@.len() > 0);
                    assert(self.ctx_at(t) == pre.ctx_at(t + k + 1));
                    let m = choose|m: u64| #![trigger id_bytes(m)] m < pre.next_id && pre.ctx_at(t + k + 1) == id_bytes(m);
                    assert(self.ctx_at(t) == id_bytes(m));
                }
            }
        }
        rss
    }

    /// Returns the context of the last pending read only request in ReadOnly struct.
    // [port, T3] `back().cloned()` as an index of the last element (`back` has no vstd spec)
    pub fn last_pending_request_ctx(&self) -> (r: Option<Vec<u8>>)
        ensures
            (r is Some) == (self.len() > 0),
            r is Some ==> r.unwrap()@ == self.ctx_at(self.len() - 1),
    {
        let n = self.read_index_queue.len();
        if n > 0 {
            let v = self.read_index_queue[n - 1].clone();
            proof { assert(v@ =~= self.read_index_queue@[n - 1]@); }
            Some(v)
        } else {
            None
        }
    }

    #[inline]
    pub fn pending_read_count(&self) -> (r: usize)
        ensures r == self.len(),
    {
        self.read_index_queue.len()
    }
}

} // verus!

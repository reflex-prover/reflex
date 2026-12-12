//! Port of rust-libp2p `protocols/kad/src/query/peers/fixed.rs` (pinned: third_party/libp2p-kad.lock).
//! Seeded verbatim by scripts/port_seed_kad.py (import re-anchoring and dropping proc-macro
//! attributes only); every further edit is logged in docs/ghost-log/libp2p/port-audit.md.

// Copyright 2019 Parity Technologies (UK) Ltd.
//
// Permission is hereby granted, free of charge, to any person obtaining a
// copy of this software and associated documentation files (the "Software"),
// to deal in the Software without restriction, including without limitation
// the rights to use, copy, modify, merge, publish, distribute, sublicense,
// and/or sell copies of the Software, and to permit persons to whom the
// Software is furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in
// all copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS
// OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
// FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
// DEALINGS IN THE SOFTWARE.

use std::{collections::hash_map::Entry, num::NonZeroUsize, vec};

use crate::ports::kad::shims::fnv::FnvHashMap;

use super::*;
use vstd::prelude::*; // [port, K2]
#[allow(unused_imports)]
use vstd::std_specs::iter::IteratorSpec; // [port, K3]

verus! { // [port, K2] the waiting counter: `-= 1` must not underflow, `+= 1` must not overflow

broadcast use { // [port, K2] `get_mut`'s spec is the crate's one (`axiom_key_of`)
    crate::ports::kad::shims::libp2p_identity::axiom_peer_id_key_model,
    crate::ports::kad::shims::fnv::axiom_fnv_builds_valid_hashers,
    crate::ports::raftrs::shims::group_get_mut, crate::ports::hash_wf::group_hash_wf, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs

/// A peer iterator for a fixed set of peers.
pub(crate) struct FixedPeersIter {
    /// The permitted parallelism, i.e. number of pending results.
    parallelism: NonZeroUsize,

    /// The state of peers emitted by the iterator.
    peers: FnvHashMap<PeerId, PeerState>,

    /// The backlog of peers that can still be emitted.
    iter: vec::IntoIter<PeerId>,

    /// The internal state of the iterator.
    state: State,

    /// [port, K3, I] The peers the iterator was built with.
    gmembers: Ghost<Set<PeerId>>,
}

#[derive(Debug, PartialEq, Eq, Structural)] // [port, K3, T9-derive] Structural: exec `==` visible to specs
enum State {
    Waiting { num_waiting: usize },
    Finished,
}

#[derive(Copy, Clone, PartialEq, Eq)]
enum PeerState {
    /// The iterator is waiting for a result to be reported back for the peer.
    Waiting,

    /// The iterator has been informed that the attempt to contact the peer failed.
    Failed,

    /// The iterator has been informed of a successful result from the peer.
    Succeeded,
}

/// [port, K2] The peers the iterator is waiting for.
spec fn waiting_set(m: Map<PeerId, PeerState>) -> Set<PeerId> {
    m.dom().filter(|p: PeerId| m[p] == PeerState::Waiting)
}

/// [port, K2] Marking a waiting peer as answered removes it from the waiting set.
proof fn lemma_answered(m: Map<PeerId, PeerState>, k: PeerId, s: PeerState)
    requires m.contains_key(k), m[k] == PeerState::Waiting, s != PeerState::Waiting,
    ensures
        waiting_set(m).len() >= 1,
        waiting_set(m.insert(k, s)).len() == waiting_set(m).len() - 1,
{
    assert(waiting_set(m).contains(k));
    assert(waiting_set(m.insert(k, s)) =~= waiting_set(m).remove(k));
}

/// [port, K2] Emitting a new peer adds it to the waiting set.
proof fn lemma_emitted(m: Map<PeerId, PeerState>, k: PeerId)
    requires !m.contains_key(k),
    ensures waiting_set(m.insert(k, PeerState::Waiting)).len() == waiting_set(m).len() + 1,
{
    assert(waiting_set(m.insert(k, PeerState::Waiting)) =~= waiting_set(m).insert(k));
}

impl FixedPeersIter {
    /// [port, K2] The counter of a waiting iterator is the number of peers it waits for.
    #[verifier::prophetic] // [port, K3] the backlog is read through its prophecy
    pub(crate) closed spec fn wf(&self) -> bool {
        &&& match self.state {
            State::Waiting { num_waiting } => num_waiting == waiting_set(self.peers@).len(),
            State::Finished => true,
        }
        // [port, K3] every peer emitted or still in the backlog is one the iterator was built with
        &&& forall|p: PeerId| #[trigger] self.peers@.contains_key(p) ==> self.gmembers@.contains(p)
        &&& forall|i: int| 0 <= i < self.iter.remaining().len() ==> self.gmembers@.contains(#[trigger] self.iter.remaining()[i])
    }

    /// [port, K3] The peers the iterator was built with.
    pub(crate) closed spec fn members(&self) -> Set<PeerId> { self.gmembers@ }

    /// [port, K3] The iterator has finished.
    pub(crate) closed spec fn spec_finished(&self) -> bool { self.state == State::Finished }

    /// [port, K3-5] The peers the iterator has emitted (each once).
    pub(crate) closed spec fn emitted(&self) -> Set<PeerId> { self.peers@.dom() }

    // [port, K2, T13-shell] the rest of `new`, after its `collect` (the generic shell is below, outside
    // `verus!`: Verus cannot translate the bound `I: IntoIterator<Item = PeerId>`)
    pub(crate) fn new_collected(peers: Vec<PeerId>, parallelism: NonZeroUsize) -> (r: Self)
        ensures r.wf(), r.members() == peers@.to_set(), !r.spec_finished(), // [port, K2] contract; [port, K3] the members
            r.emitted() == Set::<PeerId>::empty(), // [port, K3-5]
    {
        proof { assert(waiting_set(Map::<PeerId, PeerState>::empty()) =~= Set::empty()); }
        let ghost m = peers@.to_set(); // [port, K3]
        // [port, K3, I] the backlog is bound so that its elements can be followed into the ghost members
        let iter = peers.into_iter();
        proof {
            assert forall|i: int| 0 <= i < iter.remaining().len() implies m.contains(#[trigger] iter.remaining()[i]) by {
                assert(iter.remaining()[i] == peers@[i]);
            }
        }

        Self {
            parallelism,
            peers: FnvHashMap::default(),
            iter,
            state: State::Waiting { num_waiting: 0 },
            gmembers: Ghost(m), // [port, K3, I]
        }
    }

    /// Callback for delivering the result of a successful request to a peer.
    ///
    /// If the iterator is currently waiting for a result from `peer`,
    /// the iterator state is updated and `true` is returned. In that
    /// case, after calling this function, `next` should eventually be
    /// called again to obtain the new state of the iterator.
    ///
    /// If the iterator is finished, it is not currently waiting for a
    /// result from `peer`, or a result for `peer` has already been reported,
    /// calling this function has no effect and `false` is returned.
    pub(crate) fn on_success(&mut self, peer: &PeerId) -> bool
        requires old(self).wf(), // [port, K2] contract
        ensures self.wf(), self.members() == old(self).members(), self.spec_finished() == old(self).spec_finished(), // [port, K3]
            self.emitted() == old(self).emitted(), // [port, K3-5]
    {
        let ghost before = self.peers@; // [port, K2]
        // [port, T3-edition] let chain (edition 2024) -> nested `if`, same evaluation order
        if let State::Waiting { num_waiting } = &mut self.state {
            if let Some(state @ PeerState::Waiting) = self.peers.get_mut(peer) {
            *state = PeerState::Succeeded;
            proof { lemma_answered(before, *peer, PeerState::Succeeded); } // [port, K2]
            *num_waiting -= 1;
            return true;
            }
        }
        proof { assert(self.peers@ == before); } // [port, K2] the borrows ended: nothing was written
        false
    }

    /// Callback for informing the iterator about a failed request to a peer.
    ///
    /// If the iterator is currently waiting for a result from `peer`,
    /// the iterator state is updated and `true` is returned. In that
    /// case, after calling this function, `next` should eventually be
    /// called again to obtain the new state of the iterator.
    ///
    /// If the iterator is finished, it is not currently waiting for a
    /// result from `peer`, or a result for `peer` has already been reported,
    /// calling this function has no effect and `false` is returned.
    pub(crate) fn on_failure(&mut self, peer: &PeerId) -> bool
        requires old(self).wf(), // [port, K2] contract
        ensures self.wf(), self.members() == old(self).members(), self.spec_finished() == old(self).spec_finished(), // [port, K3]
            self.emitted() == old(self).emitted(), // [port, K3-5]
    {
        let ghost before = self.peers@; // [port, K2]
        // [port, T3-edition] let chain (edition 2024) -> nested `if`, same evaluation order
        if let State::Waiting { num_waiting } = &mut self.state {
            if let Some(state @ PeerState::Waiting) = self.peers.get_mut(peer) {
            *state = PeerState::Failed;
            proof { lemma_answered(before, *peer, PeerState::Failed); } // [port, K2]
            *num_waiting -= 1;
            return true;
            }
        }
        proof { assert(self.peers@ == before); } // [port, K2] the borrows ended: nothing was written
        false
    }

    pub(crate) fn finish(&mut self)
        requires old(self).wf(), // [port, K3] contract
        ensures self.wf(), self.spec_finished(), self.members() == old(self).members(),
            self.emitted() == old(self).emitted(), // [port, K3-5]
    {
        if let State::Waiting { .. } = self.state {
            self.state = State::Finished
        }
    }

    /// Checks whether the iterator has finished.
    pub(crate) fn is_finished(&self) -> (r: bool)
        ensures r == self.spec_finished(), // [port, K3] contract
    {
        self.state == State::Finished
    }

    #[verifier::exec_allows_no_decreases_clause] // [port, K2] the backlog shrinks, unmeasured here
    pub(crate) fn next(&mut self) -> (r: PeersIterState<'_>)
        requires old(self).wf(), // [port, K2] contract
        ensures
            self.wf(),
            // [port, K3] contract: a peer emitted is one the iterator was built with
            self.members() == old(self).members(),
            (r is Finished) == self.spec_finished(),
            old(self).spec_finished() ==> r is Finished, // [port, K3] a finished iterator stays finished
            r matches PeersIterState::Waiting(Some(c)) ==> (c matches std::borrow::Cow::Owned(p) && self.members().contains(p)),
            // [port, K3-5] an emitted peer is a new one; otherwise the emitted peers stay
            r matches PeersIterState::Waiting(Some(c)) ==> (c matches std::borrow::Cow::Owned(p)
                && !old(self).emitted().contains(p) && self.emitted() == old(self).emitted().insert(p)),
            !(r matches PeersIterState::Waiting(Some(_))) ==> self.emitted() == old(self).emitted(),
    {
        let ghost before = self.peers@; // [port, K2]
        match &mut self.state {
            State::Finished => PeersIterState::Finished,
            State::Waiting { num_waiting } => {
                if *num_waiting >= self.parallelism.get() {
                    return PeersIterState::WaitingAtCapacity;
                }
                #[verifier::loop_isolation(false)]
                loop
                    invariant // [port, K2]
                        *num_waiting < self.parallelism.get(),
                        *num_waiting == waiting_set(before).len(),
                        self.peers@ == before,
                        // [port, K3]
                        self.gmembers == old(self).gmembers,
                        forall|p: PeerId| #[trigger] self.peers@.contains_key(p) ==> self.gmembers@.contains(p),
                        forall|i: int| 0 <= i < self.iter.remaining().len() ==> self.gmembers@.contains(#[trigger] self.iter.remaining()[i]),
                {
                    let ghost rem = self.iter.remaining(); // [port, K3]
                    match self.iter.next() {
                        // [port, K2, T3] the exit arm's body moves below the loop, reached by `break`
                        // (same path; the loop no longer assigns `self.state`, which it borrows)
                        None => break,
                        Some(p) => match self.peers.entry(p) {
                            Entry::Occupied(_) => {} // skip duplicates
                            Entry::Vacant(e) => {
                                proof { lemma_emitted(before, p); } // [port, K2]
                                *num_waiting += 1;
                                e.insert(PeerState::Waiting);
                                proof { assert(self.peers@ == before.insert(p, PeerState::Waiting)); } // [port, K2]
                                return PeersIterState::Waiting(Some(Cow::Owned(p)));
                            }
                        },
                    }
                }
                if *num_waiting == 0 {
                    self.state = State::Finished;
                    return PeersIterState::Finished;
                } else {
                    proof { assert(self.peers@ == before); } // [port, K2]
                    return PeersIterState::Waiting(None);
                }
            }
        }
    }

    #[verifier::external] // [port, K2] returns `impl Iterator`; not called from verified code yet
    pub(crate) fn into_result(self) -> impl Iterator<Item = PeerId> {
        self.peers.into_iter().filter_map(|(p, s)| {
            if let PeerState::Succeeded = s {
                Some(p)
            } else {
                None
            }
        })
    }
}

} // verus! [port, K2]

impl FixedPeersIter { // [port, K2, T13-shell]
    #[allow(clippy::needless_collect)]
    pub(crate) fn new<I>(peers: I, parallelism: NonZeroUsize) -> Self
    where
        I: IntoIterator<Item = PeerId>,
    {
        let peers = peers.into_iter().collect::<Vec<_>>();

        Self::new_collected(peers, parallelism)
    }
}

#[cfg(test)]
mod test {
    use super::*;

    #[test]
    fn decrease_num_waiting_on_failure() {
        let mut iter = FixedPeersIter::new(
            vec![PeerId::random(), PeerId::random()],
            NonZeroUsize::new(1).unwrap(),
        );

        match iter.next() {
            PeersIterState::Waiting(Some(peer)) => {
                let peer = peer.into_owned();
                iter.on_failure(&peer);
            }
            _ => panic!("Expected iterator to yield peer."),
        }

        match iter.next() {
            PeersIterState::Waiting(Some(_)) => {}
            PeersIterState::WaitingAtCapacity => panic!(
                "Expected iterator to return another peer given that the \
                 previous `on_failure` call should have allowed another peer \
                 to be queried.",
            ),
            _ => panic!("Expected iterator to yield peer."),
        }
    }
}

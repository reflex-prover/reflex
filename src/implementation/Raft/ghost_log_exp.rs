//! G2 / level-2 experiment: an impl-shaped Raft node with a ghost log.
//!
//! Level 1 (G2): the `step -> become_follower -> reset` chain -- three
//! layers all mutate protocol state, only the top layer knows where the
//! action boundaries are; one incoming RequestVote closes 0, 1 or 2 atomic
//! actions, matching the four decompositions of the hand-written oracle
//! `lemma_handle_request_vote_refines` (raft_refinement.rs).
//!
//! Level 2 (LNext into the verified region): `next()` is the event-loop
//! entry -- message dispatch, timer-driven Timeout, client requests. The
//! decision "which action fires when" carries `inv()` itself instead of
//! living outside the verification boundary (where tla-rs keeps it today:
//! LNext is in skip_functions for all ten protocols).
//!
//! INSTRUMENTATION PRINCIPLE (non-negotiable): instrumentation only ADDS
//! ghost lines next to the implementation's own statements; it never
//! replaces or restructures them. A state write stays literally
//! `self.field = v;`, followed by the appended ghost push and one lemma
//! call. The ghost-only operations (open_recv / open_tick / send /
//! close_seg) are methods because they displace no implementation code:
//! their pushes are instrumentation's own additions. Wrapping real
//! writes in setters was tried and rejected -- it edits the
//! implementation, which the method promises never to require.
//!
//! Contract-① discipline used here (see ghost_log.rs `wf`):
//! - handlers receive and return a fully closed log; no-op paths roll
//!   their group opener back instead of leaving it dangling;
//! - group openers (Recv/Tick) are pushed only at boundaries;
//! - every Close is bound to its group's trigger (label_compatible), so
//!   action parameters are witnesses, not fabrications.
//!
//! Known experiment simplifications (documented gaps, not silent ones):
//! - the "wire send" is the return value; the ghost `Send` entry carries
//!   the spec-level message (contract ② instrumentation is out of scope).
//!
//! Stage-2 Phase 0 hardening (2026-09-06): the spec-review gaps are closed.
//! The atomic spec (LNextAtomic, 12 branches) now carries the log-up-to-date
//! guard on GrantVote, prev-log/append-position guards on
//! FollowerAppendEntries, and a LRejectAppendEntries action; this file's
//! handlers check log-up-to-date before granting and close the reject
//! action (sending the failure response) instead of silently dropping.
//! `demo_certificate` below is the specimen's certificate issuing point.
//!
//! Stage-2 A0.5 closability hardening (2026-09-07): four more branches
//! (16 total) for behaviours raft-rs exhibits that the spec could not
//! account -- LRejectVote (refusals are sent, not dropped), LStepAside
//! (abdication at the same term on a majority of refusals), and a
//! leader-side relaxation (LHandleAppendReject with a free backtrack target)
//! for raft-rs's hint-directed backtrack. (An optimistic-advance send
//! variant existed until 2026-09-08; next_index is a ghost shadow now, so
//! the plain send covers raft-rs's replicate state too.) This specimen closes the first two
//! (handle_request_vote refusal paths; handle_vote_response's rejection
//! tally -- an UNMARKED field, since the abdication policy is not spec
//! content). Since the 2026-09-08 split the specimen closes the same
//! general actions as the raft-rs port (the strict single-term variants
//! live in raft_composite.rs and are no LNextAtomic branches): its send
//! is an LSendAppendEntries with the leader's own term and commit, its
//! reject backtrack a decrement kept in [1, log.len() + 1], its accept an
//! LFollowerAppendEntries at the end of the log or an LFollowerHeartbeat.

use vstd::prelude::*;
use std::collections::HashMap;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::membership::*;
use crate::protocol::Raft::raft_composite::*;
use crate::protocol::Raft::ghost_log::*;
use crate::implementation::Raft::ghost_log_support::*;

verus! {


broadcast use crate::ports::hash_wf::group_tables_wf; // [trusted, Verus 0.2026.12] see ports/hash_wf.rs
/// Experimental node: the marked fields of the vote + replication +
/// vote-counting paths, plus the ghost log. Still unmarked: timers,
/// match_index / next_index (leader bookkeeping is future work).
pub struct ExpNode {
    pub current_term: u64,
    pub role: ExpRole,
    pub has_voted: bool,
    pub voted_for: u64,
    pub my_id: u64,
    pub raft_log: Vec<ExpLogEntry>,
    pub commit_index: u64,
    pub votes: Vec<u64>,
    /// Vote rejections tallied this campaign (A0.5). UNMARKED: the spec's
    /// LStepAside is guarded only by `role is Candidate` -- when to
    /// abdicate is implementation policy, not safety content -- so the
    /// tally has no abstract counterpart and never enters the coupling.
    pub rejections: Vec<u64>,
    pub quorum: u64,
    pub peers: Vec<u64>,
    pub match_index: HashMap<u64, u64>,
    pub next_index: HashMap<u64, u64>,
    pub c: Ghost<LConstants>,
    pub log: Ghost<Seq<Entry>>,
}

    // -----------------------------------------------------------
// Contract bundles for the operation layer.
// -----------------------------------------------------------

/// The exec fields no bookkept log operation ever touches.
pub open spec fn unchanged_fields(pre: ExpNode, post: ExpNode) -> bool {
    &&& post.c == pre.c
    &&& post.my_id == pre.my_id
    &&& post.quorum == pre.quorum
    &&& post.peers == pre.peers
    &&& post.votes@ == pre.votes@
    &&& post.rejections@ == pre.rejections@
    &&& post.raft_log == pre.raft_log
    &&& post.match_index == pre.match_index
    &&& post.next_index == pre.next_index
}

impl ExpNode {
    /// Coupling: the marked fields of the concrete state agree with the
    /// replayed abstract state -- alpha(self) == replay(log) restricted
    /// to the marked slice.
    pub open spec fn coupled(self) -> bool {
        let r = replay(self.log@);
        &&& r.current_term == self.current_term as int
        &&& r.role == self.role.view()
        &&& r.has_voted == self.has_voted
        &&& r.voted_for == self.voted_for as int
        &&& r.log == log_view(self.raft_log@)
        &&& r.commit_index == self.commit_index as int
        &&& r.votes_granted == votes_view(self.votes@)
        &&& r.match_index == self.match_index@
        &&& r.next_index == self.next_index@
        // [A8] the stage-1 line takes no reads: the read state stays empty
        &&& r.pending_reads == Seq::<LReadReq>::empty()
        &&& r.served_ctxs == Set::<int>::empty()
        // [A9] the configuration is loaded at construction and never changes
        &&& r.config == self.c@.init_config
        &&& r.outgoing == Set::<int>::empty()   // [A9-2] never joint
        &&& r.conf_index == 0
    }

    /// The constants the node was configured with agree with its ghost
    /// constants: id, quorum threshold, and cluster membership. Fixed at
    /// construction; part of inv, so contracts never mention it.
    pub open spec fn c_bound(self) -> bool {
        &&& self.c@.my_id == self.my_id as int
        // [A9] a static cluster: the initial configuration is the whole server
        // set, and the quorum threshold is its majority
        &&& self.c@.init_config == self.c@.servers
        &&& self.c@.servers.contains(self.c@.my_id)
        &&& majority(self.c@.init_config) == self.quorum as int
        &&& forall|x: u64| #![auto] self.peers@.contains(x) == self.c@.servers.contains(x as int)
    }

    /// The handler-boundary invariant: coupling + refinement of the
    /// closed prefix + fully closed (contract-① exit discipline) +
    /// well-formed + duplicate-free vote tracking (so cardinality
    /// equals count). Deliberately broken mid-action; re-established
    /// at every Close and every handler exit.
    pub open spec fn inv(self) -> bool {
        &&& self.c_bound()
        &&& self.coupled()
        &&& log_inv(self.log@, self.c@)
        &&& fully_closed(self.log@)
        &&& wf(self.log@)
        &&& self.votes@.no_duplicates()
        // [A9] the tally counts peers only (so it lies inside the configuration)
        &&& forall|x: u64| self.votes@.contains(x) ==> self.peers@.contains(x)
    }

    /// The verified base case of the induction: a fresh node, bound at
    /// construction to constants that agree with its configuration,
    /// satisfies inv.
    pub fn new(my_id: u64, quorum: u64, peers: Vec<u64>, Ghost(c): Ghost<LConstants>) -> (node: Self)
        requires
            c.my_id == my_id as int,
            c.init_config == c.servers,
            c.servers.contains(c.my_id),
            majority(c.init_config) == quorum as int,
            forall|x: u64| #![auto] peers@.contains(x) == c.servers.contains(x as int),
        ensures
            node.inv(),
            node.c@ == c,
            node.my_id == my_id,
            node.quorum == quorum,
            node.peers == peers,
    {
        let mut node = ExpNode {
            current_term: 0,
            role: ExpRole::Follower,
            has_voted: false,
            voted_for: 0,
            my_id,
            raft_log: Vec::new(),
            commit_index: 0,
            votes: Vec::new(),
            rejections: Vec::new(),
            quorum,
            peers,
            match_index: HashMap::new(),
            next_index: HashMap::new(),
            c: Ghost(c),
            log: Ghost(Seq::<Entry>::empty()),
        };
        proof {
            assert(replay(node.log@) == init_state());
            assert(node.raft_log@ =~= Seq::<ExpLogEntry>::empty());
            assert(log_view(node.raft_log@) =~= Seq::<LLogEntry>::empty());
            assert(node.votes@ =~= Seq::<u64>::empty());
            assert(votes_view(node.votes@) =~= Set::<int>::empty());
            lemma_empty_log_refines(c);
        }
        // [A9] LLoadConfig at construction: the applied configuration becomes
        // the initial configuration (one spontaneous, closed segment).
        let ghost l0 = node.log@;
        node.log = Ghost(node.log@.push(Entry::Tick));
        proof { lemma_seg_open(l0, Entry::Tick, c); }
        let ghost l1 = node.log@;
        node.log = Ghost(node.log@.push(Entry::Set(LogField::Config, LogValue::VIntSet(c.init_config))));
        proof {
            lemma_seg_set(l1, LogField::Config, LogValue::VIntSet(c.init_config), c);
            assert(seg_state(node.log@) == init_state());
            assert(replay(node.log@) == LState { config: c.init_config, ..init_state() });
            assert(seg_sends(node.log@) == Seq::<LRaftMessage>::empty());
            assert(LLoadConfig(init_state(), replay(node.log@), c, seg_sends(node.log@)));
        }
        let ghost l2 = node.log@;
        node.log = Ghost(node.log@.push(Entry::Close(ActionLabel::LoadConfig)));
        proof {
            lemma_seg_close(l2, ActionLabel::LoadConfig, c);
            assert(node.coupled());
        }
        node
    }

    // -----------------------------------------------------------
    // Ghost-only operations: group opening, ghost sends, closing.
    // These are methods because they displace no implementation
    // statement -- each is purely an instrumentation addition.
    // State writes deliberately have NO wrapper methods (see the
    // instrumentation principle in the module header): the write
    // stays the implementation's own line, with ghost lines added
    // after it.
    // -----------------------------------------------------------

    fn open_recv(&mut self, Ghost(m): Ghost<LRaftMessage>)
        requires
            old(self).inv(),
        ensures
            self.log@ == old(self).log@.push(Entry::Recv(0int, m)),
            log_inv(self.log@, self.c@),
            wf(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_state(self.log@) == replay(old(self).log@),
            seg_sends(self.log@) == Seq::<LRaftMessage>::empty(),
            seg_trigger(self.log@) == Option::Some(Entry::Recv(0int, m)),
            self.coupled(),
            unchanged_fields(*old(self), *self),
    {
        let ghost l = self.log@;
        self.log = Ghost(self.log@.push(Entry::Recv(0int, m)));
        proof { lemma_seg_open(l, Entry::Recv(0int, m), self.c@); }
    }

    fn open_tick(&mut self)
        requires
            old(self).inv(),
        ensures
            self.log@ == old(self).log@.push(Entry::Tick),
            log_inv(self.log@, self.c@),
            wf(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_state(self.log@) == replay(old(self).log@),
            seg_sends(self.log@) == Seq::<LRaftMessage>::empty(),
            seg_trigger(self.log@) == Option::Some(Entry::Tick),
            self.coupled(),
            unchanged_fields(*old(self), *self),
    {
        let ghost l = self.log@;
        self.log = Ghost(self.log@.push(Entry::Tick));
        proof { lemma_seg_open(l, Entry::Tick, self.c@); }
    }

    fn send(&mut self, Ghost(m): Ghost<LRaftMessage>)
        requires
            old(self).coupled(),
            log_inv(old(self).log@, old(self).c@),
            wf(old(self).log@),
        ensures
            self.log@ == old(self).log@.push(Entry::Send(0int, m)),
            log_inv(self.log@, self.c@),
            wf(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_state(self.log@) == seg_state(old(self).log@),
            seg_sends(self.log@) == seg_sends(old(self).log@).push(m),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            self.coupled(),
            unchanged_fields(*old(self), *self),
    {
        let ghost l = self.log@;
        self.log = Ghost(self.log@.push(Entry::Send(0int, m)));
        proof { lemma_seg_send(l, 0int, m, self.c@); }
    }

    fn close_seg(&mut self, Ghost(label): Ghost<ActionLabel>)
        requires
            old(self).coupled(),
            log_inv(old(self).log@, old(self).c@),
            wf(old(self).log@),
            action_holds(label, seg_state(old(self).log@), replay(old(self).log@),
                         old(self).c@, seg_sends(old(self).log@)),
            label_compatible(label, seg_trigger(old(self).log@)),
        ensures
            log_inv(self.log@, self.c@),
            wf(self.log@),
            fully_closed(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            self.coupled(),
            unchanged_fields(*old(self), *self),
    {
        let ghost l = self.log@;
        proof { lemma_seg_close(l, label, self.c@); }
        self.log = Ghost(self.log@.push(Entry::Close(label)));
    }

    fn role_is_leader(&self) -> (b: bool)
        ensures
            b == (self.role is Leader),
    {
        match &self.role {
            ExpRole::Leader => true,
            _ => false,
        }
    }

    fn role_is_candidate(&self) -> (b: bool)
        ensures
            b == (self.role is Candidate),
    {
        match &self.role {
            ExpRole::Candidate => true,
            _ => false,
        }
    }

    // -----------------------------------------------------------
    // Level 0 (innermost): clears vote state. Mutates state and
    // appends Set entries; knows nothing about action boundaries.
    // -----------------------------------------------------------

    fn reset(&mut self, term: u64)
        requires
            old(self).coupled(),
            log_inv(old(self).log@, old(self).c@),
            wf(old(self).log@),
        ensures
            self.coupled(),
            log_inv(self.log@, self.c@),
            wf(self.log@),
            seg_state(self.log@) == seg_state(old(self).log@),
            seg_sends(self.log@) == seg_sends(old(self).log@),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            self.current_term == term,
            self.has_voted == false,
            self.voted_for == 0u64,
            self.role == old(self).role,
            self.my_id == old(self).my_id,
            self.raft_log == old(self).raft_log,
            self.commit_index == old(self).commit_index,
            self.votes@ == Seq::<u64>::empty(),
            self.rejections@ == Seq::<u64>::empty(),
            self.quorum == old(self).quorum,
            self.peers == old(self).peers,
            self.match_index == old(self).match_index,
            self.next_index == old(self).next_index,
            self.c == old(self).c,
            replay(self.log@) == (LState {
                current_term: term as int,
                has_voted: false,
                voted_for: 0int,
                votes_granted: Set::<int>::empty(),
                ..replay(old(self).log@)
            }),
    {
        let ghost l0 = self.log@;
        self.current_term = term;
        self.log = Ghost(self.log@.push(Entry::Set(LogField::CurrentTerm, LogValue::VInt(term as int))));
        proof { lemma_seg_set(l0, LogField::CurrentTerm, LogValue::VInt(term as int), self.c@); }

        let ghost l1 = self.log@;
        self.has_voted = false;
        self.log = Ghost(self.log@.push(Entry::Set(LogField::HasVoted, LogValue::VBool(false))));
        proof { lemma_seg_set(l1, LogField::HasVoted, LogValue::VBool(false), self.c@); }

        let ghost l2 = self.log@;
        self.voted_for = 0;
        self.log = Ghost(self.log@.push(Entry::Set(LogField::VotedFor, LogValue::VInt(0int))));
        proof { lemma_seg_set(l2, LogField::VotedFor, LogValue::VInt(0int), self.c@); }

        let ghost l3 = self.log@;
        self.votes = Vec::new();
        self.log = Ghost(self.log@.push(Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()))));
        proof { lemma_seg_set(l3, LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()), self.c@); }

        // Unmarked write: no log entry, no lemma -- the tally is invisible
        // to the spec.
        self.rejections = Vec::new();
    }

    // -----------------------------------------------------------
    // Level 1 (middle): steps down. Also mutates state; also does
    // not close anything.
    // -----------------------------------------------------------

    fn become_follower(&mut self, term: u64)
        requires
            old(self).coupled(),
            log_inv(old(self).log@, old(self).c@),
            wf(old(self).log@),
        ensures
            self.coupled(),
            log_inv(self.log@, self.c@),
            wf(self.log@),
            seg_state(self.log@) == seg_state(old(self).log@),
            seg_sends(self.log@) == seg_sends(old(self).log@),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            self.current_term == term,
            self.role == ExpRole::Follower,
            self.has_voted == false,
            self.voted_for == 0u64,
            self.my_id == old(self).my_id,
            self.raft_log == old(self).raft_log,
            self.commit_index == old(self).commit_index,
            self.votes@ == Seq::<u64>::empty(),
            self.rejections@ == Seq::<u64>::empty(),
            self.quorum == old(self).quorum,
            self.peers == old(self).peers,
            self.match_index == old(self).match_index,
            self.next_index == old(self).next_index,
            self.c == old(self).c,
            replay(self.log@) == (LState {
                current_term: term as int,
                role: LServerRole::Follower,
                has_voted: false,
                voted_for: 0int,
                votes_granted: Set::<int>::empty(),
                ..replay(old(self).log@)
            }),
    {
        self.reset(term);
        let ghost l4 = self.log@;
        self.role = ExpRole::Follower;
        self.log = Ghost(self.log@.push(Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower))));
        proof { lemma_seg_set(l4, LogField::Role, LogValue::VRole(LServerRole::Follower), self.c@); }
    }

    // -----------------------------------------------------------
    // Level 2 (top): the handlers. Each receives a fully closed
    // log, closes 0..2 actions, and returns a fully closed log.
    // -----------------------------------------------------------

    pub fn handle_request_vote(
        &mut self,
        term: u64,
        candidate_id: u64,
        last_log_index: u64,
        last_log_term: u64,
    ) -> (granted: bool)
        requires
            old(self).inv(),
        ensures
            self.inv(),
    {
        let ghost c = self.c@;
        let ghost l_entry = self.log@;
        let ghost s_entry = replay(l_entry);

        // -- open the message group --
        let ghost m = rv_msg(term, candidate_id, last_log_index, last_log_term);
        self.open_recv(Ghost(m));

        // -- step down if the candidate's term is newer: closes action #1 --
        if term > self.current_term {
            self.become_follower(term);
            let ghost sd = ActionLabel::StepDown { new_term: term as int };
            proof {
                // Guard from the path condition through the coupling at entry.
                assert(term as int > s_entry.current_term);
                assert(LStepDown(s_entry, replay(self.log@), c, term as int,
                                 seg_sends(self.log@)));
            }
            self.close_seg(Ghost(sd));
            proof { lemma_fully_closed_props(self.log@); }
        }

        let ghost l_mid = self.log@;
        let ghost s_mid = replay(l_mid);
        proof {
            assert(seg_state(l_mid) == s_mid);
            assert(seg_sends(l_mid) == Seq::<LRaftMessage>::empty());
            assert(seg_trigger(l_mid) == Option::Some(Entry::Recv(0int, m)));
        }

        // Transport the concrete up-to-date comparison into the spec guard
        // (both directions -- the refusal paths need the negation).
        let my_last_term: u64 = if self.raft_log.len() == 0 {
            0
        } else {
            self.raft_log[self.raft_log.len() - 1].term
        };
        let up_to_date: bool = last_log_term > my_last_term
            || (last_log_term == my_last_term
                && last_log_index >= self.raft_log.len() as u64);
        proof {
            assert(s_mid.log == log_view(self.raft_log@));
            assert(s_mid.log.len() == self.raft_log@.len());
            if self.raft_log@.len() > 0 {
                assert(s_mid.log[s_mid.log.len() - 1].term
                    == self.raft_log@[self.raft_log@.len() - 1].term as int);
            }
            assert(up_to_date
                == candidate_log_ok(s_mid, last_log_term as int, last_log_index as int));
        }

        // -- refusal paths (A0.5): each closes one LRejectVote, sending the
        //    refusal the spec demands (raft-rs always responds; previously
        //    these paths rolled the opener back and stayed silent). The
        //    up-to-date refusal can follow a CLOSED StepDown -- the RejectVote
        //    then binds to the same Recv trigger as a second action. --
        if (term < self.current_term)
            || (self.has_voted && self.voted_for != candidate_id)
            || !up_to_date
        {
            let ghost resp = vote_reject_resp(s_mid, c);
            self.send(Ghost(resp));
            let ghost rvj = rvj_label(term, last_log_term, last_log_index, candidate_id);
            proof {
                assert(seg_sends(self.log@) =~= seq![resp]);
                assert(LRejectVote(s_mid, replay(self.log@), c, term as int,
                                   last_log_term as int, last_log_index as int,
                                   candidate_id as int, seg_sends(self.log@)));
            }
            self.close_seg(Ghost(rvj));
            return false;
        }

        // -- grant the vote: closes action #2 (or #1 if no step-down) --
        let ghost l = self.log@;
        self.has_voted = true;
        self.log = Ghost(self.log@.push(Entry::Set(LogField::HasVoted, LogValue::VBool(true))));
        proof { lemma_seg_set(l, LogField::HasVoted, LogValue::VBool(true), self.c@); }

        let ghost l5 = self.log@;
        self.voted_for = candidate_id;
        self.log = Ghost(self.log@.push(Entry::Set(LogField::VotedFor, LogValue::VInt(candidate_id as int))));
        proof { lemma_seg_set(l5, LogField::VotedFor, LogValue::VInt(candidate_id as int), self.c@); }

        // LGrantVote pins the post-state role to Follower; writing it here
        // is idempotent on the paths that can actually reach a grant.
        let ghost l6 = self.log@;
        self.role = ExpRole::Follower;
        self.log = Ghost(self.log@.push(Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower))));
        proof { lemma_seg_set(l6, LogField::Role, LogValue::VRole(LServerRole::Follower), self.c@); }
        // The response the spec demands: its last-log summary comes from
        // the replayed segment-start state.
        let ghost resp = grant_resp(s_mid, c, term);
        self.send(Ghost(resp));

        let ghost gv = gv_label(term, last_log_term, last_log_index, candidate_id);
        proof {
            assert(seg_sends(self.log@) =~= seq![resp]);
            // Guard: term >= s_mid.current_term from the path condition
            // (either the step-down just set them equal, or the stale-term
            // exit ruled out term < current_term); vote freedom from the
            // has_voted check -- both transported through the coupling.
            assert(term as int >= s_mid.current_term);
            assert(!s_mid.has_voted || s_mid.voted_for == candidate_id as int);
            assert(LGrantVote(s_mid, replay(self.log@), c, term as int,
                              last_log_term as int, last_log_index as int,
                              candidate_id as int, seg_sends(self.log@)));
        }
        self.close_seg(Ghost(gv));

        true
    }

    /// Candidate counts a vote; on quorum, becomes leader. The second
    /// dual-action composition: one incoming VoteResponse closes 0, 1
    /// (StepDown alone, ReceiveVoteGranted alone, or -- A0.5 -- LoseElection
    /// alone on a majority of refusals) or 2 (ReceiveVoteGranted ;
    /// BecomeLeader) atomic actions, mirroring the oracle's
    /// lemma_handle_vote_response_refines plus the abdication branch. The quorum guard is
    /// the first cardinality discharge: a concrete duplicate-free vote
    /// vector's length, transported through votes_view to the spec set's
    /// cardinality.
    #[verifier::rlimit(300)]
    pub fn handle_vote_response(
        &mut self,
        term: u64,
        granted: bool,
        voter: u64,
    )
        requires
            old(self).inv(),
        ensures
            self.inv(),
    {
        let ghost c = self.c@;
        let ghost l_entry = self.log@;
        let ghost s_entry = replay(l_entry);

        // -- open the message group --
        let ghost m = vr_msg(term, granted, voter);
        self.open_recv(Ghost(m));

        // -- higher term: step down; a follower counts no votes, so this
        //    is the only action this call closes --
        if term > self.current_term {
            self.become_follower(term);
            let ghost sd = ActionLabel::StepDown { new_term: term as int };
            proof {
                assert(term as int > s_entry.current_term);
                assert(LStepDown(s_entry, replay(self.log@), c, term as int,
                                 seg_sends(self.log@)));
            }
            self.close_seg(Ghost(sd));
            return;
        }

        // -- no-op exits: nothing closed; roll the group opener back --
        if !self.role_is_candidate() {
            self.log = Ghost(l_entry);
            return;
        }
        if term < self.current_term {
            self.log = Ghost(l_entry);
            return;
        }
        if !granted {
            // -- A0.5: tally the rejection (unmarked write); a majority of
            //    refusals abdicates at the SAME term, closing LStepAside.
            //    Below the threshold nothing closes: roll the opener back. --
            if vec_contains(&self.peers, voter) && !vec_contains(&self.rejections, voter) {
                self.rejections.push(voter);
            }
            if self.rejections.len() as u64 >= self.quorum {
                let ghost le0 = self.log@;
                self.role = ExpRole::Follower;
                self.log = Ghost(self.log@.push(Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower))));
                proof { lemma_seg_set(le0, LogField::Role, LogValue::VRole(LServerRole::Follower), self.c@); }

                let ghost le1 = self.log@;
                self.votes = Vec::new();
                self.log = Ghost(self.log@.push(Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()))));
                proof { lemma_seg_set(le1, LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()), self.c@); }

                let ghost le = ActionLabel::StepAside;
                proof {
                    // Guard: Candidate from the role check, through the coupling.
                    // has_voted / voted_for are untouched -- retained on purpose
                    // (abdicating at an unchanged term must not re-enable voting).
                    assert(s_entry.role is Candidate);
                    assert(LStepAside(s_entry, replay(self.log@), c, seg_sends(self.log@)));
                }
                self.close_seg(Ghost(le));
                return;
            }
            self.log = Ghost(l_entry);
            return;
        }
        if !vec_contains(&self.peers, voter) {
            self.log = Ghost(l_entry);
            return;
        }

        // -- count the vote: closes ReceiveVoteGranted --
        let ghost prev_votes = self.votes@;
        let already = vec_contains(&self.votes, voter);
        if !already {
            self.votes.push(voter);
            proof { lemma_no_dup_push(prev_votes, voter); }
        }
        let ghost new_votes = votes_view(self.votes@);
        proof {
            // In both cases the new abstract set is exactly insert(voter).
            if already {
                lemma_votes_view_insert_existing(prev_votes, voter);
            } else {
                lemma_votes_view_push(prev_votes, voter);
            }
            assert(new_votes == s_entry.votes_granted.insert(voter as int));
        }
        let ghost l_rv0 = self.log@;
        self.log = Ghost(self.log@.push(Entry::Set(LogField::VotesGranted, LogValue::VIntSet(new_votes))));
        proof { lemma_seg_set(l_rv0, LogField::VotesGranted, LogValue::VIntSet(new_votes), self.c@); }

        let ghost rvg = ActionLabel::ReceiveVoteGranted {
            vote_term: term as int,
            vote_granted: granted,
            voter: voter as int,
        };
        proof {
            // Guards: Candidate from the role check, granted from the path,
            // membership from the peers binding -- through the coupling.
            assert(c.servers.contains(voter as int));
            // Vote-term guard: the two term exits above leave term == current.
            assert(term as int == s_entry.current_term);
            assert(LReceiveVoteGranted(s_entry, replay(self.log@), c, term as int, granted,
                                       voter as int, seg_sends(self.log@)));
        }
        self.close_seg(Ghost(rvg));
        proof { lemma_fully_closed_props(self.log@); }
        let ghost l_v = self.log@;
        let ghost s_v = replay(l_v);

        // -- quorum reached: closes BecomeLeader --
        if self.votes.len() as u64 >= self.quorum {
            let ghost l = self.log@;
            self.role = ExpRole::Leader;
            self.log = Ghost(self.log@.push(Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Leader))));
            proof { lemma_seg_set(l, LogField::Role, LogValue::VRole(LServerRole::Leader), self.c@); }

            let ghost q1 = self.log@;
            self.match_index = HashMap::new();
            self.log = Ghost(self.log@.push(Entry::Set(LogField::MatchIndex, LogValue::VU64Map(Map::<u64, u64>::empty()))));
            proof { lemma_seg_set(q1, LogField::MatchIndex, LogValue::VU64Map(Map::<u64, u64>::empty()), self.c@); }

            let ghost q2 = self.log@;
            self.next_index = HashMap::new();
            self.log = Ghost(self.log@.push(Entry::Set(LogField::NextIndex, LogValue::VU64Map(Map::<u64, u64>::empty()))));
            proof { lemma_seg_set(q2, LogField::NextIndex, LogValue::VU64Map(Map::<u64, u64>::empty()), self.c@); }

            let ghost bl = ActionLabel::BecomeLeader;
            proof {
                // The cardinality discharge: concrete count -> abstract set size.
                lemma_votes_view_len(self.votes@);
                assert(s_v.votes_granted == votes_view(self.votes@));
                assert(s_v.votes_granted.len() >= majority(c.init_config));
                // [A9] the tally is inside the configuration (the whole server set)
                lemma_votes_view_subset(self.votes@, self.peers@, c.servers);
                assert(s_v.config == c.init_config);
                assert(s_v.votes_granted.intersect(s_v.config) =~= s_v.votes_granted);
                assert(majority_of(s_v.votes_granted, s_v.config));
                assert(stable(s_v.outgoing));   // [A9-2]
                assert(election_quorum_ok(s_v));
                assert(s_v.role is Candidate);
                assert(LBecomeLeader(s_v, replay(self.log@), c, seg_sends(self.log@)));
            }
            self.close_seg(Ghost(bl));
        }
    }

    /// Leader processes an AppendEntries response: success updates the
    /// follower's progress (match/next index -- the Map coupling), reject
    /// backtracks next_index. Higher term steps down instead.
    #[verifier::rlimit(300)]
    pub fn handle_append_response(
        &mut self,
        term: u64,
        success: bool,
        match_index_arg: u64,
        follower: u64,
    )
        requires
            old(self).inv(),
        ensures
            self.inv(),
    {
        let ghost c = self.c@;
        let ghost l_entry = self.log@;
        let ghost s_entry = replay(l_entry);

        let ghost m = ar_msg(term, success, match_index_arg, follower);
        self.open_recv(Ghost(m));

        // -- higher term: step down; the only action of this call --
        if term > self.current_term {
            self.become_follower(term);
            let ghost sd = ActionLabel::StepDown { new_term: term as int };
            proof {
                assert(term as int > s_entry.current_term);
                assert(LStepDown(s_entry, replay(self.log@), c, term as int,
                                 seg_sends(self.log@)));
            }
            self.close_seg(Ghost(sd));
            return;
        }

        // -- no-op exits --
        if !self.role_is_leader() {
            self.log = Ghost(l_entry);
            return;
        }
        if !vec_contains(&self.peers, follower) {
            self.log = Ghost(l_entry);
            return;
        }
        // -- round 3 (H8): a response from an earlier term is stale -- with
        //    truncation the follower may no longer hold what it claimed --
        //    and is dropped (raft-rs ignores lower-term messages). --
        if term < self.current_term {
            self.log = Ghost(l_entry);
            return;
        }

        if success {
            // Bounds guards demanded by the spec (and by u64_inc).
            if match_index_arg > self.raft_log.len() as u64 {
                self.log = Ghost(l_entry);
                return;
            }
            if match_index_arg == u64::MAX {
                self.log = Ghost(l_entry);
                return;
            }

            let ghost g1 = self.log@;
            self.match_index.insert(follower, match_index_arg);
            self.log = Ghost(self.log@.push(Entry::Set(LogField::MatchIndex, LogValue::VU64Map(self.match_index@))));
            proof { lemma_seg_set(g1, LogField::MatchIndex, LogValue::VU64Map(self.match_index@), self.c@); }

            let ghost g2 = self.log@;
            self.next_index.insert(follower, match_index_arg + 1);
            self.log = Ghost(self.log@.push(Entry::Set(LogField::NextIndex, LogValue::VU64Map(self.next_index@))));
            proof { lemma_seg_set(g2, LogField::NextIndex, LogValue::VU64Map(self.next_index@), self.c@); }

            let ghost lab = har_label(term, success, match_index_arg, follower);
            proof {
                assert(c.servers.contains(follower as int));
                assert(s_entry.log.len() == self.raft_log@.len());
                assert(u64_inc(match_index_arg) == match_index_arg + 1);
                assert(LHandleAppendResponse(
                    s_entry, replay(self.log@), c,
                    term as int, success, match_index_arg as int, follower as int,
                    follower, match_index_arg, seg_sends(self.log@)));
            }
            self.close_seg(Ghost(lab));
        } else {
            // -- reject: backtrack next_index by one, kept inside the atomic
            //    action's range [1, log.len() + 1] (raft-rs jumps by the
            //    reject hint instead; the same action covers both) --
            if self.raft_log.len() == usize::MAX {
                self.log = Ghost(l_entry);
                return;
            }
            let ni: u64 = if self.next_index.contains_key(&follower) {
                *self.next_index.get(&follower).unwrap()
            } else {
                1
            };
            let mut nn: u64 = if ni > 1 { ni - 1 } else { 1 };
            let len1: u64 = self.raft_log.len() as u64 + 1;
            if nn > len1 {
                nn = len1;
            }
            let ghost g1 = self.log@;
            self.next_index.insert(follower, nn);
            self.log = Ghost(self.log@.push(Entry::Set(LogField::NextIndex, LogValue::VU64Map(self.next_index@))));
            proof {
                lemma_seg_set(g1, LogField::NextIndex, LogValue::VU64Map(self.next_index@), self.c@);
            }

            let ghost lab = haj_label(term, success, match_index_arg, follower, nn);
            proof {
                assert(c.servers.contains(follower as int));
                assert(s_entry.log.len() == self.raft_log@.len());
                assert(replay(self.log@).next_index == s_entry.next_index.insert(follower, nn));
                assert(LHandleAppendReject(
                    s_entry, replay(self.log@), c,
                    term as int, success, match_index_arg as int, follower as int,
                    follower, nn, seg_sends(self.log@)));
            }
            self.close_seg(Ghost(lab));
        }
    }

    /// Leader pushes the next entry (or a heartbeat) to a follower: a
    /// spontaneous action whose guards are all data-dependent -- computed
    /// from the concrete log and discharged through log_view indexing.
    /// Pure output: the segment writes nothing.
    pub fn on_send_append_entries(&mut self, follower: u64)
        requires
            old(self).inv(),
        ensures
            self.inv(),
    {
        let ghost c = self.c@;
        if !self.role_is_leader() {
            return;
        }
        if !vec_contains(&self.peers, follower) {
            return;
        }

        let ni: u64 = if self.next_index.contains_key(&follower) {
            *self.next_index.get(&follower).unwrap()
        } else {
            1
        };
        if ni == 0 {
            return;
        }
        let prev: u64 = ni - 1;
        let len_u: u64 = self.raft_log.len() as u64;
        if prev > len_u {
            return;
        }

        // Send the entry at `prev` if there is one of our own term,
        // otherwise a heartbeat (the spec only models replicating
        // current-term entries).
        let mut has_entry: bool = false;
        let mut entry_value: u64 = 0;
        if prev < len_u {
            let e_term = self.raft_log[prev as usize].term;
            if e_term == self.current_term {
                has_entry = true;
                entry_value = self.raft_log[prev as usize].value;
            } else {
                return;
            }
        }
        let prev_term: u64 = if prev > 0 {
            self.raft_log[(prev - 1) as usize].term
        } else {
            0
        };
        // Round 3: an entry-less send at prev 0 is a heartbeat and may only
        // carry a commit the follower has acknowledged (heartbeat_commit_ok);
        // the strict send pins commit to our commit_index, so skip otherwise.
        if !has_entry && prev == 0 && self.commit_index != 0 {
            let acked: bool = match self.match_index.get(&follower) {
                Some(m) => self.commit_index <= *m,
                None => false,
            };
            if !acked {
                return;
            }
        }

        let ghost l_entry = self.log@;
        let ghost s0 = replay(l_entry);
        proof {
            assert(s0.log.len() == self.raft_log@.len());
        }

        self.open_tick();

        let ghost msg = LRaftMessage::AppendEntries {
            term: s0.current_term,
            leader: c.my_id,
            prev_index: prev as int,
            prev_term: prev_term as int,
            entry_term: s0.current_term,
            value: entry_value as int,
            entry_change: LConfChange::NoChange /* [A9 TODO] */,
            has_entry: has_entry,
            leader_commit: s0.commit_index,
            read_ctx: 0int,
        };
        self.send(Ghost(msg));

        let ghost lab = ActionLabel::SendAppendEntries {
            follower: follower as int,
            entry_term: s0.current_term,
            entry_value: entry_value as int,
            entry_change: LConfChange::NoChange /* [A9 TODO] */,
            prev_log_index: prev as int,
            prev_log_term: prev_term as int,
            has_entry: has_entry,
            leader_commit: s0.commit_index,
            read_ctx: 0int,
        };
        proof {
            assert(seg_sends(self.log@) =~= seq![msg]);
            assert(c.servers.contains(follower as int));
            // Data-dependent guards, through log_view indexing.
            if prev > 0 {
                assert(s0.log[prev as int - 1].term == prev_term as int);
            }
            if has_entry {
                assert(s0.log[prev as int].value == entry_value as int);
                assert(s0.log[prev as int].term == s0.current_term);
            }
            assert(ae_payload_ok(s0, s0.current_term, entry_value as int, LConfChange::NoChange /* [A9 TODO] */, prev as int, prev_term as int, has_entry));
            // Round 3: the heartbeat commit bound (the pre-mutation check above).
            if !has_entry && prev == 0 && self.commit_index != 0 {
                assert(s0.match_index == self.match_index@);
                assert(s0.match_index.contains_key(follower));
                assert(s0.commit_index <= s0.match_index[follower] as int);
                assert((follower as int) as u64 == follower);
                assert(heartbeat_commit_ok(s0, follower as int, s0.commit_index));
            }
            assert(!has_entry && prev as int == 0 ==> heartbeat_commit_ok(s0, follower as int, s0.commit_index));
            assert(replay(self.log@) == s0);
            assert(LSendAppendEntries(s0, replay(self.log@), c, follower as int, s0.current_term, entry_value as int, LConfChange::NoChange /* [A9 TODO] */, prev as int, prev_term as int, has_entry, s0.commit_index, 0int, seg_sends(self.log@)));
        }
        self.close_seg(Ghost(lab));
    }

    /// Leader advances the commit index: a spontaneous action whose guard
    /// is the quorum-replication count -- the hardest guard in the
    /// protocol, and one that today's tla-rs never discharges (the
    /// generated CAdvanceCommitIndex takes it as a requires pushed to the
    /// unverified host). Here the concrete counting loop is proved against
    /// the spec's set-cardinality filter.
    pub fn on_advance_commit(&mut self, nci: u64)
        requires
            old(self).inv(),
            // The quorum-cardinality argument additionally needs the exact
            // membership set and duplicate-free peer bookkeeping.
            old(self).c@.servers == votes_view(old(self).peers@),
            old(self).peers@.no_duplicates(),
        ensures
            self.inv(),
            self.c@.servers == votes_view(self.peers@),
            self.peers@.no_duplicates(),
    {
        let ghost c = self.c@;
        if !self.role_is_leader() {
            return;
        }
        if nci <= self.commit_index {
            return;
        }
        if nci > self.raft_log.len() as u64 {
            return;
        }
        if self.raft_log[(nci - 1) as usize].term != self.current_term {
            return;
        }

        // -- count replicated peers (self counts; followers via match_index) --
        let mut count: u64 = 0;
        let mut i: usize = 0;
        while i < self.peers.len()
            invariant
                i <= self.peers@.len(),
                count as int == repl_seq_count(
                    self.peers@.take(i as int), self.my_id, self.match_index@, nci as int),
                count as int <= i as int,
            decreases self.peers@.len() - i,
        {
            let p = self.peers[i];
            let mut matched = p == self.my_id;
            if !matched {
                if self.match_index.contains_key(&p) {
                    if *self.match_index.get(&p).unwrap() >= nci {
                        matched = true;
                    }
                }
            }
            proof {
                let tk = self.peers@.take(i as int + 1);
                assert(tk.drop_last() =~= self.peers@.take(i as int));
                assert(tk.last() == p);
                assert(matched == repl_match(self.my_id, self.match_index@, nci as int, p));
            }
            if matched {
                count = count + 1;
            }
            i = i + 1;
        }
        proof {
            assert(self.peers@.take(self.peers@.len() as int) =~= self.peers@);
        }
        if count < self.quorum {
            return;
        }

        // -- guards all hold: fire the action --
        let ghost l_entry = self.log@;
        let ghost s0 = replay(l_entry);
        proof {
            assert(s0.log.len() == self.raft_log@.len());
        }

        self.open_tick();

        let ghost l = self.log@;
        self.commit_index = nci;
        self.log = Ghost(self.log@.push(Entry::Set(LogField::CommitIndex, LogValue::VInt(nci as int))));
        proof { lemma_seg_set(l, LogField::CommitIndex, LogValue::VInt(nci as int), self.c@); }

        let ghost lab = ActionLabel::AdvanceCommitIndex { new_commit_index: nci as int };
        proof {
            // The quorum guard: loop count -> closure-free set cardinality
            // -> the spec's filter cardinality.
            lemma_replicator_count_is_set(s0, c, nci as int);
            assert(s0.config == c.init_config);
            assert(s0.config == votes_view(self.peers@));
            lemma_replicator_set_concrete(s0, c, nci as int, self.peers@, self.my_id);
            lemma_repl_set_count(self.peers@, self.my_id, s0.match_index, nci as int);
            assert(replicator_count(s0, c, nci as int) >= majority(s0.config));
            // [A9-2] a stable configuration: the replicators are drawn from it
            assert(stable(s0.outgoing));
            assert(crate::protocol::Raft::raft::replicator_set(s0, c, nci as int).subset_of(s0.config));
            assert(crate::protocol::Raft::raft::replicator_set(s0, c, nci as int).intersect(s0.config) =~= crate::protocol::Raft::raft::replicator_set(s0, c, nci as int));
            assert(majority_of(crate::protocol::Raft::raft::replicator_set(s0, c, nci as int), s0.config));
            assert(commit_quorum_ok(s0, c, nci as int));
            // The remaining guards, from path conditions through coupling.
            assert(s0.log[nci as int - 1].term == s0.current_term);
            assert(LAdvanceCommitIndex(s0, replay(self.log@), c, nci as int,
                                       seg_sends(self.log@)));
        }
        self.close_seg(Ghost(lab));
    }

    /// Timer-driven election: a spontaneous (Tick-triggered) action.
    pub fn on_timeout(&mut self)
        requires
            old(self).inv(),
        ensures
            self.inv(),
    {
        let ghost c = self.c@;
        if self.role_is_leader() {
            return;
        }
        if self.current_term == u64::MAX {
            // Impl-side overflow guard: dropping the timeout is a subset
            // of the spec's behaviors.
            return;
        }

        let ghost l_entry = self.log@;
        let ghost s0 = replay(l_entry);
        proof {
            // Guard fact, captured before any mutation.
            assert(s0.role is Follower || s0.role is Candidate);
        }

        // -- open the spontaneous group --
        self.open_tick();

        let new_term = self.current_term + 1;
        let ghost t0 = self.log@;
        self.current_term = new_term;
        self.log = Ghost(self.log@.push(Entry::Set(LogField::CurrentTerm, LogValue::VInt(new_term as int))));
        proof { lemma_seg_set(t0, LogField::CurrentTerm, LogValue::VInt(new_term as int), self.c@); }

        let ghost t1 = self.log@;
        self.role = ExpRole::Candidate;
        self.log = Ghost(self.log@.push(Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Candidate))));
        proof { lemma_seg_set(t1, LogField::Role, LogValue::VRole(LServerRole::Candidate), self.c@); }

        let ghost t2 = self.log@;
        self.has_voted = true;
        self.log = Ghost(self.log@.push(Entry::Set(LogField::HasVoted, LogValue::VBool(true))));
        proof { lemma_seg_set(t2, LogField::HasVoted, LogValue::VBool(true), self.c@); }

        let ghost t3 = self.log@;
        self.voted_for = self.my_id;
        self.log = Ghost(self.log@.push(Entry::Set(LogField::VotedFor, LogValue::VInt(c.my_id))));
        proof { lemma_seg_set(t3, LogField::VotedFor, LogValue::VInt(c.my_id), self.c@); }

        // Vote for self: the concrete vote set becomes {my_id}. The
        // rejection tally (unmarked) restarts with the campaign.
        self.rejections = Vec::new();
        let ghost t4 = self.log@;
        self.votes = Vec::new();
        self.votes.push(self.my_id);
        self.log = Ghost(self.log@.push(Entry::Set(LogField::VotesGranted,
            LogValue::VIntSet(Set::<int>::empty().insert(c.my_id)))));
        proof {
            lemma_seg_set(t4, LogField::VotesGranted,
                          LogValue::VIntSet(Set::<int>::empty().insert(c.my_id)), self.c@);
            assert(self.votes@ =~= Seq::<u64>::empty().push(self.my_id));
            lemma_votes_view_push(Seq::<u64>::empty(), self.my_id);
            lemma_no_dup_push(Seq::<u64>::empty(), self.my_id);
        }

        // The RequestVote broadcast payload the spec demands.
        let ghost rv = timeout_rv(s0, c);
        self.send(Ghost(rv));

        let ghost lab = ActionLabel::Timeout;
        proof {
            assert(seg_sends(self.log@) =~= seq![rv]);
            assert(LTimeout(s0, replay(self.log@), c, seg_sends(self.log@)));
            // [A9] the election guards: this node is in its configuration, and
            // no configuration entry waits to be applied (there is none)
            assert(s0.config == c.init_config);
            assert(s0.config.contains(c.my_id));
            lemma_log_view_no_conf(s0, self.raft_log@);
            assert(timeout_ok(s0, c));
        }
        self.close_seg(Ghost(lab));
    }

    // -----------------------------------------------------------
    // The event loop: LNext inside the verified region. Which
    // action fires, and when, is decided under inv().
    // -----------------------------------------------------------

    pub fn next(&mut self, packet: Option<ExpMsg>, timeout_fired: bool)
        requires
            old(self).inv(),
        ensures
            self.inv(),
    {
        match packet {
            Option::Some(msg) => {
                match msg {
                    ExpMsg::RequestVote {
                        term, candidate_id, last_log_index, last_log_term,
                    } => {
                        let _ = self.handle_request_vote(
                            term, candidate_id, last_log_index, last_log_term);
                    },
                    ExpMsg::VoteResponse { term, granted, voter } => {
                        self.handle_vote_response(term, granted, voter);
                    },
                    ExpMsg::AppendEntries {
                        term, leader, prev_index, prev_term, entry_term, value, has_entry,
                        leader_commit,
                    } => {
                        let _ = self.handle_append_entries(
                            term, leader, prev_index, prev_term, entry_term, value, has_entry,
                            leader_commit);
                    },
                    ExpMsg::AppendResponse { term, success, match_index, follower } => {
                        self.handle_append_response(term, success, match_index, follower);
                    },
                }
            },
            Option::None => {
                if timeout_fired {
                    self.on_timeout();
                }
            },
        }
    }

    /// Client request: a spontaneous action, leader-only. First use of a
    /// marked non-scalar field (the raft log itself).
    pub fn on_client_request(&mut self, value: u64)
        requires
            old(self).inv(),
        ensures
            self.inv(),
    {
        let ghost c = self.c@;
        if !self.role_is_leader() {
            return;
        }

        let ghost l_entry = self.log@;
        let ghost s0 = replay(l_entry);
        proof {
            assert(s0.role is Leader);
        }

        self.open_tick();

        let ghost t0 = self.log@;
        let new_entry = ExpLogEntry { term: self.current_term, value };
        self.raft_log.push(new_entry);
        let ghost new_log_v = log_view(self.raft_log@);
        self.log = Ghost(self.log@.push(Entry::Set(LogField::RaftLog, LogValue::VLog(new_log_v))));
        proof {
            assert(new_log_v =~= s0.log.push(
                LLogEntry { term: s0.current_term, value: value as int, change: LConfChange::NoChange /* [A9 TODO] */ }));
            lemma_seg_set(t0, LogField::RaftLog, LogValue::VLog(new_log_v), self.c@);
        }

        let ghost lab = ActionLabel::ClientRequest { value: value as int };
        proof {
            assert(LClientRequest(s0, replay(self.log@), c, value as int,
                                  seg_sends(self.log@)));
        }
        self.close_seg(Ghost(lab));
    }

    /// Follower handles AppendEntries. The accept path closes ONE atomic
    /// action even when a step-down happens inside it: the atomic
    /// LFollowerAppendEntries's update formula references
    /// step_down_if_needed(s, ae_term) internally, so the impl's
    /// become_follower call is absorbed into the same segment -- another
    /// shape the log tolerates that direct refinement cannot.
    /// Rejections each close one LRejectAppendEntries action, sending the
    /// failure response the spec demands (stage-2 Phase 0 hardening).
    #[verifier::rlimit(300)]
    pub fn handle_append_entries(
        &mut self,
        ae_term: u64,
        ae_leader: u64,
        ae_prev_index: u64,
        ae_prev_term: u64,
        ae_entry_term: u64,
        ae_value: u64,
        ae_has_entry: bool,
        ae_leader_commit: u64,
    ) -> (accepted: bool)
        requires
            old(self).inv(),
        ensures
            self.inv(),
    {
        let ghost c = self.c@;
        let ghost l_entry = self.log@;
        let ghost s0 = replay(l_entry);

        // -- open the message group --
        let ghost m = ae_msg(ae_term, ae_leader, ae_prev_index, ae_prev_term, ae_entry_term, ae_value, ae_has_entry, ae_leader_commit);
        self.open_recv(Ghost(m));

        let old_len: usize = self.raft_log.len();
        proof {
            assert(s0.log == log_view(self.raft_log@));
            assert(s0.log.len() == old_len as int);
        }

        // Impl-side overflow guard for the commit-index arithmetic below;
        // dropping is a subset of the spec's behaviors.
        if old_len == usize::MAX {
            self.log = Ghost(l_entry);
            return false;
        }

        // -- rejection paths (stage-2 Phase 0 hardening): each closes one
        //    LRejectAppendEntries action, sending the failure response the
        //    spec demands (previously: silent drop, a documented spec gap) --
        if ae_term < self.current_term {
            let ghost resp = reject_resp(s0, c);
            self.send(Ghost(resp));
            let ghost lab = raj_label(ae_term, ae_prev_index, ae_prev_term, ae_has_entry);
            proof {
                assert(seg_sends(self.log@) =~= seq![resp]);
                assert((ae_term as int) < s0.current_term);
                assert(LRejectAppendEntries(s0, replay(self.log@), c,
                    ae_term as int, ae_prev_index as int, ae_prev_term as int,
                    ae_has_entry, seg_sends(self.log@)));
            }
            self.close_seg(Ghost(lab));
            return false;
        }
        if ae_prev_index > 0 {
            if ae_prev_index > old_len as u64 {
                let ghost resp = reject_resp(s0, c);
                self.send(Ghost(resp));
                let ghost lab = raj_label(ae_term, ae_prev_index, ae_prev_term, ae_has_entry);
                proof {
                    assert(seg_sends(self.log@) =~= seq![resp]);
                    assert(!prev_log_ok(s0, ae_prev_index as int, ae_prev_term as int));
                    assert(LRejectAppendEntries(s0, replay(self.log@), c,
                        ae_term as int, ae_prev_index as int, ae_prev_term as int,
                        ae_has_entry, seg_sends(self.log@)));
                }
                self.close_seg(Ghost(lab));
                return false;
            }
            let idx: usize = (ae_prev_index - 1) as usize;
            if self.raft_log[idx].term != ae_prev_term {
                let ghost resp = reject_resp(s0, c);
                self.send(Ghost(resp));
                let ghost lab = raj_label(ae_term, ae_prev_index, ae_prev_term, ae_has_entry);
                proof {
                    assert(seg_sends(self.log@) =~= seq![resp]);
                    assert(s0.log[ae_prev_index as int - 1].term
                        == self.raft_log@[idx as int].term as int);
                    assert(!prev_log_ok(s0, ae_prev_index as int, ae_prev_term as int));
                    assert(LRejectAppendEntries(s0, replay(self.log@), c,
                        ae_term as int, ae_prev_index as int, ae_prev_term as int,
                        ae_has_entry, seg_sends(self.log@)));
                }
                self.close_seg(Ghost(lab));
                return false;
            }
        }
        if ae_has_entry && ae_prev_index != old_len as u64 {
            let ghost resp = reject_resp(s0, c);
            self.send(Ghost(resp));
            let ghost lab = raj_label(ae_term, ae_prev_index, ae_prev_term, ae_has_entry);
            proof {
                assert(seg_sends(self.log@) =~= seq![resp]);
                assert(!append_pos_ok(s0, ae_prev_index as int, ae_has_entry));
                assert(LRejectAppendEntries(s0, replay(self.log@), c,
                    ae_term as int, ae_prev_index as int, ae_prev_term as int,
                    ae_has_entry, seg_sends(self.log@)));
            }
            self.close_seg(Ghost(lab));
            return false;
        }

        // -- an entry-less message at prev > 0 (a probe, not a heartbeat) is
        //    dropped here: a stutter, so the group opener is rolled back. The
        //    accept below closes LFollowerAppendEntries (entry at the end of
        //    the log, recorded with its own term) or LFollowerHeartbeat. --
        if !ae_has_entry && ae_prev_index != 0 {
            self.log = Ghost(l_entry);
            return false;
        }

        // -- hardened guards hold on the accept path; capture them on s0
        //    before any mutation (indices refer to the pre-append log) --
        proof {
            if ae_prev_index > 0 {
                assert(s0.log[ae_prev_index as int - 1].term
                    == self.raft_log@[ae_prev_index as int - 1].term as int);
            }
            assert(prev_log_ok(s0, ae_prev_index as int, ae_prev_term as int));
            assert(append_pos_ok(s0, ae_prev_index as int, ae_has_entry));
        }

        // -- accept path: one segment, one atomic action --
        if ae_term > self.current_term {
            self.become_follower(ae_term);
        } else {
            // Equal term: an AppendEntries at our term means there is a
            // leader; adopt Follower without touching the vote state
            // (the spec's step_down_if_needed leaves it unchanged here).
            let ghost l = self.log@;
            self.role = ExpRole::Follower;
            self.log = Ghost(self.log@.push(Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower))));
            proof { lemma_seg_set(l, LogField::Role, LogValue::VRole(LServerRole::Follower), self.c@); }
        }

        // -- append the entry --
        if ae_has_entry {
            let ghost g1 = self.log@;
            let new_entry = ExpLogEntry { term: ae_entry_term, value: ae_value };
            self.raft_log.push(new_entry);
            let ghost new_log_v = log_view(self.raft_log@);
            self.log = Ghost(self.log@.push(Entry::Set(LogField::RaftLog, LogValue::VLog(new_log_v))));
            proof {
                assert(new_log_v =~= s0.log.push(
                    LLogEntry { term: ae_entry_term as int, value: ae_value as int, change: LConfChange::NoChange /* [A9 TODO] */ }));
                lemma_seg_set(g1, LogField::RaftLog, LogValue::VLog(new_log_v), self.c@);
            }
        }

        // -- advance commit index per the leader's word, capped at the end of
        //    the payload (ae_commit_after / heartbeat_commit_after), never backwards --
        let cap: u64 = if ae_has_entry { old_len as u64 + 1 } else { old_len as u64 };
        let target: u64 = if ae_leader_commit <= cap { ae_leader_commit } else { cap };
        if target > self.commit_index {
            let ghost g2 = self.log@;
            self.commit_index = target;
            self.log = Ghost(self.log@.push(Entry::Set(LogField::CommitIndex, LogValue::VInt(target as int))));
            proof { lemma_seg_set(g2, LogField::CommitIndex, LogValue::VInt(target as int), self.c@); }
        }

        // -- respond --
        let ghost resp = append_resp(s0, c, ae_term, ae_prev_index, ae_has_entry);
        self.send(Ghost(resp));

        if ae_has_entry {
            let ghost lab = fae_label(ae_term, ae_leader, ae_prev_index, ae_prev_term, ae_entry_term, ae_value, ae_has_entry, ae_leader_commit);
            proof {
                assert(seg_sends(self.log@) =~= seq![resp]);
                assert(ae_term as int >= s0.current_term);
                assert(s0.log.len() == old_len as int);
                assert(ae_prev_index as int == s0.log.len());
                assert(truncate_ok(s0, ae_prev_index as int, ae_entry_term as int, ae_has_entry));
                assert(ae_log_after(s0, ae_prev_index as int, ae_entry_term as int, ae_value as int, LConfChange::NoChange /* [A9 TODO] */, ae_has_entry)
                    == s0.log.push(LLogEntry { term: ae_entry_term as int, value: ae_value as int, change: LConfChange::NoChange /* [A9 TODO] */ }));
                assert(replay(self.log@).log == ae_log_after(s0, ae_prev_index as int, ae_entry_term as int, ae_value as int, LConfChange::NoChange /* [A9 TODO] */, ae_has_entry));
                assert(replay(self.log@).commit_index == ae_commit_after(s0, ae_leader_commit as int, ae_prev_index as int + 1));
                assert(replay(self.log@).current_term == ae_term as int);
                assert(replay(self.log@).role is Follower);
                assert(replay(self.log@).has_voted == step_down_if_needed(s0, ae_term as int).has_voted);
                assert(replay(self.log@).voted_for == step_down_if_needed(s0, ae_term as int).voted_for);
                assert(replay(self.log@).votes_granted == step_down_if_needed(s0, ae_term as int).votes_granted);
                assert(replay(self.log@).match_index == s0.match_index);
                assert(replay(self.log@).next_index == s0.next_index);
                assert(LFollowerAppendEntries(s0, replay(self.log@), c, ae_term as int, ae_leader as int, ae_prev_index as int, ae_prev_term as int, ae_entry_term as int, ae_value as int, LConfChange::NoChange /* [A9 TODO] */, ae_has_entry, ae_leader_commit as int, seg_sends(self.log@)));
            }
            self.close_seg(Ghost(lab));
        } else {
            let ghost lab = fhb_label(ae_term, ae_leader_commit);
            proof {
                assert(seg_sends(self.log@) =~= seq![resp]);
                assert(ae_term as int >= s0.current_term);
                assert(s0.log.len() == old_len as int);
                assert(LFollowerHeartbeat(
                    s0, replay(self.log@), c,
                    ae_term as int, ae_leader_commit as int, 0int, seg_sends(self.log@)));
            }
            self.close_seg(Ghost(lab));
        }

        true
    }
}

/// The certificate issuing point (stage-2 Phase 0): the entry theorem
/// instantiated on a concrete node run. The certificate is THIS line --
/// not "the crate verifies": a refinement claim exists only where the
/// theorem's premises (log_inv, fully_closed, from inv) are exhibited and
/// its conclusion consumed. The run closes seven atomic actions:
/// Timeout; StepDown ; GrantVote (an up-to-date candidate at a higher
/// term); RejectVote (a second candidate at that term -- already voted);
/// Timeout (a fresh campaign); LoseElection (two refusals reach the
/// quorum threshold, abdicating at the same term).
pub fn demo_certificate() {
    let ghost c = LConstants {
        servers: Set::<int>::empty().insert(1int).insert(2int).insert(3int),
        init_config: Set::<int>::empty().insert(1int).insert(2int).insert(3int),
        my_id: 1int,
    };
    let mut peers: Vec<u64> = Vec::new();
    peers.push(1u64);
    peers.push(2u64);
    peers.push(3u64);
    proof {
        assert(peers@ =~= seq![1u64, 2u64, 3u64]);
        assert forall|x: u64| #![auto]
            peers@.contains(x) == c.servers.contains(x as int) by {
            if x == 1u64 || x == 2u64 || x == 3u64 {
                assert(peers@[0] == 1u64 && peers@[1] == 2u64 && peers@[2] == 3u64);
                assert(peers@.contains(x));
            } else {
                if peers@.contains(x) {
                    let i = choose|i: int| 0 <= i < peers@.len() && peers@[i] == x;
                    assert(false);
                }
            }
        }
    }
    let mut node = ExpNode::new(1u64, 2u64, peers, Ghost(c));
    node.on_timeout();
    let _granted = node.handle_request_vote(5u64, 2u64, 0u64, 0u64);
    let _refused = node.handle_request_vote(5u64, 3u64, 0u64, 0u64);
    node.on_timeout();
    node.handle_vote_response(6u64, false, 2u64);
    node.handle_vote_response(6u64, false, 3u64);
    proof {
        assert(log_inv(node.log@, node.c@));
        assert(fully_closed(node.log@));
        theorem_log_refines(node.log@, node.c@);
    }
    assert(is_behavior(trace_of(node.log@), node.c@));
}

} // verus!

//! [O8-3] Membership as the spec reads it (coupling.md §2.13): a membership entry is a `SetConfig` (S9), and the
//! node's active configuration is its effective membership (`MembershipState.effective`, the last membership entry
//! of its log), or the initial configuration while that is the initialization entry at index 0 or there is none.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::view::log_id_index;
use crate::ports::openraft::entry::EntryPayload;
use crate::ports::openraft::type_config::alias::PayloadOf;
use crate::ports::openraft::raft_state::RaftState;
use crate::protocol::RaftOR::raft::{conf_after_cut, last_conf_index, prefix_config, second_last_conf_index, restart_conf_committed, quorums_meet, quorum_refines};
use crate::ports::openraft::coupling::quorum::p_gt;

verus! {

pub type MembershipOf = crate::ports::openraft::Membership<u64, crate::ports::openraft::EmptyNode>;

/// A membership as the spec's configuration pair: `[A]` ↦ `(A, ∅)`, `[old, new]` ↦ `(new, old)` (openraft's joint
/// configuration is `[last, goal]`, `Membership::next_coherent`), the nodes read as their ranks.
pub open spec fn mem_view(u: Set<u64>, m: MembershipOf) -> (Set<int>, Set<int>) {
    if m.configs.len() >= 2 {
        (idx_view(u, m.configs[1]@), idx_view(u, m.configs[0]@))
    } else if m.configs.len() == 1 {
        (idx_view(u, m.configs[0]@), Set::<int>::empty())
    } else {
        (Set::<int>::empty(), Set::<int>::empty())
    }
}

/// A membership entry's change: the whole configuration.
pub open spec fn mem_change(u: Set<u64>, m: MembershipOf) -> LConfChange {
    LConfChange::SetConfig { incoming: mem_view(u, m).0, outgoing: mem_view(u, m).1 }
}

/// A payload's change: a membership payload sets the configuration, any other changes nothing.
pub open spec fn pay_change(u: Set<u64>, p: PayloadOf) -> LConfChange {
    match p {
        EntryPayload::Membership(m) => mem_change(u, m),
        _ => LConfChange::NoChange,
    }
}

/// [K row] A membership the protocol builds: one or two configurations (a uniform or a joint one), of nodes of the
/// universe (K1), every voter one of its nodes.
pub open spec fn mem_wf(u: Set<u64>, m: MembershipOf) -> bool {
    &&& 1 <= m.configs.len() <= 2
    &&& forall|i: int| #![trigger m.configs[i]] 0 <= i < m.configs.len() ==> m.configs[i]@.subset_of(u) && m.configs[i]@.len() >= 1   // [O8-3d] a quorum is defined (`ensure_quorum_defined`)
    &&& voters_noded(m)   // [contract audit, B row 23]
}

/// [contract audit, B row 23] Every voter of the membership is one of its nodes: upstream's `ensure_voter_nodes`, the
/// third check of `Membership::ensure_valid` (the other two are `mem_wf`'s second clause). Opaque: only the row's
/// sites and the copy lemma read it.
#[verifier::opaque]
pub open spec fn voters_noded(m: MembershipOf) -> bool {
    forall|i: int, x: u64| #![trigger m.configs[i]@.contains(x)] 0 <= i < m.configs.len() && m.configs[i]@.contains(x) ==> m.nodes@.contains_key(x)
}

/// [contract audit, B row 13] Every progress entry is one of the membership's nodes (`rebuild_replication_streams`
/// finds each target's node).
pub open spec fn entries_noded(es: Seq<crate::ports::openraft::progress::entry::ProgressEntry>, m: MembershipOf) -> bool {
    forall|t: int| #![trigger es[t]] 0 <= t < es.len() ==> m.nodes@.contains_key(es[t].id)
}

/// [contract audit, B row 13] Entries carrying the voters of a copy of `m` or the ids of `ls`, with `m`'s voters
/// and `ls`'s ids among `m`'s nodes: every entry is one of `m`'s nodes.
pub proof fn lemma_ids_from_noded(es: Seq<crate::ports::openraft::progress::entry::ProgressEntry>, qs: MembershipOf, ls: Seq<u64>, m: MembershipOf)
    requires crate::ports::openraft::coupling::quorum::ids_from(es, crate::ports::openraft::coupling::quorum::union_upto(qs.configs@, qs.configs@.len() as int), ls),
        mem_same(qs, m), voters_noded(m), forall|i: int| 0 <= i < ls.len() ==> m.nodes@.contains_key(#[trigger] ls[i]),
    ensures entries_noded(es, m),
{
    reveal(voters_noded);
    assert forall|t: int| #![trigger es[t]] 0 <= t < es.len() implies m.nodes@.contains_key(es[t].id) by {
        let x = es[t].id;
        if crate::ports::openraft::coupling::quorum::union_upto(qs.configs@, qs.configs@.len() as int).contains(x) {
            crate::ports::openraft::coupling::quorum::lemma_union_contains(qs.configs@, qs.configs@.len() as int, x);
            let i = choose|i: int| 0 <= i < qs.configs@.len() && #[trigger] qs.configs@[i]@.contains(x);
            assert(qs.configs[i]@ == m.configs[i]@);
            assert(m.configs[i]@.contains(x));
        } else {
            assert(ls.contains(x));
            let i = choose|i: int| 0 <= i < ls.len() && ls[i] == x;
            assert(m.nodes@.contains_key(ls[i]));
        }
    }
}

/// [contract audit, B rows 10, 12 and 21] `x` is the list's log id at its index; or at most the purged id, in the
/// log-id order (a snapshot's); or at index 0, of term 0 (the initialization entry).
pub open spec fn id_in(l: crate::ports::openraft::engine::LogIdList<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf>, x: crate::ports::openraft::type_config::alias::LogIdOf) -> bool {
    ||| x.index == 0 && x.leader_id.term == 0
    ||| l.at_view(x.index as int) == Some(x)
    ||| (l.purged matches Some(p) && x.index <= p.index
            && <crate::ports::openraft::type_config::alias::LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&x, &p) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal))
}

/// [contract audit] A list that keeps the held indices at their leaders, and the purged id, keeps `id_in`.
pub proof fn lemma_id_in_kept(a: crate::ports::openraft::engine::LogIdList<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf>, b: crate::ports::openraft::engine::LogIdList<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf>, x: crate::ports::openraft::type_config::alias::LogIdOf)
    requires
        a.wf(), b.wf(), id_in(a, x),
        b.keeps_leaders(a), b.purged == a.purged, b.at_view(0) == a.at_view(0),
    ensures id_in(b, x),
{
    reveal(crate::ports::openraft::engine::LogIdList::wf);
    if x.index >= 1 && a.at_view(x.index as int) == Some(x) {
        crate::ports::openraft::coupling::view::lemma_at_view_holds(a, x.index as int);
        crate::ports::openraft::coupling::view::lemma_at_view_holds(b, x.index as int);
        assert(b.holds_index(x.index as int) && b.leader_at(x.index as int) == a.leader_at(x.index as int));
    }
}

/// [contract audit] A leader's append keeps the memberships' log ids this log's: a kept membership's id stays held
/// (the append keeps the held ids), an appended one is the leader's id in the new range.
#[verifier::spinoff_prover]
pub proof fn lemma_append_mem_ids(a: RaftState, b: RaftState, leader: crate::ports::openraft::type_config::alias::CommittedLeaderIdOf, appended: bool)
    requires
        a.mem_ids_in(), a.log_ids.wf(), b.log_ids.wf(),
        b.log_ids.keeps_leaders(a.log_ids), b.log_ids.purged == a.log_ids.purged, b.log_ids.at_view(0) == a.log_ids.at_view(0),
        b.log_ids.new_range_at(a.log_ids.last_index_view(), b.log_ids.last_index_view(), leader),
        !appended ==> b.membership_state == a.membership_state,
        appended ==> b.membership_state.committed == a.membership_state.effective,
        appended ==> ((*b.membership_state.effective).log_id matches Some(x)
            && x.leader_id == leader && a.log_ids.last_index_view() < x.index && x.index as int <= b.log_ids.last_index_view()),
    ensures b.mem_ids_in(),
{
    reveal(crate::ports::openraft::engine::LogIdList::wf);
    let la = a.log_ids;
    let lb = b.log_ids;
    if let Some(x) = (*a.membership_state.effective).log_id { lemma_id_in_kept(la, lb, x); }
    if let Some(x) = (*a.membership_state.committed).log_id { lemma_id_in_kept(la, lb, x); }
    if appended {
        let x = (*b.membership_state.effective).log_id.unwrap();
        assert(a.log_ids.last_index_view() < x.index as int);
        assert(x.index as int <= lb.last_index_view());
        assert(lb.leader_at(x.index as int) == leader);
        assert(lb.holds_index(x.index as int));
        crate::ports::openraft::coupling::view::lemma_at_view_holds(lb, x.index as int);
    }
}

/// [contract audit, B row 10] What a leader's membership append needs of the effective membership: a log, a vote of a
/// node of the universe above term 0, and the effective membership's id at or below the last log id, well formed,
/// of a leader at most the vote's.
pub open spec fn eff_below_vote(st: RaftState) -> bool {
    let w = st.vote.data.leader_id;
    &&& w.term > 0
    &&& st.log_ids.last_spec() is Some
    &&& (*st.membership_state.effective).log_id matches Some(e) ==> (e.index as int) <= st.log_ids.last_index_view()
            && crate::ports::openraft::shims::verus_glue::is_ge(<crate::ports::openraft::type_config::alias::LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&w, &e.leader_id))
}

/// [contract audit, B row 10] `mem_ids_in` gives a leader's membership append what it needs: the effective
/// membership's id is held (its shadow log term at most the current one), at most the held purged id, or the
/// initialization entry's.
pub proof fn lemma_eff_below_vote(st: RaftState)
    requires
        st.mem_ids_in(), st.log_ids.wf(), st.log_ids_agree(st.gview()), st.log_mono(st.gview()), st.gate_log(st.gview()),
        st.universe().finite(), st.universe().contains(st.vote.data.leader_id.node_id), st.vote.data.leader_id.term > 0,
        st.log_ids.last_spec() is Some,
        st.term_view() == crate::ports::openraft::coupling::rank::enc(st.universe(), st.vote.data.leader_id.term, st.vote.data.leader_id.node_id),
    ensures eff_below_vote(st),
{
    reveal(crate::ports::openraft::engine::LogIdList::wf);
    broadcast use vstd::laws_cmp::group_laws_cmp;
    crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_log_id();
    crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
    let u = st.universe();
    let l = st.log_ids;
    let g = crate::protocol::RaftOR::ghost_log::replay(st.glog()).log;
    let w = st.vote.data.leader_id;
    crate::ports::openraft::coupling::view::lemma_at_view_beyond(l);
    crate::ports::openraft::coupling::view::lemma_at_view_last(l);
    if let Some(e) = (*st.membership_state.effective).log_id {
        if e.index == 0 && e.leader_id.term == 0 {
        } else if l.at_view(e.index as int) == Some(e) && e.index >= 1 {
            // held: its shadow log term is at most the current one
            crate::ports::openraft::coupling::view::lemma_at_view_holds(l, e.index as int);
            assert(g[e.index - 1].term == crate::ports::openraft::coupling::rank::enc(u, e.leader_id.term, e.leader_id.node_id));
            crate::ports::openraft::coupling::rank::lemma_enc_order(u, e.leader_id.term, e.leader_id.node_id, w.term, w.node_id);
        } else if l.at_view(e.index as int) == Some(e) {
            assert(crate::ports::openraft::coupling::view::log_id_wf(u, l.at_view(0)));
        } else {
            // at most the purged id, which is held at a leader at most the vote's
            let p = l.purged.unwrap();
            assert(l.at_view(p.index as int) == Some(p));
            crate::ports::openraft::shims::verus_glue::lemma_log_id_order(e, p);
            if p.index >= 1 {
                crate::ports::openraft::coupling::view::lemma_at_view_holds(l, p.index as int);
                assert(g[p.index - 1].term == crate::ports::openraft::coupling::rank::enc(u, p.leader_id.term, p.leader_id.node_id));
                crate::ports::openraft::coupling::rank::lemma_enc_order(u, p.leader_id.term, p.leader_id.node_id, w.term, w.node_id);
            } else {
                assert(crate::ports::openraft::coupling::view::log_id_wf(u, l.at_view(0)));
            }
            crate::ports::openraft::shims::verus_glue::lemma_leader_id_ge_trans(w, p.leader_id, e.leader_id);
        }
    }
}

/// The effective membership, in specifications.
pub open spec fn eff_mem(st: RaftState) -> MembershipOf {
    (*st.membership_state.effective).membership
}

/// An entry's membership, in specifications.
pub open spec fn entry_mem(e: EntryOf) -> MembershipOf {
    <EntryOf as crate::ports::openraft::entry::RaftEntry>::membership_spec(&e)
}

/// [O8-3c] The default membership (`StoredMembership::default`): no configuration, no node.
pub open spec fn mem_empty(m: MembershipOf) -> bool {
    m.configs.len() == 0 && m.nodes@ =~= Map::<u64, crate::ports::openraft::EmptyNode>::empty()
}

/// [O8-3d] The position of a batch's membership payload (one at most, B row 17).
pub open spec fn batch_mem(ps: Seq<PayloadOf>) -> Option<int> {
    if exists|j: int| #![trigger ps[j]] 0 <= j < ps.len() && ps[j] is Membership {
        Some(choose|j: int| #![trigger ps[j]] 0 <= j < ps.len() && ps[j] is Membership)
    } else {
        None
    }
}

/// [S9] The spec's `committed_at_current_term_of` read off the state: the commit index is positive and the entry
/// there is of the current term.
pub open spec fn committed_at_current_term(st: RaftState) -> bool {
    st.commit_view() > 0 && crate::protocol::RaftOR::ghost_log::replay(st.glog()).log[st.commit_view() - 1].term == st.term_view()
}

/// [O8-3d] The proposal's guards (`LProposeConfChange`, S9), as the port states them at `leader_append_entries`:
/// the proposed membership is well formed (K1: nodes of the universe, non-empty configurations), its quorums meet
/// the active configuration's (`bridge_to`, a B row), and it refines the active configuration's quorums or the
/// leader has committed an entry of its own term (F-O4's finding row: openraft checks neither).
pub open spec fn conf_guards(st: RaftState, m: MembershipOf) -> bool {
    let u = st.universe();
    let nv = mem_view(u, m);
    let a = st.active_conf();
    &&& mem_wf(u, m)
    &&& quorums_meet(nv.0, nv.1, a.0, a.1)
    &&& refines_or_barrier(st, m)
}

/// [O8-3d] F-O4's clause of S9's proposal guard: the proposed membership refines the active configuration's quorums,
/// or an entry of the leader's own term is committed (the own-term barrier). `append_membership`'s path proves it
/// from `ensure_leader_log_committed` (`Engine::lemma_barrier`); `change_membership`'s path, which takes no barrier,
/// carries it as finding row 4.
pub open spec fn refines_or_barrier(st: RaftState, m: MembershipOf) -> bool {
    let nv = mem_view(st.universe(), m);
    let a = st.active_conf();
    quorum_refines(nv.0, nv.1, a.0, a.1) || committed_at_current_term(st)
}

/// [O8-3d] A progress entry kept from the old entries: the same id with the same matching log id (`same_values`
/// keeps both; the stream data may change).
pub open spec fn kept_matching(olds: Seq<crate::ports::openraft::progress::entry::ProgressEntry>, e: crate::ports::openraft::progress::entry::ProgressEntry) -> bool {
    exists|i: int| 0 <= i < olds.len() && (#[trigger] olds[i]).id == e.id && olds[i].matching == e.matching
}

/// `mem_same` is transitive.
pub proof fn lemma_mem_same_trans(a: MembershipOf, b: MembershipOf, c: MembershipOf)
    requires mem_same(a, b), mem_same(b, c),
    ensures mem_same(a, c),
{
    assert forall|i: int| #![trigger a.configs[i]] 0 <= i < a.configs.len() implies a.configs[i]@ == c.configs[i]@ by {
        assert(a.configs[i]@ == b.configs[i]@);
        assert(b.configs[i]@ == c.configs[i]@);
    }
}

/// [K1] A well-formed membership's view names servers of the cluster (ranks of universe nodes).
pub proof fn lemma_mem_view_in_servers(u: Set<u64>, m: MembershipOf, servers: Set<int>)
    requires u.finite(), mem_wf(u, m), servers == Set::<int>::range(0, u.len() as int),
    ensures mem_view(u, m).0.subset_of(servers), mem_view(u, m).1.subset_of(servers),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    assert forall|i: int| #![trigger m.configs[i]] 0 <= i < m.configs.len() implies idx_view(u, m.configs[i]@).subset_of(servers) by {
        assert forall|r: int| #[trigger] idx_view(u, m.configs[i]@).contains(r) implies servers.contains(r) by {
            let x = choose|x: u64| #[trigger] m.configs[i]@.contains(x) && rank(u, x) == r;
            lemma_rank_bounds(u, x);
        }
    }
    if m.configs.len() >= 2 { assert(idx_view(u, m.configs[1]@).subset_of(servers) && idx_view(u, m.configs[0]@).subset_of(servers)); }
    else if m.configs.len() == 1 { assert(idx_view(u, m.configs[0]@).subset_of(servers)); }
}

/// A quorum set's membership, in specifications.
pub open spec fn qs_mem(qs: crate::ports::openraft::proposer::LeaderQuorumSet) -> MembershipOf { *qs }

/// [O8-3c] A leader's or a candidate's quorum set is (a copy of) the effective membership, an entry's.
pub open spec fn qs_ok(qs: crate::ports::openraft::proposer::LeaderQuorumSet, st: RaftState) -> bool {
    &&& (*st.membership_state.effective).log_id is Some
    &&& mem_same(*qs, eff_mem(st))
}

/// Ranks of two subsets of the universe meet where the subsets do.
pub proof fn lemma_idx_view_inter(u: Set<u64>, a: Set<u64>, c: Set<u64>)
    requires u.finite(), a.subset_of(u), c.subset_of(u),
    ensures idx_view(u, a).intersect(idx_view(u, c)) == idx_view(u, a.intersect(c)),
{
    assert forall|r: int| #[trigger] idx_view(u, a).intersect(idx_view(u, c)).contains(r) implies idx_view(u, a.intersect(c)).contains(r) by {
        let x = choose|x: u64| #[trigger] a.contains(x) && rank(u, x) == r;
        let y = choose|y: u64| #[trigger] c.contains(y) && rank(u, y) == r;
        if x < y { lemma_rank_lt(u, x, y); }
        if y < x { lemma_rank_lt(u, y, x); }
        assert(a.intersect(c).contains(x));
    }
    assert forall|r: int| #[trigger] idx_view(u, a.intersect(c)).contains(r) implies idx_view(u, a).intersect(idx_view(u, c)).contains(r) by {
        let x = choose|x: u64| #[trigger] a.intersect(c).contains(x) && rank(u, x) == r;
        assert(a.contains(x) && c.contains(x));
    }
    assert(idx_view(u, a).intersect(idx_view(u, c)) =~= idx_view(u, a.intersect(c)));
}

/// A majority of one configuration, in ranks.
pub proof fn lemma_cfg_majority(u: Set<u64>, c: Set<u64>, a: Set<u64>)
    requires u.finite(), c.subset_of(u), a.subset_of(u), 2 * a.intersect(c).len() > c.len(),
    ensures crate::protocol::RaftOR::raft::majority_of(idx_view(u, a), idx_view(u, c)),
{
    lemma_idx_view_inter(u, a, c);
    lemma_idx_view_len(u, a.intersect(c));
    lemma_idx_view_len(u, c);
}

/// [O8-3c] A quorum of a membership (a majority of each of its configurations) is a quorum of its view.
pub proof fn lemma_mem_quorum(u: Set<u64>, m: MembershipOf, a: Set<u64>)
    requires u.finite(), mem_wf(u, m), crate::ports::openraft::quorum_set::QuorumSet::is_quorum_spec(&m, a), a.subset_of(u),
    ensures crate::protocol::RaftOR::raft::quorum_ok(idx_view(u, a), mem_view(u, m).0, mem_view(u, m).1),
{
    assert(crate::ports::openraft::quorum_set::QuorumSet::is_quorum_spec(&m.configs[0], a));
    if m.configs.len() == 1 {
        lemma_cfg_majority(u, m.configs[0]@, a);
    } else {
        assert(crate::ports::openraft::quorum_set::QuorumSet::is_quorum_spec(&m.configs[1], a));
        lemma_cfg_majority(u, m.configs[0]@, a);
        lemma_cfg_majority(u, m.configs[1]@, a);
    }
}

/// A quorum restricted to the configuration's voters is still one.
pub proof fn lemma_quorum_restrict(q: Set<int>, cfg: Set<int>, out: Set<int>)
    requires crate::protocol::RaftOR::raft::quorum_ok(q, cfg, out),
    ensures crate::protocol::RaftOR::raft::quorum_ok(q.intersect(cfg.union(out)), cfg, out),
{
    assert(q.intersect(cfg.union(out)).intersect(cfg) =~= q.intersect(cfg));
    assert(q.intersect(cfg.union(out)).intersect(out) =~= q.intersect(out));
}

/// [O8-3c] A quorum of a membership, its part in the universe in ranks, is a quorum of its view; no quorum is empty.
pub proof fn lemma_mem_quorum_any(u: Set<u64>, m: MembershipOf, a: Set<u64>)
    requires u.finite(), mem_wf(u, m), crate::ports::openraft::quorum_set::QuorumSet::is_quorum_spec(&m, a),
    ensures
        crate::ports::openraft::quorum_set::QuorumSet::is_quorum_spec(&m, a.intersect(u)),
        crate::protocol::RaftOR::raft::quorum_ok(idx_view(u, a.intersect(u)), mem_view(u, m).0, mem_view(u, m).1),
        a != Set::<u64>::empty(),
{
    assert forall|i: int| #![trigger m.configs[i]] 0 <= i < m.configs.len() implies crate::ports::openraft::quorum_set::QuorumSet::is_quorum_spec(&m.configs[i], a.intersect(u)) by {
        assert(crate::ports::openraft::quorum_set::QuorumSet::is_quorum_spec(&m.configs[i], a));
        assert(a.intersect(u).intersect(m.configs[i]@) =~= a.intersect(m.configs[i]@));
    }
    lemma_mem_quorum(u, m, a.intersect(u));
    assert(crate::ports::openraft::quorum_set::QuorumSet::is_quorum_spec(&m.configs[0], a));
    if a == Set::<u64>::empty() { assert(a.intersect(m.configs[0]@) =~= Set::<u64>::empty()); }
}

/// A superset of a quorum is a quorum.
pub proof fn lemma_quorum_mono(q: Set<int>, q2: Set<int>, cfg: Set<int>, out: Set<int>)
    requires q.subset_of(q2), cfg.finite(), out.finite(), crate::protocol::RaftOR::raft::quorum_ok(q, cfg, out),
    ensures crate::protocol::RaftOR::raft::quorum_ok(q2, cfg, out),
{
    vstd::set_lib::lemma_len_subset(q.intersect(cfg), q2.intersect(cfg));
    vstd::set_lib::lemma_len_subset(q.intersect(out), q2.intersect(out));
}

/// A membership's view is finite.
pub proof fn lemma_mem_view_finite(u: Set<u64>, m: MembershipOf)
    requires u.finite(), mem_wf(u, m),
    ensures mem_view(u, m).0.finite(), mem_view(u, m).1.finite(),
{
    vstd::set_lib::lemma_len_subset(m.configs[0]@, u);
    if m.configs.len() >= 2 { vstd::set_lib::lemma_len_subset(m.configs[1]@, u); }
}

/// [O8-3] Two memberships with the same configurations (a clone; the nodes' data is not read).
pub open spec fn mem_same<NID: crate::ports::openraft::node::NodeId, N: crate::ports::openraft::node::Node>(a: crate::ports::openraft::Membership<NID, N>, b: crate::ports::openraft::Membership<NID, N>) -> bool {
    &&& a.configs.len() == b.configs.len()
    &&& forall|i: int| #![trigger a.configs[i]] 0 <= i < a.configs.len() ==> a.configs[i]@ == b.configs[i]@
    &&& a.nodes@ == b.nodes@
}

/// The same configurations read the same.
pub proof fn lemma_mem_same(u: Set<u64>, a: MembershipOf, b: MembershipOf)
    requires mem_same(a, b),
    ensures mem_view(u, a) == mem_view(u, b), mem_wf(u, a) == mem_wf(u, b), mem_change(u, a) == mem_change(u, b),
        voters_noded(a) == voters_noded(b),   // [contract audit, B row 13]
{
    if a.configs.len() >= 1 { assert(a.configs[0]@ == b.configs[0]@); }
    if a.configs.len() >= 2 { assert(a.configs[1]@ == b.configs[1]@); }
    assert(voters_noded(a) == voters_noded(b)) by {   // [contract audit, B row 23] the same voters and nodes
        reveal(voters_noded);
        assert forall|i: int, x: u64| 0 <= i < b.configs.len() && #[trigger] b.configs[i]@.contains(x) implies a.configs[i]@.contains(x) by { assert(a.configs[i]@ == b.configs[i]@); }
        assert forall|i: int, x: u64| 0 <= i < a.configs.len() && #[trigger] a.configs[i]@.contains(x) implies b.configs[i]@.contains(x) by { assert(a.configs[i]@ == b.configs[i]@); }
    }
    assert(mem_wf(u, a) ==> mem_wf(u, b)) by {
        if mem_wf(u, a) { assert forall|i: int| #![trigger b.configs[i]] 0 <= i < b.configs.len() implies b.configs[i]@.subset_of(u) && b.configs[i]@.len() >= 1 by { assert(a.configs[i]@ == b.configs[i]@); } }
    }
    assert(mem_wf(u, b) ==> mem_wf(u, a)) by {
        if mem_wf(u, b) { assert forall|i: int| #![trigger a.configs[i]] 0 <= i < a.configs.len() implies a.configs[i]@.subset_of(u) && a.configs[i]@.len() >= 1 by { assert(a.configs[i]@ == b.configs[i]@); } }
    }
}

pub type EntryOf = <crate::ports::openraft::type_config_impl::C as crate::ports::openraft::RaftTypeConfig>::Entry;
pub type StoredOf = crate::ports::openraft::type_config::alias::StoredMembershipOf;

/// The positions (ascending) of the last two membership entries of `es` from `i` on (`last_two_memberships`).
pub open spec fn back_mems(es: Seq<EntryOf>, i: int) -> Seq<int>
    decreases es.len() - i,
{
    if i < 0 || i >= es.len() {
        Seq::<int>::empty()
    } else {
        let r = back_mems(es, i + 1);
        if <EntryOf as crate::ports::openraft::entry::RaftEntry>::has_membership_spec(&es[i]) && r.len() < 2 { seq![i].add(r) } else { r }
    }
}

/// Once two are found, an earlier start finds the same two.
pub proof fn lemma_back_mems_full(es: Seq<EntryOf>, j: int, i: int)
    requires 0 <= j <= i <= es.len(), back_mems(es, i).len() == 2,
    ensures back_mems(es, j) == back_mems(es, i),
    decreases i - j,
{
    if j < i { lemma_back_mems_full(es, j + 1, i); }
}

/// The positions lie in `[i, len)`, ascending, at membership entries; at most two.
pub proof fn lemma_back_mems_facts(es: Seq<EntryOf>, i: int)
    requires 0 <= i <= es.len(),
    ensures
        back_mems(es, i).len() <= 2,
        forall|k: int| #![trigger back_mems(es, i)[k]] 0 <= k < back_mems(es, i).len() ==> i <= back_mems(es, i)[k] < es.len()
            && <EntryOf as crate::ports::openraft::entry::RaftEntry>::has_membership_spec(&es[back_mems(es, i)[k]]),
        back_mems(es, i).len() == 2 ==> back_mems(es, i)[0] < back_mems(es, i)[1],
        (forall|k: int| #![trigger es[k]] i <= k < es.len() ==> !<EntryOf as crate::ports::openraft::entry::RaftEntry>::has_membership_spec(&es[k])) ==> back_mems(es, i).len() == 0,
    decreases es.len() - i,
{
    if i < es.len() { lemma_back_mems_facts(es, i + 1); }
}

/// No membership entry of `es` from `i` on lies outside the found positions: none past the last, none between the two.
pub proof fn lemma_back_mems_only(es: Seq<EntryOf>, i: int)
    requires 0 <= i <= es.len(),
    ensures
        forall|k: int| #![trigger es[k]] i <= k < es.len() && <EntryOf as crate::ports::openraft::entry::RaftEntry>::has_membership_spec(&es[k]) ==> {
            let p = back_mems(es, i);
            &&& p.len() >= 1
            &&& p.len() == 1 ==> k == p[0]
            &&& p.len() == 2 ==> (k <= p[0] || k == p[1])
        },
    decreases es.len() - i,
{
    if i < es.len() {
        lemma_back_mems_only(es, i + 1);
        lemma_back_mems_facts(es, i + 1);
    }
}

/// A stored membership is the one of the `k`-th entry: its log id, and its configurations.
pub open spec fn stored_at(sm: StoredOf, es: Seq<EntryOf>, k: int) -> bool {
    &&& sm.log_id == Some(es[k].log_id)
    &&& mem_same(sm.membership, <EntryOf as crate::ports::openraft::entry::RaftEntry>::membership_spec(&es[k]))
}

pub open spec fn eff_of(m: crate::ports::openraft::type_config::alias::MembershipStateOf) -> StoredOf { *m.effective }

pub open spec fn com_of(m: crate::ports::openraft::type_config::alias::MembershipStateOf) -> StoredOf { *m.committed }

/// Two stored memberships alike: the same log id, the same configurations.
pub open spec fn stored_same(a: StoredOf, b: StoredOf) -> bool {
    a.log_id == b.log_id && mem_same(a.membership, b.membership)
}

/// [O8-3d] A snapshot install (`MembershipState::install_membership_snapshot`, the snapshot's last index `i`): an
/// effective membership the snapshot covers (at or below `i`, or none) is replaced by the snapshot's, with the
/// committed one; one beyond `i` is kept (the snapshot's lies within `i`); the committed one is replaced only by a
/// greater log id.
pub open spec fn mem_snap(a: crate::ports::openraft::type_config::alias::MembershipStateOf, b: crate::ports::openraft::type_config::alias::MembershipStateOf, sm: StoredOf, i: int) -> bool {
    &&& (eff_of(a).log_id is None || log_id_index(eff_of(a).log_id) <= i) ==> stored_same(eff_of(b), sm) && stored_same(com_of(b), sm)
    &&& (eff_of(a).log_id matches Some(l) && l.index > i && !(sm.log_id matches Some(x) && x.index >= l.index)) ==> b.effective == a.effective
    &&& (b.effective == a.effective || stored_same(eff_of(b), sm))
    &&& !(eff_of(a).log_id is None || log_id_index(eff_of(a).log_id) <= i) ==> (b.committed == a.committed || p_gt(sm.log_id, com_of(a).log_id))
    &&& (b.committed == a.committed || stored_same(com_of(b), sm))
    &&& eff_of(b).log_id is None ==> b.committed == b.effective
}

/// [O8-3d] `install_full_snapshot`'s effect on the membership when it installed: a conflict at the snapshot's index
/// first cuts the log above the commit (`truncate_logs`, reverting a cut-away effective membership), then the
/// snapshot's membership is installed.
pub open spec fn snap_mem_rel(st0: RaftState, ms1: crate::ports::openraft::type_config::alias::MembershipStateOf, sm: StoredOf, x: crate::ports::openraft::type_config::alias::LogIdOf) -> bool {
    let i = x.index as int;
    let conflict = st0.log_ids.at_view(i) matches Some(l) && l != x;
    let since = <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&st0.io_state.apply_progress.accepted);
    mem_snap(if conflict { mem_cut(st0.membership_state, since as int) } else { st0.membership_state }, ms1, sm, i)
}

/// [K row 47] A snapshot's membership against its content: the content's last configuration entry (its index, its
/// change), or the initialization entry's (index 0, the initial configuration) when the content has none.
pub open spec fn snap_mem_ok(u: Set<u64>, c: LConstants, sm: StoredOf, p: Seq<LLogEntry>) -> bool {
    let k = log_id_index(sm.log_id);
    &&& sm.log_id is Some
    &&& mem_wf(u, sm.membership)
    &&& 0 <= k <= p.len()
    &&& k >= 1 ==> p[k - 1].change == mem_change(u, sm.membership)
    &&& k == 0 ==> mem_view(u, sm.membership) == (c.init_config, Set::<int>::empty())
    &&& forall|j: int| #![trigger p[j]] k <= j < p.len() ==> p[j].change is NoChange
}

/// [contract audit, B row 24] A well-formed membership with no outgoing configuration is a single configuration (a
/// joint one's outgoing configuration has a voter).
pub proof fn lemma_one_config(u: Set<u64>, m: MembershipOf)
    requires u.finite(), mem_wf(u, m), mem_view(u, m).1 == Set::<int>::empty(),
    ensures m.configs.len() == 1,
{
    if m.configs.len() >= 2 {
        assert(m.configs[0]@.subset_of(u) && m.configs[0]@.len() >= 1);
        lemma_idx_view_len(u, m.configs[0]@);
        assert(idx_view(u, m.configs[0]@).len() == 0);
    }
}

/// [O8-3] A function that installs no membership: the effective membership stays, and the committed one stays or
/// becomes the effective one (`MembershipState::commit`). Closed under composition.
pub open spec fn mem_frame(a: crate::ports::openraft::type_config::alias::MembershipStateOf, b: crate::ports::openraft::type_config::alias::MembershipStateOf) -> bool {
    &&& b.effective == a.effective
    &&& (b.committed == a.committed || b.committed == a.effective)
}

/// [S9 §4f] The commit chain (`update_local_committed` and its callers): when the committed membership becomes the
/// effective one (`MembershipState::commit`), the new local commit index has reached the effective entry.
pub open spec fn mem_commit_ok(a: crate::ports::openraft::type_config::alias::MembershipStateOf, b: crate::ports::openraft::type_config::alias::MembershipStateOf, cl: Option<crate::ports::openraft::type_config::alias::LogIdOf>) -> bool {
    b.committed != a.committed ==> (eff_of(a).log_id matches Some(e) ==> (cl matches Some(x) && x.index >= e.index))
}

/// [O8-3] A function that may revert the effective membership to the committed one (a truncation) and installs no
/// other.
pub open spec fn mem_revert(a: crate::ports::openraft::type_config::alias::MembershipStateOf, b: crate::ports::openraft::type_config::alias::MembershipStateOf) -> bool {
    &&& b.committed == a.committed
    &&& (b.effective == a.effective || b.effective == a.committed)
}

impl RaftState {
    /// The index of the effective membership's entry (0: the initialization entry, or none yet).
    pub open spec fn eff_index(&self) -> int {
        log_id_index((*self.membership_state.effective).log_id)
    }

    pub open spec fn com_index(&self) -> int {
        log_id_index((*self.membership_state.committed).log_id)
    }

    /// The active configuration (α's `config`, `outgoing`): the effective membership's above index 0, else the
    /// initial one.
    pub open spec fn active_conf(&self) -> (Set<int>, Set<int>) {
        if self.eff_index() >= 1 {
            mem_view(self.universe(), (*self.membership_state.effective).membership)
        } else {
            (self.gc().init_config, Set::<int>::empty())
        }
    }

    /// [O8-3] The membership state against the shadow log: the effective membership is the last configuration entry
    /// of the log, the committed one the configuration entry before it (or the same), each at its index, and at index
    /// 0 (the initialization entry) the initial configuration.
    pub open spec fn mem_ok(&self, s: LState) -> bool {
        self.mem_ok_log(s.log)
    }

    /// [contract audit, B rows 12 and 21] A membership's log id is this log's (`id_in`).
    pub open spec fn mem_id_in(&self, l: Option<crate::ports::openraft::type_config::alias::LogIdOf>) -> bool {
        match l { Some(x) => id_in(self.log_ids, x), None => true }
    }

    /// [contract audit, B rows 12 and 21] The effective and the committed memberships' log ids are this log's (or a
    /// snapshot's): `mem_ok` ties the memberships to the log by index and content only.
    pub open spec fn mem_ids_in(&self) -> bool {
        &&& self.mem_id_in((*self.membership_state.effective).log_id)
        &&& self.mem_id_in((*self.membership_state.committed).log_id)
        &&& self.zero_held((*self.membership_state.effective).log_id)   // [contract audit, B row 26]
        &&& self.zero_held((*self.membership_state.committed).log_id)
    }

    /// [contract audit, B row 26] A log id at index 0 is held: the log holds the initialization entry, or is purged.
    /// (Index 0 is outside the view: `id_in` and `lid_in` admit the initialization entry over an empty log.)
    pub open spec fn zero_held(&self, l: Option<crate::ports::openraft::type_config::alias::LogIdOf>) -> bool {
        match l { Some(x) => x.index == 0 ==> (self.log_ids.purged is Some || self.log_ids.at_view(0) is Some), None => true }
    }

    /// `mem_ok` against a given shadow log (a restart's: the durable prefix, K row 54).
    pub open spec fn mem_ok_log(&self, g: Seq<LLogEntry>) -> bool {
        let u = self.universe();
        let e = *self.membership_state.effective;
        let m = *self.membership_state.committed;
        let ke = self.eff_index();
        let kc = self.com_index();
        &&& 0 <= kc <= ke <= g.len()
        &&& e.log_id is Some ==> mem_wf(u, e.membership)
        &&& m.log_id is Some ==> mem_wf(u, m.membership)
        &&& ke >= 1 ==> g[ke - 1].change == mem_change(u, e.membership)
        &&& kc >= 1 ==> g[kc - 1].change == mem_change(u, m.membership)
        &&& e.log_id is None ==> mem_empty(e.membership) && m.log_id is None   // [O8-3c] no membership entry yet: none at all
        &&& m.log_id is None ==> mem_empty(m.membership)
        &&& (ke == 0 && e.log_id is Some) ==> mem_view(u, e.membership) == (self.gc().init_config, Set::<int>::empty())
        &&& (kc == 0 && m.log_id is Some) ==> mem_view(u, m.membership) == (self.gc().init_config, Set::<int>::empty())
        &&& forall|p: int| #![trigger g[p]] ke <= p < g.len() ==> g[p].change is NoChange
        &&& forall|p: int| #![trigger g[p]] kc <= p < ke - 1 ==> g[p].change is NoChange
    }
}

impl RaftState {
    /// [S9 §4f] The committed membership becoming the effective one (a commit reaching the active entry) keeps
    /// `mem_ok`; the committed index is then the effective one.
    pub proof fn lemma_mem_keep_commit(a: RaftState, b: RaftState, sa: LState, sb: LState)
        requires
            a.mem_ok(sa),
            mem_frame(a.membership_state, b.membership_state),
            b.gs.universe == a.gs.universe, b.gs.c == a.gs.c, sb.log == sa.log,
        ensures b.mem_ok(sb), b.active_conf() == a.active_conf(), b.eff_index() == a.eff_index(),
            b.com_index() == a.com_index() || b.com_index() == a.eff_index(),
    {
        RaftState::lemma_mem_keep(a, b, sa, sb);
    }

    /// [O8-3d] The leader's configuration entry appended (`append_membership`, the batch's entry `es[j]`): the
    /// effective membership becomes the entry's, at its index in the grown log, the committed one the previous
    /// effective. `mem_ok` holds again; the active configuration is the new membership's; the committed index is the
    /// old effective one.
    pub proof fn lemma_mem_append(a: RaftState, b: RaftState, es: Seq<LLogEntry>, j: int, sa: LState, sb: LState)
        requires
            a.mem_ok(sa),
            b.gs.universe == a.gs.universe, b.gs.c == a.gs.c,
            sb.log == sa.log + es,
            0 <= j < es.len(),
            forall|k: int| #![trigger es[k]] 0 <= k < es.len() && k != j ==> es[k].change is NoChange,
            es[j].change == mem_change(a.universe(), eff_mem(b)),
            mem_wf(a.universe(), eff_mem(b)),
            b.membership_state.committed == a.membership_state.effective,
            (*b.membership_state.effective).log_id is Some,
            b.eff_index() == sa.log.len() + j + 1,
        ensures
            b.mem_ok(sb), b.active_conf() == mem_view(a.universe(), eff_mem(b)), b.com_index() == a.eff_index(), b.eff_index() >= 1,
    {
        let g = sa.log;
        let g2 = sb.log;
        let n = g.len() as int;
        let ke = b.eff_index();
        let kc = b.com_index();
        let kea = a.eff_index();
        assert(kc == kea);
        assert(g2.len() == n + es.len());
        assert(g2[ke - 1] == es[j]);
        if kea >= 1 { assert(g2[kea - 1] == g[kea - 1]); }
        assert forall|p: int| #![trigger g2[p]] ke <= p < g2.len() implies g2[p].change is NoChange by { assert(g2[p] == es[p - n]); }
        assert forall|p: int| #![trigger g2[p]] kc <= p < ke - 1 implies g2[p].change is NoChange by {
            if p < n { assert(g2[p] == g[p]); } else { assert(g2[p] == es[p - n]); }
        }
    }

    /// [O8-3d] A membership kept (or committed) over the same log, or the log extended by entries that change no
    /// configuration: `mem_ok`, and the same active configuration.
    pub proof fn lemma_mem_keep(a: RaftState, b: RaftState, sa: LState, sb: LState)
        requires
            a.mem_ok(sa),
            mem_frame(a.membership_state, b.membership_state),
            b.gs.universe == a.gs.universe, b.gs.c == a.gs.c,
            sa.log.len() <= sb.log.len(),
            forall|p: int| #![trigger sb.log[p]] 0 <= p < sa.log.len() ==> sb.log[p] == sa.log[p],
            forall|p: int| #![trigger sb.log[p]] sa.log.len() <= p < sb.log.len() ==> sb.log[p].change is NoChange,
        ensures
            b.mem_ok(sb), b.active_conf() == a.active_conf(), b.eff_index() == a.eff_index(),
    {
        let g = sa.log;
        let g2 = sb.log;
        let ke = a.eff_index();
        if ke >= 1 { assert(g2[ke - 1] == g[ke - 1]); }
        if a.com_index() >= 1 { assert(g2[a.com_index() - 1] == g[a.com_index() - 1]); }
        assert forall|p: int| #![trigger g2[p]] ke <= p < g2.len() implies g2[p].change is NoChange by {
            if p < g.len() { assert(g2[p] == g[p]); }
        }
        assert forall|p: int| #![trigger g2[p]] b.com_index() <= p < b.eff_index() - 1 implies g2[p].change is NoChange by {
            assert(g2[p] == g[p]);
        }
    }

}

/// [O8-3d] A truncation since index `since` (`MembershipState::truncate`): the effective membership reverts to the
/// committed one when its entry is cut away.
pub open spec fn mem_cut(a: crate::ports::openraft::type_config::alias::MembershipStateOf, since: int) -> crate::ports::openraft::type_config::alias::MembershipStateOf {
    if (*a.effective).log_id matches Some(l) && since <= l.index {
        crate::ports::openraft::MembershipState { committed: a.committed, effective: a.committed }
    } else {
        a
    }
}

/// [O8-3d] An append of `es` (`append_membership`): the last two membership entries of `es` become the committed and
/// the effective membership (one: the previous effective one is committed).
pub open spec fn mem_appended(a: crate::ports::openraft::type_config::alias::MembershipStateOf, b: crate::ports::openraft::type_config::alias::MembershipStateOf, es: Seq<EntryOf>) -> bool {
    let p = back_mems(es, 0);
    &&& p.len() == 0 ==> b == a
    &&& p.len() == 1 ==> b.committed == a.effective && stored_at(*b.effective, es, p[0])
    &&& p.len() == 2 ==> stored_at(*b.committed, es, p[0]) && stored_at(*b.effective, es, p[1])
}

/// [O8-3d] An append (`append_membership`) after a cut: `a`'s log (what the cut left) extended by `es` at their
/// indices (from the cut on, or from the initialization entry on an empty log); the last two membership entries of
/// `es` become the committed and the effective membership: `mem_ok`.
#[verifier::spinoff_prover]
pub proof fn lemma_append_mem(a: RaftState, b: RaftState, es: Seq<EntryOf>, sa: LState, sb: LState)
    requires
        a.mem_ok(sa),
        mem_appended(a.membership_state, b.membership_state, es),
        b.gs.universe == a.gs.universe, b.gs.c == a.gs.c,
        es.len() >= 1,
        forall|j: int| #![trigger es[j]] 0 <= j < es.len() ==> es[j].log_id.index as int == es[0].log_id.index as int + j,
        es[0].log_id.index as int == sa.log.len() + 1 || (es[0].log_id.index == 0 && sa.log.len() == 0),
        sb.log.len() == es[es.len() - 1].log_id.index as int,
        forall|p: int| #![trigger sb.log[p]] 0 <= p < sa.log.len() ==> sb.log[p] == sa.log[p],
        forall|j: int| #![trigger es[j]] 0 <= j < es.len() && es[j].log_id.index >= 1 ==> sb.log[es[j].log_id.index - 1].change == pay_change(a.universe(), es[j].payload),
        // [K row 36] the request's membership entries are well formed, the initialization entry's the initial configuration
        forall|j: int| #![trigger es[j]] 0 <= j < es.len() && es[j].payload is Membership ==> mem_wf(a.universe(), entry_mem(es[j]))
            && (es[j].log_id.index == 0 ==> mem_view(a.universe(), entry_mem(es[j])) == (a.gc().init_config, Set::<int>::empty())),
    ensures b.mem_ok(sb),
{
    let u = a.universe();
    let g1 = sa.log;
    let g = sb.log;
    let n1 = g1.len() as int;
    let off = es[0].log_id.index as int;
    let n = es.len() as int;
    let p = back_mems(es, 0);
    lemma_back_mems_facts(es, 0);
    lemma_back_mems_only(es, 0);
    let e = *b.membership_state.effective;
    let m = *b.membership_state.committed;
    // every new position is an entry's, at its index
    assert forall|q: int| #![trigger g[q]] n1 <= q < g.len() implies ({
        let j = q + 1 - off;
        &&& 0 <= j < n && es[j].log_id.index as int == q + 1
        &&& g[q].change == pay_change(u, es[j].payload)
    }) by {
        let j = q + 1 - off;
        assert(es[n - 1].log_id.index as int == off + (n - 1));
        assert(es[j].log_id.index as int == off + j);
    }
    if p.len() == 0 {
        assert forall|q: int| #![trigger g[q]] n1 <= q < g.len() implies g[q].change is NoChange by {
            let j = q + 1 - off;
            assert(es[j].log_id.index as int == q + 1);
        }
        assert(g.len() >= n1) by { assert(es[n - 1].log_id.index as int == off + (n - 1)); }
        RaftState::lemma_mem_keep(a, b, sa, sb);
    } else if p.len() == 1 {
        let p0 = p[0];
        let ke = es[p0].log_id.index as int;
        assert(ke == off + p0);
        assert(es[p0].payload is Membership);
        lemma_mem_same(u, e.membership, entry_mem(es[p0]));
        assert(ke >= 1 ==> ke - 1 >= n1);
        assert(ke <= g.len()) by { assert(es[n - 1].log_id.index as int == off + (n - 1)); }
        if a.eff_index() >= 1 { assert(g[a.eff_index() - 1] == g1[a.eff_index() - 1]); }
        if ke >= 1 { assert(g[ke - 1].change == pay_change(u, es[p0].payload)); }
        assert forall|q: int| #![trigger g[q]] ke <= q < g.len() implies g[q].change is NoChange by {
            let j = q + 1 - off;
            assert(es[j].log_id.index as int == q + 1);
            assert(j != p0);
        }
        assert forall|q: int| #![trigger g[q]] b.com_index() <= q < b.eff_index() - 1 implies g[q].change is NoChange by {
            if q < n1 { assert(g[q] == g1[q]); } else {
                let j = q + 1 - off;
                assert(es[j].log_id.index as int == q + 1);
                assert(j != p0);
            }
        }
    } else {
        let p0 = p[0];
        let p1 = p[1];
        let kc = es[p0].log_id.index as int;
        let ke = es[p1].log_id.index as int;
        assert(kc == off + p0 && ke == off + p1);
        assert(es[p0].payload is Membership && es[p1].payload is Membership);
        lemma_mem_same(u, e.membership, entry_mem(es[p1]));
        lemma_mem_same(u, m.membership, entry_mem(es[p0]));
        assert(ke <= g.len()) by { assert(es[n - 1].log_id.index as int == off + (n - 1)); }
        if kc >= 1 { assert(g[kc - 1].change == pay_change(u, es[p0].payload)); }
        assert(g[ke - 1].change == pay_change(u, es[p1].payload));
        assert forall|q: int| #![trigger g[q]] ke <= q < g.len() implies g[q].change is NoChange by {
            let j = q + 1 - off;
            assert(es[j].log_id.index as int == q + 1);
        }
        assert forall|q: int| #![trigger g[q]] kc <= q < ke - 1 implies g[q].change is NoChange by {
            let j = q + 1 - off;
            assert(es[j].log_id.index as int == q + 1);
        }
    }
}

/// [O8-3d] A cut since `since` when the log holds that index (`truncate_logs`), else nothing.
pub open spec fn mem_cut_if(a: crate::ports::openraft::type_config::alias::MembershipStateOf, since: int, held: bool) -> crate::ports::openraft::type_config::alias::MembershipStateOf {
    if held { mem_cut(a, since) } else { a }
}

/// The last configuration entry of a log, from its position: an entry there, none above it.
pub proof fn lemma_last_conf(g: Seq<LLogEntry>, k: int)
    requires
        0 <= k <= g.len(),
        k >= 1 ==> !(g[k - 1].change is NoChange),
        forall|p: int| #![trigger g[p]] k <= p < g.len() ==> g[p].change is NoChange,
    ensures crate::protocol::RaftOR::raft::last_conf_index(g) == k,
    decreases g.len(),
{
    if g.len() > k {
        let d = g.drop_last();
        assert(g.last() == g[g.len() - 1]);
        assert forall|p: int| #![trigger d[p]] k <= p < d.len() implies d[p].change is NoChange by { assert(d[p] == g[p]); }
        if k >= 1 { assert(d[k - 1] == g[k - 1]); }
        lemma_last_conf(d, k);
    } else if k >= 1 {
        assert(g.last() == g[k - 1]);
    }
}

/// Entries that change nothing do not change the fold: the fold of a log is the fold of its prefix up to its last
/// configuration entry.
pub proof fn lemma_prefix_config_tail(c: LConstants, g: Seq<LLogEntry>, k: int)
    requires 0 <= k <= g.len(), forall|j: int| #![trigger g[j]] k <= j < g.len() ==> g[j].change is NoChange,
    ensures prefix_config(c, g) == prefix_config(c, g.take(k)),
    decreases g.len(),
{
    if g.len() > k {
        let d = g.drop_last();
        assert(g.last() == g[g.len() - 1]);
        assert forall|j: int| #![trigger d[j]] k <= j < d.len() implies d[j].change is NoChange by { assert(d[j] == g[j]); }
        lemma_prefix_config_tail(c, d, k);
        assert(d.take(k) =~= g.take(k));
    } else {
        assert(g.take(k) =~= g);
    }
}

/// The configuration a fold of a log reaches at its last entry, a whole configuration: that configuration.
pub proof fn lemma_prefix_config_set(c: LConstants, g: Seq<LLogEntry>)
    requires g.len() >= 1, g.last().change is SetConfig,
    ensures crate::protocol::RaftOR::raft::prefix_config(c, g) == (g.last().change->SetConfig_incoming, g.last().change->SetConfig_outgoing),
{
}

/// [O8-3d] The spec's active configuration of a log: the fold up to its last configuration entry, at that index.
pub open spec fn log_conf(c: LConstants, g: Seq<LLogEntry>) -> (Set<int>, Set<int>, int) {
    let k = last_conf_index(g);
    (prefix_config(c, g.take(k)).0, prefix_config(c, g.take(k)).1, k)
}

pub proof fn lemma_lci_le(g: Seq<LLogEntry>)
    ensures 0 <= last_conf_index(g) <= g.len(),
    decreases g.len(),
{
    if g.len() > 0 { lemma_lci_le(g.drop_last()); }
}

/// [S9 §4f] One more entry: a configuration entry makes the previous last one the second-to-last; any other
/// entry keeps the second-to-last configuration entry.
pub proof fn lemma_second_last_push(g: Seq<LLogEntry>, e: LLogEntry)
    ensures second_last_conf_index(g.push(e)) == (if e.change is NoChange { second_last_conf_index(g) } else { last_conf_index(g) }),
{
    let g2 = g.push(e);
    assert(g2.last() == e);
    assert(g2.drop_last() =~= g);
    lemma_lci_le(g);
    if e.change is NoChange {
        let k = last_conf_index(g);
        assert(last_conf_index(g2) == k);
        if k > 0 { assert(g2.take(k - 1) =~= g.take(k - 1)); }
    } else {
        assert(last_conf_index(g2) == g.len() + 1);
        assert(g2.take(g.len() as int) =~= g);
    }
}

impl RaftState {
    /// [S9 §4f] Under `mem_ok`, a committed membership entry below the effective one is the second-to-last
    /// configuration entry of the log (none between them); at the effective one, the committed index is read off
    /// the entry before it only when the two differ.
    pub proof fn lemma_mem_ok_second_last_g(&self, g: Seq<LLogEntry>)
        requires self.mem_ok_log(g), self.com_index() < self.eff_index() || self.eff_index() == 0,
        ensures second_last_conf_index(g) == self.com_index(),
    {
        let ke = self.eff_index();
        let kc = self.com_index();
        self.lemma_conf_of_log_g(g);
        if ke == 0 {
            assert(kc == 0);
        } else {
            let pk = g.take(ke - 1);
            assert forall|p: int| #![trigger pk[p]] kc <= p < pk.len() implies pk[p].change is NoChange by { assert(pk[p] == g[p]); }
            if kc >= 1 { assert(pk[kc - 1] == g[kc - 1]); }
            lemma_last_conf(pk, kc);
        }
    }

    pub proof fn lemma_mem_ok_second_last(&self, s: LState)
        requires self.mem_ok(s), self.com_index() < self.eff_index() || self.eff_index() == 0,
        ensures second_last_conf_index(s.log) == self.com_index(),
    {
        self.lemma_mem_ok_second_last_g(s.log);
    }

    /// [K row 54, widened 2026-10-31] What `get_membership` returns at a restart whose commit is `nc` (it re-applies
    /// the log up to the commit first, so the applied index is `nc`): the effective entry twice when it is applied,
    /// else the entry before it as the committed one. The first form required the second case.
    pub open spec fn restart_mem_ok(&self, nc: int) -> bool {
        ||| self.eff_index() == 0
        ||| self.com_index() < self.eff_index() && self.eff_index() > nc
        ||| self.com_index() == self.eff_index() && self.eff_index() <= nc
    }

    /// [S9 §4f] Under `mem_ok` and K row 54, the committed membership is the spec's known-committed entry after a
    /// restart at commit `nc`.
    pub proof fn lemma_mem_ok_restart_committed(&self, nc: int, s: LState)
        requires self.mem_ok(s), self.restart_mem_ok(nc),
        ensures restart_conf_committed(s.log, nc) == self.com_index(),
    {
        self.lemma_conf_of_log_g(s.log);
        if self.eff_index() > nc && self.eff_index() != 0 {
            self.lemma_mem_ok_second_last_g(s.log);
        } else if self.eff_index() == 0 {
            self.lemma_mem_ok_second_last_g(s.log);
            lemma_lci_le(s.log);
        }
    }
}

/// [O8-3d] One more entry: a configuration entry becomes the active one, any other keeps it.
pub proof fn lemma_log_conf_push(c: LConstants, g: Seq<LLogEntry>, e: LLogEntry)
    requires e.change is NoChange || e.change is SetConfig,
    ensures log_conf(c, g.push(e)) == (if e.change is NoChange { log_conf(c, g) } else { (e.change->SetConfig_incoming, e.change->SetConfig_outgoing, g.len() as int + 1) }),
{
    let g2 = g.push(e);
    assert(g2.last() == e);
    assert(g2.drop_last() =~= g);
    lemma_lci_le(g);
    if e.change is NoChange {
        let k = last_conf_index(g);
        assert(g2.take(k) =~= g.take(k));
    } else {
        assert(g2.take(g2.len() as int) =~= g2);
        lemma_prefix_config_set(c, g2);
    }
}

impl RaftState {
    /// [O8-3d] The active configuration is the fold of the log up to its last configuration entry, the effective one.
    pub proof fn lemma_conf_of_log(&self, s: LState)
        requires self.mem_ok(s),
        ensures
            last_conf_index(s.log) == self.eff_index(),
            prefix_config(self.gc(), s.log.take(self.eff_index())) == self.active_conf(),
            prefix_config(self.gc(), s.log) == self.active_conf(),
            log_conf(self.gc(), s.log) == (self.active_conf().0, self.active_conf().1, self.eff_index()),
    {
        self.lemma_conf_of_log_g(s.log);
    }

    /// `lemma_conf_of_log` against a given log (a restart's durable prefix, K row 54).
    pub proof fn lemma_conf_of_log_g(&self, g: Seq<LLogEntry>)
        requires self.mem_ok_log(g),
        ensures
            last_conf_index(g) == self.eff_index(),
            prefix_config(self.gc(), g.take(self.eff_index())) == self.active_conf(),
            prefix_config(self.gc(), g) == self.active_conf(),
            log_conf(self.gc(), g) == (self.active_conf().0, self.active_conf().1, self.eff_index()),
    {
        let ke = self.eff_index();
        lemma_last_conf(g, ke);
        lemma_prefix_config_tail(self.gc(), g, ke);
        if ke >= 1 {
            assert(g.take(ke).last() == g[ke - 1]);
            lemma_prefix_config_set(self.gc(), g.take(ke));
        } else {
            assert(g.take(0) =~= Seq::<LLogEntry>::empty());
        }
    }

    /// [O8-3d] The spec's cut rule (`conf_after_cut`) on a state in `mem_ok` is the configuration of the kept prefix.
    pub proof fn lemma_conf_after_cut_log(a: RaftState, s: LState, n: int, sa: LState)
        requires
            a.mem_ok(sa), 0 <= n <= sa.log.len(),
            s.log == sa.log, s.config == a.active_conf().0, s.outgoing == a.active_conf().1, s.conf_index == a.eff_index(),
        ensures conf_after_cut(a.gc(), s, n) == log_conf(a.gc(), sa.log.take(n)),
    {
        let g = sa.log;
        let ke = a.eff_index();
        let gn = g.take(n);
        a.lemma_conf_of_log(sa);
        if n >= g.len() {
            assert(gn =~= g);
        } else if ke <= n {
            assert forall|p: int| #![trigger gn[p]] ke <= p < gn.len() implies gn[p].change is NoChange by { assert(gn[p] == g[p]); }
            if ke >= 1 { assert(gn[ke - 1] == g[ke - 1]); }
            lemma_last_conf(gn, ke);
            assert(gn.take(ke) =~= g.take(ke));
        } else {
            let k = last_conf_index(gn);
            lemma_lci_le(gn);
            assert(gn.take(k) =~= g.take(k));
        }
    }

    /// [O8-3d] A snapshot installed over a conflicting log (the content becomes the log): the snapshot's membership
    /// is the content's last configuration entry (K row 47), both effective and committed: `mem_ok`.
    pub proof fn lemma_mem_snap_content(a: RaftState, b: RaftState, sm: StoredOf, p: Seq<LLogEntry>, sa: LState, sb: LState)
        requires
            b.gs.universe == a.gs.universe, b.gs.c == a.gs.c,
            snap_mem_ok(a.universe(), a.gc(), sm, p),
            stored_same(eff_of(b.membership_state), sm), stored_same(com_of(b.membership_state), sm),
            sb.log == p,
        ensures b.mem_ok(sb),
    {
        let u = a.universe();
        lemma_mem_same(u, eff_of(b.membership_state).membership, sm.membership);
        lemma_mem_same(u, com_of(b.membership_state).membership, sm.membership);
    }

    /// [O8-3d] A snapshot installed at a held id (the log stays, its prefix below the snapshot is the content, B row
    /// 47): the membership stays `mem_ok` and the active configuration is unchanged. An effective entry the snapshot
    /// covers is replaced by the content's last configuration entry, the same entry; one beyond it is kept, and the
    /// committed one is replaced only by a greater log id, so never when it lies beyond the snapshot.
    #[verifier::spinoff_prover]
    pub proof fn lemma_mem_snap_held(a: RaftState, b: RaftState, sm: StoredOf, p: Seq<LLogEntry>, i: int, sa: LState, sb: LState)
        requires
            a.mem_ok(sa),
            b.gs.universe == a.gs.universe, b.gs.c == a.gs.c, sb.log == sa.log,
            snap_mem_ok(a.universe(), a.gc(), sm, p),
            p.len() == i, i <= sa.log.len(),
            forall|j: int| #![trigger p[j]] 0 <= j < i ==> sa.log[j] == p[j],
            a.com_index() > i ==> !p_gt(sm.log_id, com_of(a.membership_state).log_id),
            mem_snap(a.membership_state, b.membership_state, sm, i),
        ensures b.mem_ok(sb), b.active_conf() == a.active_conf(), b.eff_index() == a.eff_index(),
    {
        let u = a.universe();
        let g = sa.log;
        let ke = a.eff_index();
        let kc = a.com_index();
        let k = log_id_index(sm.log_id);
        let ea = eff_of(a.membership_state);
        let ma = com_of(a.membership_state);
        let eb = eff_of(b.membership_state);
        let mb = com_of(b.membership_state);
        if ea.log_id is None || ke <= i {
            // the snapshot covers the effective entry: the content's last configuration entry is this very entry
            assert(stored_same(eb, sm) && stored_same(mb, sm));
            lemma_mem_same(u, eb.membership, sm.membership);
            lemma_mem_same(u, mb.membership, sm.membership);
            if ea.log_id is None { assert(ke == 0); }
            assert(k == ke) by {
                if k < ke {
                    assert(g[ke - 1].change == mem_change(u, ea.membership));
                    assert(p[ke - 1] == g[ke - 1]);
                } else if k > ke {
                    assert(p[k - 1].change == mem_change(u, sm.membership));
                    assert(g[k - 1] == p[k - 1]);
                }
            }
            if k >= 1 {
                assert(g[k - 1] == p[k - 1]);
                assert(g[k - 1].change == mem_change(u, ea.membership));
                assert(mem_view(u, ea.membership) == mem_view(u, sm.membership));
            }
        } else {
            // the effective entry lies beyond the snapshot: kept; the committed one too, or replaced by the content's
            // last configuration entry, which lies below the snapshot
            assert(b.membership_state.effective == a.membership_state.effective);
            if b.membership_state.committed == a.membership_state.committed {
            } else {
                assert(kc <= i);
                assert(stored_same(mb, sm));
                lemma_mem_same(u, mb.membership, sm.membership);
                if k >= 1 { assert(g[k - 1] == p[k - 1]); }
                assert forall|q: int| #![trigger g[q]] k <= q < ke - 1 implies g[q].change is NoChange by {
                    if q < i { assert(g[q] == p[q]); }
                }
            }
        }
    }

    /// [O8-3d] A cut of the log to its first `n` entries (a refusal's, S3, or an accept's conflict), with the
    /// membership reverted where the effective entry is cut away (`truncate`): `mem_ok`, and the active
    /// configuration the spec's (`conf_after_cut`). The committed entry is never cut (B rows 5, 25).
    pub proof fn lemma_cut_mem(a: RaftState, b: RaftState, s: LState, n: int, sa: LState, sb: LState)
        requires
            a.mem_ok(sa),
            0 <= n < sa.log.len(),
            b.membership_state == mem_cut(a.membership_state, n + 1),
            a.com_index() <= n,
            sb.log == sa.log.take(n),
            b.gs.universe == a.gs.universe, b.gs.c == a.gs.c,
            s.log == sa.log, s.config == a.active_conf().0, s.outgoing == a.active_conf().1, s.conf_index == a.eff_index(),
        ensures
            b.mem_ok(sb),
            b.active_conf() == (conf_after_cut(a.gc(), s, n).0, conf_after_cut(a.gc(), s, n).1),
            b.eff_index() == conf_after_cut(a.gc(), s, n).2,
    {
        let g = sa.log;
        let g2 = sb.log;
        let ke = a.eff_index();
        let kc = a.com_index();
        assert forall|p: int| #![trigger g2[p]] 0 <= p < n implies g2[p] == g[p] by {}
        if ke <= n {
            assert(b.membership_state == a.membership_state);
            if ke >= 1 { assert(g2[ke - 1] == g[ke - 1]); }
            if kc >= 1 { assert(g2[kc - 1] == g[kc - 1]); }
        } else {
            assert(b.eff_index() == kc && b.com_index() == kc);
            if kc >= 1 { assert(g2[kc - 1] == g[kc - 1]); }
            assert forall|p: int| #![trigger g2[p]] kc <= p < g2.len() implies g2[p].change is NoChange by {
                assert(g2[p] == g[p]);
            }
            // the spec refolds to the last configuration entry of the kept prefix: the committed one
            lemma_last_conf(g2, kc);
            assert(s.log.take(n) == g2);
            if kc >= 1 {
                assert(g2.take(kc).last() == g[kc - 1]);
                lemma_prefix_config_set(a.gc(), g2.take(kc));
            } else {
                assert(g2.take(0) =~= Seq::<LLogEntry>::empty());
            }
        }
    }

    /// [O8-3c] A member (of the effective membership, or a voter of the committed one) has a membership entry: the
    /// effective membership has a log id.
    pub proof fn lemma_member_eff_some(&self, id: u64, s: LState)
        requires self.mem_ok(s),
            self.membership_state.contains_spec(id) || (*self.membership_state.committed).membership.is_voter_spec(id),
        ensures (*self.membership_state.effective).log_id is Some,
    {
        if (*self.membership_state.effective).log_id is None {
            assert(eff_mem(*self).nodes@ =~= Map::<u64, crate::ports::openraft::EmptyNode>::empty());
            assert(!self.membership_state.contains_spec(id));
            assert(com_of(self.membership_state).membership.configs.len() == 0);
        }
    }

    /// [contract audit, B row 13] The effective membership's voters are its nodes: an entry's membership is `mem_wf`,
    /// and with no entry there is no voter.
    pub proof fn lemma_eff_voters_noded(&self, s: LState)
        requires self.mem_ok(s),
        ensures voters_noded(eff_mem(*self)),
    {
        if (*self.membership_state.effective).log_id is None {
            assert(eff_mem(*self).configs.len() == 0);
            reveal(voters_noded);
        }
    }

    /// [contract audit, B row 23] A voter of the effective membership is one of its nodes: an entry's membership is
    /// `mem_wf` (`voters_noded`), and with no entry there is no voter.
    pub proof fn lemma_voter_member(&self, id: u64, s: LState)
        requires self.mem_ok(s),
        ensures eff_mem(*self).is_voter_spec(id) ==> self.membership_state.contains_spec(id),
    {
        if eff_mem(*self).is_voter_spec(id) {
            let i = choose|i: int| 0 <= i < eff_mem(*self).configs.len() && #[trigger] eff_mem(*self).configs[i]@.contains(id);
            if (*self.membership_state.effective).log_id is None {
                assert(eff_mem(*self).configs.len() == 0);
            } else {
                reveal(voters_noded);
                assert(eff_mem(*self).configs[i]@.contains(id));
            }
        }
    }

    /// [contract audit, B row 31] A node of the effective membership, or a voter of the committed one, holds a log:
    /// a membership with a node or a voter has a log id (`mem_ok`: with no entry there is none at all), and that id is
    /// the log's (`mem_ids_in`): at its index, at most the purged id, or the initialization entry's, which is held.
    pub proof fn lemma_member_holds_log(&self, id: u64, s: LState)
        requires
            self.mem_ok(s), self.mem_ids_in(),
            self.membership_state.contains_spec(id) || (*self.membership_state.committed).membership.is_voter_spec(id),
        ensures self.log_ids.last_spec() is Some,
    {
        let e = *self.membership_state.effective;
        let m = *self.membership_state.committed;
        if e.log_id is None {
            assert(mem_empty(e.membership) && mem_empty(m.membership));
            if m.membership.is_voter_spec(id) {
                let i = choose|i: int| 0 <= i < m.membership.configs.len() && #[trigger] m.membership.configs[i]@.contains(id);
            }
            assert(!e.membership.nodes@.contains_key(id));
            assert(false);
        }
        let x = e.log_id.unwrap();
        assert(id_in(self.log_ids, x) && self.zero_held(e.log_id));
        if self.log_ids.purged is None && self.log_ids.key_log_ids.len() == 0 {
            assert(self.log_ids.at_view(x.index as int) is None);
            assert(self.log_ids.at_view(0) is None);
            assert(false);
        }
    }

    /// [contract audit, B row 24] A commit at index 0 keeps a member a member. If it makes the effective membership the
    /// committed one, the effective entry is the initialization entry, and so is the committed one a voter is read
    /// from: both read as the initial configuration, a single configuration with the same voters.
    pub proof fn lemma_member_commit_zero(&self, ms1: crate::ports::openraft::type_config::alias::MembershipStateOf, x: crate::ports::openraft::type_config::alias::LogIdOf, id: u64, s: LState)
        requires
            self.mem_ok(s), self.universe().finite(),
            mem_frame(self.membership_state, ms1), mem_commit_ok(self.membership_state, ms1, Some(x)), x.index == 0,
            self.membership_state.contains_spec(id) || (*self.membership_state.committed).membership.is_voter_spec(id),
        ensures ms1.contains_spec(id) || (*ms1.committed).membership.is_voter_spec(id),
    {
        broadcast use vstd::set::Set::lemma_map_contains;
        let u = self.universe();
        let e = *self.membership_state.effective;
        let m = *self.membership_state.committed;
        if ms1.committed != self.membership_state.committed && !self.membership_state.contains_spec(id) {
            let i = choose|i: int| 0 <= i < m.membership.configs.len() && #[trigger] m.membership.configs[i]@.contains(id);
            assert(m.log_id is Some && e.log_id is Some);
            assert(self.eff_index() == 0 && self.com_index() == 0);
            lemma_one_config(u, m.membership);
            lemma_one_config(u, e.membership);
            assert(i == 0);
            let a = m.membership.configs[0]@;
            let b = e.membership.configs[0]@;
            assert(idx_view(u, a) == idx_view(u, b));
            assert(a.contains(id) && u.contains(id));
            assert(idx_view(u, a).contains(rank(u, id)));
            let y = choose|y: u64| #[trigger] b.contains(y) && rank(u, y) == rank(u, id);
            assert(u.contains(y));
            if y < id { lemma_rank_lt(u, y, id); }
            if id < y { lemma_rank_lt(u, id, y); }
            assert(e.membership.configs[0]@.contains(id));
            assert(e.membership.is_voter_spec(id));
        }
    }

    /// [O8-3c] A quorum set that is the effective membership: its view is the active configuration.
    pub proof fn lemma_qs_conf(&self, qs: crate::ports::openraft::proposer::LeaderQuorumSet, s: LState)
        requires self.mem_ok(s), qs_ok(qs, *self),
        ensures mem_wf(self.universe(), *qs), mem_view(self.universe(), *qs) == self.active_conf(),
    {
        lemma_mem_same(self.universe(), qs_mem(qs), eff_mem(*self));
    }
}

} // verus!

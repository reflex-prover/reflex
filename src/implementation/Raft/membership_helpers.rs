//! [A9] Hand-written exec helpers for the membership quorum predicates the
//! transpiled composite handlers decide at run time (`election_quorum_after`
//! in `LHandleVoteResponseMsg`). The spec predicates are set-cardinality
//! statements over the applied configuration; the exec versions count the
//! configuration's members that voted. Hand-maintained (not transpiled):
//! the transpiler has no exec lowering for `Set::intersect`.
use crate::generated::Raft::types_gen::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::types::*;
use vstd::prelude::*;
use vstd::set_lib::*;
use crate::implementation::Raft::helpers::*;
use std::collections::HashSet;

verus! {


broadcast use crate::ports::hash_wf::group_tables_wf; // [trusted, Verus 0.2026.12] see ports/hash_wf.rs
/// The members of `config` (as ints) that `votes` contains: the spec's
/// `votes.intersect(config)` written from the configuration's side.
pub open spec fn voted_members(votes: Set<int>, config: Set<int>) -> Set<int> {
    config.filter(|v: int| votes.contains(v))
}

pub proof fn lemma_voted_members_is_intersect(votes: Set<int>, config: Set<int>)
    ensures voted_members(votes, config) =~= votes.intersect(config),
{
}

/// The members of a configuration as a vector (a snapshot to iterate over).
/// Trusted like `hashsets::hashset_to_vec`: a HashSet iterates each key once
/// (vstd states this of `HashSet::iter`, but a verified for-loop over the
/// iterator is not worth its weight here).
#[verifier(external_body)]
pub fn config_members<S: core::hash::BuildHasher>(s: &HashSet<u64, S>) -> (out: Vec<u64>)
    ensures out@.to_set() == s@, out@.no_duplicates(), out.len() == s@.len(),
{
    let mut out = Vec::with_capacity(s.len());
    for k in s.iter() { out.push(*k); }
    out
}

/// The mapped image of a sequence prefix's element set: one more element
/// when the next element is taken.
proof fn lemma_take_set_step(members: Seq<u64>, i: int)
    requires 0 <= i < members.len(), members.no_duplicates(),
    ensures
        members.take(i + 1).to_set().map(|x: u64| x as int)
            =~= members.take(i).to_set().map(|x: u64| x as int).insert(members[i] as int),
        !members.take(i).to_set().map(|x: u64| x as int).contains(members[i] as int),
{
    broadcast use vstd::seq_lib::group_seq_properties;
    broadcast use vstd::seq::Seq::to_set_ensures;
    let f = |x: u64| x as int;
    let m = members[i];
    members.lemma_take_succ_push(i);
    members.take(i).lemma_push_to_set_commute(m);
    members.take(i).to_set().lemma_set_map_insert_commute(m, f);
    assert(!members.take(i).to_set().contains(m)) by {
        if members.take(i).to_set().contains(m) {
            assert(members.take(i).contains(m));
            let j = choose |j: int| 0 <= j < members.take(i).len() && #[trigger] members.take(i)[j] == m;
            assert(members[j] == members[i]);
            assert(j != i);
            assert(false);
        }
    }
    lemma_set_map_not_contains(members.take(i).to_set(), m);
}

/// Count the members of `config` that are in `votes` (both as u64 sets).
/// The count is the cardinality of the spec-level intersection.
pub exec fn count_voted_members(votes: &HashSet<u64>, config: &HashSet<u64>) -> (n: usize)
    ensures n as int == votes@.map(|x: u64| x as int).intersect(config@.map(|x: u64| x as int)).len(),
{
    broadcast use vstd::std_specs::hash::group_hash_axioms;
    // iterate over a snapshot of the configuration's members
    let members: Vec<u64> = config_members(config);
    let mut n: usize = 0;
    let mut i: usize = 0;
    let ghost mut seen: Set<int> = Set::<int>::empty();
    proof {
        broadcast use vstd::seq::Seq::to_set_ensures;
        assert(members@.take(0) =~= Seq::<u64>::empty());
        assert(members@.take(0).to_set() =~= Set::<u64>::empty());
        assert(seen =~= members@.take(0).to_set().map(|x: u64| x as int).intersect(votes@.map(|x: u64| x as int)));
    }
    while i < members.len()
        invariant
            i <= members.len(),
            n <= i,
            members@.to_set() == config@, members@.no_duplicates(),
            seen =~= members@.take(i as int).to_set().map(|x: u64| x as int).intersect(votes@.map(|x: u64| x as int)),
            n as int == seen.len(),
            seen.finite(),
        decreases members.len() - i,
    {
        let m = members[i];
        proof { lemma_take_set_step(members@, i as int); }
        let ghost prev = members@.take(i as int).to_set().map(|x: u64| x as int);
        let ghost next = members@.take(i as int + 1).to_set().map(|x: u64| x as int);
        proof {
            assert(next == prev.insert(m as int));
            assert(!prev.contains(m as int));
        }
        if votes.contains(&m) {
            proof {
                let vi = votes@.map(|x: u64| x as int);
                assert(votes@.contains(m));
                assert(votes@.map(|x: u64| x as int).contains(m as int));
                assert(!seen.contains(m as int));
                vstd::set::lemma_set_insert_len(seen, m as int);
                let seen2 = seen.insert(m as int);
                assert forall |z: int| #![auto] seen2.contains(z) <==> next.intersect(vi).contains(z) by {
                    if z == m as int {
                        assert(seen2.contains(z) && next.contains(z) && vi.contains(z));
                    } else {
                        assert(seen2.contains(z) <==> seen.contains(z));
                        assert(next.contains(z) <==> prev.contains(z));
                    }
                }
                assert(seen2 =~= next.intersect(vi));
                seen = seen2;
            }
            n = n + 1;
        } else {
            proof {
                let vi = votes@.map(|x: u64| x as int);
                assert(!votes@.contains(m));
                assert(!votes@.map(|x: u64| x as int).contains(m as int)) by {
                    if votes@.map(|x: u64| x as int).contains(m as int) {
                        let a = choose |a: u64| votes@.contains(a) && (a as int) == (m as int);
                        assert(a == m);
                    }
                }
                assert forall |z: int| #![auto] seen.contains(z) <==> next.intersect(vi).contains(z) by {
                    if z == m as int {
                        assert(!seen.contains(z) && !vi.contains(z));
                    } else {
                        assert(next.contains(z) <==> prev.contains(z));
                    }
                }
                assert(seen =~= next.intersect(vi));
            }
        }
        i = i + 1;
    }
    proof {
        assert(members@.take(i as int) =~= members@);
        assert(seen =~= votes@.map(|x: u64| x as int).intersect(config@.map(|x: u64| x as int)));
    }
    n
}

/// `election_quorum_after` decided at run time.
pub exec fn Celection_quorum_after(s: &CState, voter: &u64) -> (r: bool)
    requires s.valid(),
    ensures r == election_quorum_after(s@, *voter as int),
{
    broadcast use vstd::std_specs::hash::group_hash_axioms;
    let mut votes: HashSet<u64> = crate::common::collections::hashsets::clone_hashset_u64(&*s.votes_granted);
    votes.insert(*voter);
    let n = count_voted_members(&votes, &*s.config);
    let maj: usize = s.config.len() / 2 + 1;
    // [A9-2] in a joint configuration the outgoing half must agree as well
    let n2 = count_voted_members(&votes, &*s.outgoing);
    let maj2: usize = s.outgoing.len() / 2 + 1;
    let out_empty = s.outgoing.len() == 0;
    proof {
        assert(votes@ == s.votes_granted@.insert(*voter));
        s.votes_granted@.lemma_set_map_insert_commute(*voter, |x: u64| x as int);
        assert(votes@.map(|x: u64| x as int) =~= s@.votes_granted.insert(*voter as int));
        crate::common::collections::hashsets::lemma_hashset_u64_len_eq_mapped(&*s.config);
        assert(maj as int == majority(s@.config));
        crate::common::collections::hashsets::lemma_hashset_u64_len_eq_mapped(&*s.outgoing);
        assert(maj2 as int == majority(s@.outgoing));
        lemma_outgoing_stable_iff(&*s.outgoing);
    }
    n >= maj && (out_empty || n2 >= maj2)
}

/// [A9-2] A concrete outgoing half is empty exactly when the spec's is stable.
proof fn lemma_outgoing_stable_iff(o: &HashSet<u64>)
    ensures stable(o@.map(|x: u64| x as int)) <==> o.len() == 0,
{
    broadcast use vstd::std_specs::hash::group_hash_axioms;
    crate::common::collections::hashsets::lemma_hashset_u64_len_eq_mapped(o);
    let v = o@.map(|x: u64| x as int);
    if o.len() == 0 {
        assert(v.len() == 0);
        v.lemma_len0_is_empty();
        assert(v =~= Set::<int>::empty());
    } else {
        assert(v.len() > 0);
        if v =~= Set::<int>::empty() { assert(v.len() == 0); }
    }
}

/// `election_quorum_ok` decided at run time.
pub exec fn Celection_quorum_ok(s: &CState) -> (r: bool)
    requires s.valid(),
    ensures r == election_quorum_ok(s@),
{
    let n = count_voted_members(&*s.votes_granted, &*s.config);
    let maj: usize = s.config.len() / 2 + 1;
    let n2 = count_voted_members(&*s.votes_granted, &*s.outgoing);
    let maj2: usize = s.outgoing.len() / 2 + 1;
    let out_empty = s.outgoing.len() == 0;
    proof {
        crate::common::collections::hashsets::lemma_hashset_u64_len_eq_mapped(&*s.config);
        assert(maj as int == majority(s@.config));
        crate::common::collections::hashsets::lemma_hashset_u64_len_eq_mapped(&*s.outgoing);
        assert(maj2 as int == majority(s@.outgoing));
        lemma_outgoing_stable_iff(&*s.outgoing);
    }
    n >= maj && (out_empty || n2 >= maj2)
}

/// [A9] `LLoadConfig` at run time (the spec action is refinement-target
/// only, so the transpiler emits no handler for it): the applied
/// configuration becomes the initial configuration. The transpiled host calls
/// it once, right after `CInit`.
pub exec fn CLoadConfig(s: &CState, c: &CConstants) -> (res: CState)
    requires s.valid(), c.valid(), s@.config == Set::<int>::empty(), s@.conf_index == 0,
    ensures res.valid(), LLoadConfig(s@, res@, c@, Seq::<LRaftMessage>::empty()),
{
    let mut res = s.clone();
    res.config = std::sync::Arc::new(crate::common::collections::hashsets::clone_hashset_u64(&c.init_config));
    proof {
        assert(res@.config == c@.init_config);
        assert(res@ == (LState { config: c@.init_config, ..s@ }));
    }
    res
}

} // verus!

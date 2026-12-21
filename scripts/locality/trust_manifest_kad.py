#!/usr/bin/env python3
"""Split of the libp2p-kad manifest (src/ports/kad/surface/trusted.txt) into the groups of
docs/ghost-log/libp2p/verification-summary.md. Every item is placed by hand, keyed by `file:name kind`; the script
fails when the manifest holds an item that is not placed, or a placed item is gone, so the
document's counts cannot drift from the manifest unnoticed.

    python3 scripts/locality/trust_manifest_kad.py            # the counts
    python3 scripts/locality/trust_manifest_kad.py "T4 std"   # the items of the groups with that prefix
"""
import collections
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
MANIFEST = ROOT / "src/ports/kad/surface/trusted.txt"

GROUPS = {
    "T4 hash, XOR metric, byte views": """
        kbucket/key.rs:asref_kb uninterp
        kbucket/key.rs:axiom_asref_key admit
        kbucket/key.rs:axiom_asref_key_bytes admit
        kbucket/key.rs:axiom_borrow_record_key admit
        kbucket/key.rs:axiom_borrow_vec admit
        kbucket/key.rs:axiom_dist_val_injective admit
        kbucket/key.rs:axiom_distance_obeys_cmp admit
        kbucket/key.rs:axiom_high_bits_clear admit
        kbucket/key.rs:axiom_honest_key admit
        kbucket/key.rs:axiom_into_kb_key admit
        kbucket/key.rs:axiom_kb_dist_injective admit
        kbucket/key.rs:axiom_kb_dist_symmetric admit
        kbucket/key.rs:axiom_kb_dist_zero admit
        kbucket/key.rs:axiom_kb_of_injective admit
        kbucket/key.rs:axiom_log2_bound admit
        kbucket/key.rs:axiom_rank_of_kb_injective admit
        kbucket/key.rs:axiom_top_bit admit
        kbucket/key.rs:borrow_bytes uninterp
        kbucket/key.rs:dist_bit uninterp
        kbucket/key.rs:dist_val uninterp
        kbucket/key.rs:distance*2 external_body
        kbucket/key.rs:distance_bit external_body
        kbucket/key.rs:from external_body
        kbucket/key.rs:from_spec uninterp
        kbucket/key.rs:honest_key uninterp
        kbucket/key.rs:ilog2 external_body
        kbucket/key.rs:into_kb uninterp
        kbucket/key.rs:kb_dist uninterp
        kbucket/key.rs:kb_of uninterp
        kbucket/key.rs:kb_ref external_body
        kbucket/key.rs:new external_body
        kbucket/key.rs:rank_of_kb uninterp
        record.rs:axiom_key_view_injective admit
        reply.rs:axiom_bucket_order admit
        reply.rs:axiom_xor_geometry admit
        reply.rs:bucket_order uninterp
        reply.rs:sched_dist uninterp
        shims/libp2p_identity.rs:axiom_peer_bytes_injective admit
        shims/libp2p_identity.rs:from_bytes external_body
        shims/libp2p_identity.rs:peer_bytes uninterp
        shims/libp2p_identity.rs:to_bytes external_body
        surface/views.rs:addr_of uninterp
        surface/views.rs:axiom_bucket_coupling admit
        surface/views.rs:axiom_dist_coupling admit
        surface/views.rs:axiom_dist_kb admit
        surface/views.rs:axiom_key_of_kb admit
        surface/views.rs:axiom_rank_of_peer_kb admit
        surface/views.rs:axiom_views_injective admit
        surface/views.rs:key_of uninterp
        surface/views.rs:key_of_kb uninterp
        surface/views.rs:rank_of uninterp
        surface/views.rs:value_of uninterp
    """,
    "T4 clock": """
        shims/futures_timer.rs:delay_fired uninterp
        shims/futures_timer.rs:new external_body
        shims/std_specs.rs:as_secs assume_spec
        shims/std_specs.rs:from_secs assume_spec
        shims/std_specs.rs:is_zero assume_spec
        shims/std_specs.rs:subsec_nanos assume_spec
        shims/web_time.rs:add external_body
        shims/web_time.rs:axiom_instant_add admit
        shims/web_time.rs:axiom_max_dur_secs admit
        shims/web_time.rs:cmp external_body
        shims/web_time.rs:dur_secs uninterp
        shims/web_time.rs:dur_ticks uninterp
        shims/web_time.rs:eq external_body
        shims/web_time.rs:instant_add uninterp
        shims/web_time.rs:instant_add_ok uninterp
        shims/web_time.rs:instant_sub uninterp
        shims/web_time.rs:max_dur_secs uninterp
        shims/web_time.rs:now external_body
        shims/web_time.rs:partial_cmp external_body
        shims/web_time.rs:sub external_body
        shims/web_time.rs:ticks uninterp
        surface/views.rs:axiom_ticks_nonneg admit
        surface/views.rs:axiom_ticks_per_sec_pos admit
        surface/views.rs:ticks_per_sec uninterp
    """,
    "T4 std gaps": """
        behaviour.rs:addrs_vec_k3 external_body
        behaviour.rs:clone external_body
        behaviour.rs:extend_addrs_k3 external_body
        behaviour.rs:replace_eq_k3 external_body
        behaviour.rs:retain_ne_k3 external_body
        kbucket/key.rs:cmp external_body
        kbucket/key.rs:eq external_body
        kbucket/key.rs:partial_cmp external_body
        query/peers/closest/disjoint.rs:keys_clone_k3 external_body
        record.rs:axiom_into_key_refl admit
        record.rs:axiom_key_key_model admit
        record.rs:clone*3 external_body
        record.rs:from_spec uninterp
        record.rs:into_key uninterp
        record.rs:key_eq external_body
        record.rs:to_vec external_body
        record/store/memory.rs:pset uninterp
        record/store/memory.rs:pset_insert_k3 external_body
        record/store/memory.rs:pset_new_k3 external_body
        record/store/memory.rs:pset_remove_k3 external_body
        shims/bytes.rs:copy_from_slice external_body
        shims/bytes.rs:from_spec uninterp
        shims/fnv.rs:axiom_fnv_builds_valid_hashers admit
        shims/libp2p_core.rs:clone external_body
        shims/libp2p_core.rs:eq external_body
        shims/libp2p_identity.rs:axiom_peer_id_key_model admit
        shims/libp2p_identity.rs:eq external_body
        shims/libp2p_swarm.rs:listen_external_addrs_k3 external_body
        shims/smallvec.rs:inline_size external_body
        shims/smallvec.rs:push external_body
        shims/smallvec.rs:remove external_body
        shims/smallvec.rs:set external_body
        shims/smallvec.rs:shrink_to_fit external_body
        shims/std_specs.rs:abort external_body
        shims/std_specs.rs:addrs_collect_k3 external_body
        shims/std_specs.rs:addrs_insert_k3 external_body
        shims/std_specs.rs:axiom_exact_len admit
        shims/std_specs.rs:axiom_query_id_key_model admit
        shims/std_specs.rs:axiom_vec_into_iter admit
        shims/std_specs.rs:btree_get_mut external_body
        shims/std_specs.rs:btree_insert_k3 external_body
        shims/std_specs.rs:btree_iter_mut external_body
        shims/std_specs.rs:btree_len_k3 external_body
        shims/std_specs.rs:btree_pop_last_k3 external_body
        shims/std_specs.rs:checked_add_usize external_body
        shims/std_specs.rs:checked_inc_u32 external_body
        shims/std_specs.rs:checked_inc_usize external_body
        shims/std_specs.rs:checked_shr_u64 external_body
        shims/std_specs.rs:collect_vec external_body
        shims/std_specs.rs:cow_peer_owned external_body
        shims/std_specs.rs:cow_record_owned external_body
        shims/std_specs.rs:cow_record_ref external_body
        shims/std_specs.rs:debug_assert_k3 external_body
        shims/std_specs.rs:deref assume_spec
        shims/std_specs.rs:exact_len uninterp
        shims/std_specs.rs:exact_size_len external_body
        shims/std_specs.rs:fin*2 uninterp
        shims/std_specs.rs:finish*2 external_body
        shims/std_specs.rs:hash_iter_mut external_body
        shims/std_specs.rs:hash_keys external_body
        shims/std_specs.rs:into_iter_len_k3 external_body
        shims/std_specs.rs:into_owned assume_spec
        shims/std_specs.rs:next*2 external_body
        shims/std_specs.rs:node_ids_k3 external_body
        shims/std_specs.rs:nonzero_min external_body
        shims/std_specs.rs:or assume_spec
        shims/std_specs.rs:or_else assume_spec
        shims/std_specs.rs:or_insert_with assume_spec
        shims/std_specs.rs:orig*2 uninterp
        shims/std_specs.rs:refs_chain_k3 external_body
        shims/std_specs.rs:refs_k3 external_body
        shims/std_specs.rs:remaining*2 uninterp
        shims/std_specs.rs:shrink_to_fit assume_spec
        shims/std_specs.rs:to_owned assume_spec
        shims/std_specs.rs:vec_deque_is_empty external_body
        shims/std_specs.rs:waker_k3 external_body
    """,
    "T4 libp2p crates": """
        shims/libp2p_core.rs:addr_bytes uninterp
        shims/libp2p_core.rs:with_p2p external_body
        shims/libp2p_swarm.rs:build external_body
        shims/libp2p_swarm.rs:default*2 external_body
        shims/libp2p_swarm.rs:external_addrs_k3 external_body
        shims/libp2p_swarm.rs:on_swarm_event*2 external_body
        shims/libp2p_swarm.rs:peer_id external_body
    """,
    "T5 own functions": """
        behaviour.rs:applied_event_k3 external_body
        behaviour.rs:bootstrap_on_low_peers external_body
        behaviour.rs:bootstrap_targets_k3 external_body
        behaviour.rs:determine_mode_from_external_addresses external_body
        behaviour.rs:entry_addrs_k3 external_body
        behaviour.rs:find_closest_local_peers external_body
        behaviour.rs:kbucket external_body
        behaviour.rs:kbuckets external_body
        bootstrap.rs:on_finish external_body
        bootstrap.rs:on_started external_body
        bootstrap.rs:poll_next_bootstrap external_body
        bootstrap.rs:reset_timers external_body
        bootstrap.rs:trigger external_body
        jobs.rs:check_ready external_body
        kbucket.rs:bucket external_body
        kbucket.rs:closest_keys external_body
        kbucket.rs:count_nodes_between external_body
        kbucket.rs:iter external_body
        kbucket.rs:range external_body
        kbucket/bucket.rs:as_pending external_body
        kbucket/bucket.rs:get_mut external_body
        kbucket/bucket.rs:position external_body
        query.rs:add_fixed external_body
        query.rs:add_iter_closest external_body
        query.rs:continue_fixed external_body
        query.rs:continue_iter_closest external_body
        query.rs:into_peerids_iter external_body
        query.rs:k_value external_body
        query.rs:merge external_body
        query.rs:peerinfos_k3 external_body
        query/peers/closest.rs:default external_body
        query/peers/closest.rs:into_result external_body
        query/peers/closest/disjoint.rs:n uninterp
        query/peers/closest/disjoint.rs:new external_body
        query/peers/closest/disjoint.rs:next_k3 external_body
        query/peers/closest/disjoint.rs:pos uninterp
        record.rs:new external_body
        shims/std_specs.rs:next_target_k3 external_body
    """,
    "T5 handler contract": """
        surface/transport.rs:axiom_encoded_after admit
        surface/transport.rs:axiom_handled_after admit
        surface/transport.rs:axiom_inbound_add_provider admit
        surface/transport.rs:axiom_inbound_find_node admit
        surface/transport.rs:axiom_inbound_get_providers admit
        surface/transport.rs:axiom_inbound_get_value admit
        surface/transport.rs:axiom_inbound_put admit
        surface/transport.rs:axiom_reply_encoded_after admit
        surface/transport.rs:decoded_at uninterp
        surface/transport.rs:encoded_at uninterp
        surface/transport.rs:reply_encoded_at uninterp
        surface/transport.rs:stream_rpc uninterp
    """,
    "T5 model constants": """
        behaviour.rs:unread_now uninterp
        surface/views.rs:anon_rank uninterp
        surface/views.rs:model_n uninterp
        surface/views.rs:model_servers uninterp
    """,
    "D application key": """
        kbucket/key.rs:app_key_bytes uninterp
        kbucket/key.rs:into_kbucket_key_k3 external_body
        kbucket/key.rs:into_vec_k3 external_body
    """,
    "D store": """
        jobs.rs:provided_owned_k3 external_body
    """,
    "no claim: type shells": """
        kbucket/key.rs:Distance external_type
        kbucket/key.rs:KeyBytes external_type
        query/peers/closest/disjoint.rs:IterOrderK3 external_type
        shims/fnv.rs:FnvHasher external_type
        shims/futures_timer.rs:Delay external_type
        shims/libp2p_core.rs:Multiaddr external_type
        shims/libp2p_core.rs:Multihash external_type
        shims/libp2p_identity.rs:PeerId external_type
        shims/libp2p_swarm.rs:ConnectionDenied external_type
        shims/libp2p_swarm.rs:ConnectionError external_type
        shims/libp2p_swarm.rs:ConnectionId external_type
        shims/libp2p_swarm.rs:DialOpts external_type
        shims/libp2p_swarm.rs:ExternalAddresses external_type
        shims/libp2p_swarm.rs:ListenAddresses external_type
        shims/libp2p_swarm.rs:ListenOpts external_type
        shims/libp2p_swarm.rs:ListenerClosed external_type
        shims/libp2p_swarm.rs:ListenerError external_type
        shims/libp2p_swarm.rs:ListenerId external_type
        shims/libp2p_swarm.rs:StreamProtocol external_type
        shims/libp2p_swarm.rs:WithPeerId external_type
        shims/sha2.rs:Array external_type
        shims/std_specs.rs:BTreeIterMutK external_type
        shims/std_specs.rs:ExBuildHasherDefault external_type
        shims/std_specs.rs:ExContext external_type
        shims/std_specs.rs:ExIoError external_type
        shims/std_specs.rs:ExWaker external_type
        shims/std_specs.rs:HashIterMutK external_type
        shims/uint.rs:U256Impl external_type
        shims/web_time.rs:ExStdInstant external_type
        shims/web_time.rs:Instant external_type
    """,
    "no claim: other": """
        protocol.rs:invalid_data_msg external_body
    """,
}


def main():
    place = {}
    for group, text in GROUPS.items():
        for key in text.split("\n"):
            key = key.strip()
            if key:
                assert key not in place, f"placed twice: {key}"
                place[key] = group
    count = collections.Counter()
    items = collections.defaultdict(list)
    seen = set()
    for line in MANIFEST.read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        name, kind = line.split()[:2]
        key = f"{name} {kind}"
        if key not in place:
            sys.exit(f"not placed: {key}")
        seen.add(key)
        m = re.search(r"\*(\d+)$", name)
        count[place[key]] += int(m.group(1)) if m else 1
        items[place[key]].append(line)
    gone = sorted(set(place) - seen)
    if gone:
        sys.exit("placed but not in the manifest: " + ", ".join(gone))
    prefix = sys.argv[1] if len(sys.argv) > 1 else None
    for group in GROUPS:
        if prefix is None:
            print(f"{count[group]:4}  {group}")
        elif group.startswith(prefix):
            for line in items[group]:
                print(f"{group} | {line[:150]}")
    if prefix is None:
        for head in ("T4", "T5", "no claim"):
            print(f"{sum(v for k, v in count.items() if k.startswith(head)):4}  {head} in all")
        print(f"{sum(count.values()):4}  total")


if __name__ == "__main__":
    main()

# libp2p-kad (the Kademlia behaviour): verification summary

What is verified, how large it is, and what it rests on: the sizes, the trusted computing base and the
external contracts of the libp2p-kad case, in one place. The other documents hold the detail and stay the
authority for it: [`coupling.md`](coupling.md) (the correspondence; §3 the message views, §6 the boundary
rows, §19 to §23 the I/O boundary), [`roadmap.md`](roadmap.md) §5 (the KG rows and their history),
[`gate.md`](gate.md) (the trusted items by KG row, generated), [`audit-surface.md`](audit-surface.md) (the
index), [`spec.md`](spec.md), [`findings.md`](findings.md) and [`fixes.md`](fixes.md).

Everything here is read from the code at `c6641b57` (2026-12-05): the trusted items from the manifest
`src/ports/kad/surface/trusted.txt` as it stands, each item read and placed; the premises from the `requires`
of the theorem and of the entry points; the sizes from the VIR dump of that tree. Earlier counts in other documents were not used. §5 says how to reproduce each.

## Sizes

| | Lines |
|---|---:|
| Specification | 850 |
| Verified implementation | 4,748 |
| Proof | 13,904 |
| Trusted code (§2, "Size in lines") | 385 |
| To audit for I/O (message readings and wrapper clauses) | 173 |

Non-blank, non-comment lines of this tree, counted by `python3 scripts/locality/paper_table.py` on the tree
of 2026-12-14. *Specification*: the non-proof lines of the specification's files; its safety proof (3,008
lines) is in no row. *Verified implementation*: the executable lines inside `verus!`, outside the unverified
functions. *Proof*: the protocol-side log instance (753) and the implementation side (13,151): every
verification line in the ported code (contracts, proof blocks, assertions, ghost variables, the records added
to the ghost log, spec and proof functions) and the port's proof modules. A line that mixes executable code
with an inline ghost argument counts as implementation.

*To audit for I/O*: what a reader checks by hand to know that the records are the real messages. It is the
message readings of §2 (T3, 160 lines; `python3 scripts/locality/message_views.py funcs.json kad`, over the
VIR dump of the tree) and, for each of the 3 registered I/O wrappers, its signature and the clauses of its
contract that say what a send or receive record gains (13 lines; `python3 scripts/locality/trust_loc.py kad
--io`, over the wrappers `scripts/io_boundary_lint.py` lists). The forms those clauses use (`sent_gains`,
`recvd_gains` and the others of `ghost_log_io.rs`) are the common library's and are read once. Not in this
figure: the top theorem, whose conclusion is the specification and whose premises are the external contracts
of §3; the instance's interface, one-line definitions that name the specification; and whether an entrance or
exit exists that no wrapper covers, which a count does not answer.

## 1. The claim and the three things under it

One theorem, `theorem_exec_kad` (`src/ports/kad/exec_bridge.rs`):

| Runs it covers | Conclusion |
|---|---|
| `c.n` behaviours, each fresh from `Behaviour::with_config`, each call one of the verified entry points, the packets a node consumes being packets some node handed out before, each consumed in time | the nodes' ghost logs have a schedule that runs every closed segment once and is a behavior of the distributed Kademlia specification (`protocol/Kademlia/dist.rs`) |

The claim is refinement. The properties themselves are theorems of the specification (`roadmap.md` §3.4): a
record's lifetime is never extended, a reported record has the query's key and came from a peer the query
asked, a reported PUT success is backed by a quorum of echoes, no `ADD_PROVIDER` leaves after
`StopProviding`. They hold of the run the theorem builds. What ties that run to the real system is what crosses
the handler boundary: the messages the behaviour hands to connection handlers and the events handlers hand
in. Safety only.

Three things lie under the theorem:

| | What it is | Who answers for it | If it is wrong |
|---|---|---|---|
| **Trusted computing base** (§2) | statements nobody checks mechanically: the tools, the library, the message readings, the contracts written for libraries and for unverified code of the crate | us | the theorem may be false on a run it claims to cover |
| **External contracts** (§3) | what the verified code needs from the swarm, the handlers, the network, the store, the application | whoever deploys the behaviour | the theorem does not apply to that run |
| **Scope** (§4) | what the theorem does not reach | nobody: it is a limit | nothing false is claimed |

## 2. The trusted computing base

| # | Item | Size | How it is checked |
|---|---|---|---|
| T1 | The tools: Verus, Z3, rustc, and the axioms of Verus's standard library | not ours | not by us |
| T2 | The common library's visible definitions (contracts, log rules, the composition and run statements) | 102 / 483 (the count of the raft-rs index) | read once, shared by the cases |
| T3 | The message readings: how a message handed to a handler, and an event a handler hands in, read as the specification's packets | 31 definitions / 160 lines | read per case; this is the bridge from real I/O to the model |
| T4 | Platform contracts: the hash and the XOR metric, the clock, std operations Verus has no contract for, functions of the other libp2p crates | 169 items | each states library behaviour; listed in the manifest |
| T5 | Code of the crate that is not verified, and what is assumed of it | 54 items of the manifest | read (below) |

The manifest has 248 lines and 258 items. T4 and T5 are 223 of them. The rest: 4 belong to external contracts
(the application's key conversions, D8, 3 items; the store's iterator, D3, 1 item), and 31 carry no claim (30
opaque type shells, and an error message nothing reads). Every item is placed by name in
`scripts/locality/trust_manifest_kad.py`, which fails when the manifest and the placement differ. In the VIR
dump the port has 440 executable functions, 121 of them with an `external_body`.

**T3.** The run theorem reads a node's I/O through two definitions and what they reach:

| Part | What is in it |
|---|---|
| sent | `pkts` (the packets of the send record) and `send_rec` (`surface/io.rs`): a message `ev` handed to `peer`'s handler is the packet `p` when `p` goes from this node to the peer's rank, `says(ev, p.body)` and `rpc_ok(ev, p)` hold; with `request_body`, `reply_body_ok`, `proto_ttl` (the record's time to live as the wire carries it) |
| received | `recv_pkt` (the packet a segment's `Close` names) and `reads` (`surface/inputs.rs`): which packet an event from `source` reads as, per kind of event; with `delivers_record`, `delivers_reply_record`, `closer_of` |
| both | the value views: `peer_rank`, `key_view`, `addrs_view`, `time_of`, `deadline_view` |

13 of the 31 are uninterpreted and are counted again where their axioms are (T4: `key_of`, `value_of`,
`rank_of`, `addr_of`, `peer_bytes`, `addr_bytes`, `ticks`, `ticks_per_sec`; T5: `stream_rpc`, `decoded_at`,
`anon_rank`).

Not in the TCB: the invariant that ties the behaviour's fields to the replay of its log (`inv`, 
`surface/couple.rs`). A wrong tie makes the proof fail or leaves a proof whose conclusion still holds.

**T4 by group.**

| Group | Items | What it says |
|---|---|---|
| the hash, the XOR metric, the byte views (KG1) | 53 | distinct byte strings are distinct keys, values, peers and addresses; a key's hashed bytes stand for it (SHA-256, taken as injective); the `U256` distance is symmetric, zero only from a key to itself, unique per target, and its integer logarithm is the bucket; the bucket walk's order follows the distance; the `PeerId` codec |
| the clock (KG3) | 24 | an `Instant` is a non-negative tick count, a second is a positive number of ticks, adding a duration moves a reading forward by its length, a timer fires when its deadline is crossed; `Duration`'s accessors |
| std and vstd gaps | 83 | `BTreeMap` and `HashMap` operations and their `iter_mut` walks, `Cow`, `Option::or`, `collect`, `SmallVec`, `Bytes`, derived `Clone` / `Eq` / `Ord` by the value view, key types as hash-table keys, a `HashSet` under `ProviderRecord`'s class-only equality, the three counters that abort instead of wrapping |
| functions of other libp2p crates | 9 | `Multiaddr::with_p2p`, the address sets' own update on a swarm event, `DialOpts`' builder, defaults |

**T5 by group.**

| Group | Size | What it is |
|---|---|---|
| functions inside `verus!` whose body is not verified | 38 items | the routing table's iterators (`closest_keys`, `iter`, `bucket`, `range`, `count_nodes_between`, a bucket's `position`, `get_mut`, `as_pending`); the query pool's constructors and the disjoint iterator's (`add_fixed`, `add_iter_closest`, `continue_*`, `new`, `into_result`, `merge`); the bootstrap status' timers and wakers (5); the `poll` arm that reports an applied candidate, `bootstrap_on_low_peers`, the bootstrap's targets (`bootstrap_targets_k3`, `next_target_k3`: KG36), `determine_mode_from_external_addresses`, `find_closest_local_peers`, `kbucket`, `kbuckets`, a job's `check_ready` |
| what is assumed of the connection handler (KG2, KG3, KG20) | 12 items | five axioms: a request event from `source` is a packet of that kind from `source` to this node, on the stream its `request_id` names (`stream_rpc`); three about time: the handler encodes a request, and a reply, no earlier than the behaviour's reading when it handed it over, and the behaviour handles an event no earlier than the handler decoded it; four uninterpreted readings these use |
| constants of the model the code does not hold | 4 items | `model_n`, `model_servers`, `anon_rank` (the publisher a record without one is read as), `unread_now` (the time of a step that reads no clock) |

The connection handler (`handler.rs`) and the wire codec (`protocol.rs`) are outside the `verus!` blocks:
everything between the behaviour and the stream is covered only by the 12 handler items above. Two places in
the `NetworkBehaviour` impl are more than a forward and are not verified: the two
`handle_established_*_connection` functions build a handler and give it the requests parked for a dial
(`preload_new_handler`). The send record already holds those requests (`park_recorded`); that the handler is
given exactly them is trusted (KG20).

If a T5 statement about the handler is wrong, the fault is in the crate's own handler or in our reading of it,
not in a host. Findings KAD-01, KAD-02, KAD-17 and KAD-18 were such places upstream; the port carries the fixes
(`fixes.md`).

**Size in lines: 385.** The bodies of the port's own unverified functions, the code that runs and that Verus
does not check, are 207 lines in 36 functions: `behaviour.rs` 77, `kbucket.rs` 38, `bootstrap.rs` 32,
`query.rs` 26, the closest-peers iterator 13, four other files 21. The external APIs particular to this case
are 178 lines in 62 items (131 statement lines, 47 lines of forwarding bodies): the hash, the XOR metric and
the byte views of the 256-bit key 135, the other libp2p crates 43. Not counted: the specifications of std
operations that every case needs (collections, time, shared cells), here 288 lines in 107 items (the std gaps
251, the clock 37), which state library behaviour and nothing about this system; and the statements of the
port's own unverified functions (signatures, `requires`, `ensures`). With everything counted, the 223 items of
T4 and T5 come to 631 statement lines and 322 body lines. The split is by item: the port's own functions are
the groups of T5. Blank lines, comment lines and lines holding only a brace are not counted; code outside the
`verus!` blocks is not in the count.

## 3. External contracts

An external contract is something the verified code cannot check and somebody else must keep. There are nine.

| # | Duty | Owed by | Formal statement |
|---|---|---|---|
| D1 | Build the behaviour with `with_config` and change it only through the verified entry points, one call at a time | host (the swarm), application | `kad_run_ok`: `kad_fresh`, `kad_call`, `timing_ok` (P1) |
| D2 | Start from an empty store that belongs to the local node, with the replication factor `K_VALUE` | application | the `requires` of `with_config`: `records_view()` and `providers_view()` empty, `owner_rank() == peer_rank(id)`, `config.kg16()` |
| D3 | A store other than `MemoryStore` behaves as a map of records and provider records | application | the contracts of `RecordStore`'s six specified methods (KG5), and that `provided()` yields the node's own provider records |
| D4 | One cluster: every node has its own rank, the same number of peers, the same server set and the same clock unit | deployment | `gid() == i`, `cfg_of() == c` in `kad_run_ok` |
| D5 | A peer that confirms the protocol on a connection this node dialed runs in server mode | peers, the handler | `event_premise`, the `ProtocolConfirmed` arm (KG27) |
| D6 | A response event answers a request this node issued to its source, for the query and the phase its token names, with the body the event carries | the handler, the swarm, peers | `event_premise`, the four `*Res` arms: `response_premise` (KG2) |
| D7 | The swarm reports `DialPeerConditionFalse` only for a condition under which it refused a dial | the swarm | `dial_premise`, `swarm_premise` (KG2) |
| D8 | The application's key type converts to the same bytes whether it is hashed or sent | application | the contracts of `into_kbucket_key_k3` and `into_vec_k3` over `app_key_bytes` (KG23) |
| D9 | The network hands a node only packets that some node handed out before and that name it as their destination, and each within the bound Δ on the receiver's clock | network, clocks | `net_ok` (P2, P3); `timely_log` in `kad_run_ok` (KG9) |

The list is complete in this sense: it was made from every premise of `theorem_exec_kad`, every `requires`
of the 21 entry points the index lists with a premise or an effect (`audit-surface.md`, "Entry points"), the
trait `RecordStore`, and the manifest items that state something about code outside the crate. Each falls under
one row, with these exceptions, which are not contracts:

- **`inv`**, required by every entry point, is the behaviour's own invariant; it holds as long as D1 does.
- **`Config::wf`** is a type invariant; the setters keep it and `Config::new` is trusted to establish it (T5).
- **Counters** (`QueryStats`, the query identifier, the bootstrap count): no duty. The port aborts where
  upstream wraps (`checked_inc_*`).

**D1. Drive.** The entry points are the application's methods (`bootstrap`, `get_closest_peers`,
`get_n_closest_peers`, `get_record`, `put_record`, `put_record_to`, `remove_record`, `start_providing`,
`stop_providing`, `get_providers`, `add_address`, `remove_address`, `remove_peer`) and the swarm's
(`poll`, `on_swarm_event`, `on_connection_handler_event`, `handle_pending_outbound_connection`). Each keeps
`inv`, lets the log only grow, and adds to the send record only what it handed out. Calls of one node do not
overlap. Functions of the API that are not verified must not be used to change the behaviour: see §4.

**D2. A fresh store.** A store that already holds records (one persisted across a restart) is outside: the
log starts empty and the store must agree with it (KG11). The replication factor must be `K_VALUE`, because
replies are cut at `K_VALUE` whatever the configuration says (KG16, finding KAD-14).

**D3. The store.** `MemoryStore` is verified against the trait's contracts, so D3 is empty for it, except for
what a std `HashSet` does under `ProviderRecord`'s class-only equality (T4). For any other store the contracts
are assumed: `get` returns the stored record, `put` stores or leaves the store unchanged, `remove` removes,
`add_provider` stores or ignores and keeps the owner's own record on success, `providers` returns each
provider once, `remove_provider` removes. `records()` and `provided()` have no contract in the trait; the
behaviour reads `provided()` through a trusted forward.

**D4. One cluster.** The specification's configuration (`n`, the servers, ticks per second, the replication
factor, the bucket size) is the same at every node, and node `i` is rank `i`. The first three are constants
the code does not hold (T5); that the deployment matches them is this duty.

**D5 and D6. Handler events.** The handler is the crate's own code, but what an event means depends on the
peer and the transport too. D5: the model's server set contains every peer that confirms the protocol on a
dialed connection. D6: for a `FindNodeRes`, `GetProvidersRes`, `GetRecordRes` or `PutRecordRes`, some packet
exists from `source` to this node that answers a request this node issued to `source` for the query and phase
the token names (`response_pkt`); the proof takes that packet. D6 holds when the handler returns the token it
was given on the stream of that request and the swarm authenticates the source. A request event needs no
premise: the five inbound axioms (T5) give its packet outright.

**D7. Dial failures.** The behaviour dials with the default condition, never `Always`; the arm upstream marks
`unreachable!` is unreachable under D7.

**D8. The application's keys.** `get_closest_peers` is generic over the key type; the key it hashes into and
the bytes it sends come from two conversions the code does not relate.

**D9. The network.** A packet a call consumed was recorded as sent by a call, of some node, that had
returned before the consuming call began, and names the consumer as its destination. Loss, duplication and
reordering are allowed. What a node consumed is read off its log; `recv_ok` in `inv` ties each such packet to
an event the handler handed in, so the duty is about events really received. The time bound is part of the
theorem's premise for every run, not only for the lifetime theorem: `timely_log` asks that each packet be
consumed within Δ of its sending, measured on the receiver's clock against the sender's. A run with a later
packet is not covered.

**Which duty the theorem needs.** All nine: there is one theorem. D3 is empty with `MemoryStore`; D8 matters
only for an application key type of its own (for `PeerId` and `record::Key` the conversions are pinned by T4's
axioms).

## 4. Scope

Not assumptions: places the theorem does not reach.

- One behaviour per node with the configuration fixed at construction; server mode. `set_mode` and the node's
  own mode are not verified.
- The API outside the verified entry points (KG34): `Behaviour::new`, `store_mut` (direct access to the store,
  past the log), `iter_queries_mut` and `query_mut` (an application's `finish()` on a query), `set_mode`,
  `get_closest_local_peers`, `protocol_names`, the read-only query accessors. 24 functions inside `verus!` are
  marked `#[verifier::external]`: these and iterator accessors.
- The connection handler, the streams and the codec, except the record's time-to-live conversion (T5).
- A store persisted across restarts; restarts of a node.
- Clock skew beyond what `timely_log` bounds.
- The application's events are bound to the log's outputs (`event_ok`), but that corollary is not part of the
  theorem stated here.
- No liveness: nothing says a query ends or a record is found.

## 5. Where the numbers come from

The line counts of §2 ("Size in lines"): `python3 scripts/locality/trust_loc.py kad --own -v` for the port's
own unverified bodies, `python3 scripts/locality/trust_loc.py kad --groups` for the statement and body lines;
both read the source, with the manifest lint's detection of trusted items.

T3, the message readings: `python3 scripts/locality/message_views.py funcs.json kad -v` lists the definitions
and their lines; the roots and the files it stays in are in the script. `funcs.json` is
`scripts/locality/parse_vir.py` on a VIR log of the tree.

Generated:

- T4, T5 and the split of the manifest's 258 items: `scripts/locality/trust_manifest_kad.py`. Each item of the
  manifest as it stands on this tree was read and placed by name; the script holds the placement and checks it
  against the manifest.
- The entry points and their premises: `docs/ghost-log/libp2p/audit-surface.md`. Its root is
  `theorem_compose`, not the run theorem; the entry-point table does not depend on the root.

Computed for this document, not part of a checked-in tool:

- T3: the spec functions under `src/ports/kad/` reachable in the VIR dump from `pkts`, `send_rec`, `send_pkt`,
  `reads` (`surface/inputs.rs`) and `recv_pkt`.
- 440 / 121: the executable functions of the port in the VIR dump, and those with an `external_body`.
- T2 is the raft-rs index's count of the library.

From reading, not from a tool: the nine duties and their sources, T5's descriptions, the scope.

Not done: the bodies of the 38 unverified functions were not compared with their contracts one by one.

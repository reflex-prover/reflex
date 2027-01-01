# Host contract and proof chain

[`theorem_exec_pqsee`](../../../src/ports/pqsee/exec_bridge.rs) takes a
tracked [execution](../../../src/ports/pqsee/trace.rs), the capture source's
run, and the observer's call start and end times. The execution type is
constructed by `start_tcp`, `start_tls`, `start_quic`, `start_dns`, `start_flow`
or `start_ike` (see [the flow and DNS components](flow.md) and [the IKE component](ike.md)). Only their matching
`run_*` calls can append a boundary, after checking the previous point
and calling the verified entry. A private `GHist` retains the points and
its type invariant proves `chain_ok`. The theorem obtains StateMatch, log
certification and IOMatch from those facts.

| Premise | Provider and meaning |
|---|---|
| `source` | The capture host supplies a contract node. It may originate any input without assuming valid TCP or QUIC peers. Its final log is certified from Host, its calls grow its histories and bind sends and receipts, and its calls serialize. |
| Time arrays and `timing_ok` | The observer host supplies one interval per call, in order without overlap. No shared mutable access, resets or crash within an epoch. |
| `net_ok` | The delivery environment supplies a matching earlier returned send to the right destination for every receipt. Capture handoff may reorder, delay or duplicate fragments. Dispatch callbacks are observation points, not a host response delivered to the same call. |
| Constructor and single-call gates | The integration chooses the epoch and sequence origin, uses the [documented bounds](port-audit.md), supplies a fresh QUIC output vector and retires TLS after a stop or I/O failure. Retry requires a fresh sink. No call assumes a well-behaved retransmission. |
| Standard library | Rust/vstd contracts, available memory and the four [trusted standard operations](port-audit.md). Iterators return the actual extremal key and the predecessor length. Drain removes exactly the selected prefix. |
| TLS body host | The host trait supplies arbitrary body and violation outcomes with exclusive access to the declared flags and no access to the buffers. Neither logging success nor validity of a body is presumed. |

The top theorem applies `theorem_exec_run` and `theorem_compose` to the
source and one observer. It derives a schedule running all observer
segments. The final distributed state equals the view at the last real
boundary. Every local action, ordered batch and receipt is bound to its
label. The local and distributed traces satisfy the Phase 2 properties
between every ordered pair of positions. Each instantiation concerns one
stream component, with no claim about the pipeline connecting components.

The theorem is conditional on the contracts above. It covers the audited
port. The separate source comparison provides evidence for the transfer to
PQSee. In particular it does not verify that the full application supplies
these premises or that an actual captured byte came from an authenticated peer.

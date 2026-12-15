# StateMatch

[Journal and views](../../../src/ports/pqsee/coupling.rs) hold one
`Tracked<GLog<P>>` beside an observer. The constructor alone installs the
handle. Each invariant equates a concrete view to replay from its own
initial state and requires a certified, closed and routed history.

| Spec field | Representation at a call boundary |
|---|---|
| TCP pos, seq, lost | next, next_seq and lost |
| TCP observed | The history retains all observed ranges. Pending entries must be among them. Pending bytes equal the sum of block lengths and cannot exceed the budget. Size is a statistic and has no bearing on delivery. |
| TLS a and b | The two actual handshake buffers in responder, originator order |
| TLS active, at, waiting | No outstanding dispatch or cursor at return. Inside a call the active side and cursor identify the complete prefix already dispatched. |
| TLS halted | Stop or terminal I/O failure in the history. The concrete stopped flag implies halt. A propagated I/O error also ends the epoch. The flipped flag affects event metadata only. |
| CRYPTO seen | Every known offset beyond the consumed prefix is represented by exactly one disjoint pending block. Every block byte agrees with the map. |
| CRYPTO prefix | Its length equals delivered. Its first four available bytes are the header. The format predicate fixes length, forwarded and finished, including oversize rejection. Consumed bytes can be discarded because replay retains their values. |

The three `new` constructors establish these invariants. One call owns
its state at a time. There is no interleaving within a segment, no ticket
and no durable prefix. A replacement component starts from an empty log.

## Actual I/O

Each direction has an independently appended host `GHist` and the library's
`IoRec` crossing record. At every stable boundary the two must equal the
log projection, including order, multiplicity and payload. The log itself
never supplies the bytes for a crossing. `receive_input` runs on the
argument bytes before private work. `release_output` needs the exact last
send of a closed segment and the entire host prefix plus that one send.
An earlier occurrence of the same message cannot pay for a new crossing.

TCP hands out a batch, QUIC the lent vector and result together, including
an empty batch or an error. The private core methods have case visibility.
TLS hands out a type and body through `dispatch` before calling the host,
then a terminal status through `finish_call` on each exit. Body handlers,
violation reporting and event side effects stay outside. The port has no
socket, disk, durable state or recovery. All these components are passive.

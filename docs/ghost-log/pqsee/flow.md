# The flow and DNS components

Added for PQSee 1.0.0. The TCP, TLS and QUIC components check one stream at a
time. These two check what happens around the streams: which connection a packet
belongs to, and where a DNS stream starts if its SYN was not captured.

## What is proved

**Flow** ([port](../../../src/ports/pqsee/capture/flow.rs)): all packets between
one pair of ports, in any order, with any flags and numbers. The proof gives each
connection its own number.

- Connections open one at a time with increasing numbers. Each one ends at most
  once, and no parser gets a byte for a connection after its end (`track`,
  `ended_once`).
- Each byte that the parser of a connection has was observed in that connection,
  at its own place in the stream (`half_ok`). Bytes held for an old connection
  never reach the next one.
- A SYN after the end opens a new connection. A SYN that repeats the first number
  of its side does not. Another SYN joins a connection only if its side is new and
  no parser has bytes of the connection (`may_replace`).
- Whether a side is read from its start does not change after its first packet
  (`half_keeps`). The DNS component needs this.

**DNS** ([port](../../../src/ports/pqsee/entries.rs), `DnsPort::deliver`): the
bytes of both sides, split and interleaved in any way.

- The parser has all bytes of a side from the first captured one, or none
  (`dns_due`). What it has depends on the bytes, not on how packets split them.
- A skipped side stays skipped, and a step on one side leaves the other as it was
  (`dns_step`, `dns_keeps`).

## Code

`connection.rs` and `dnsside.rs` are PQSee's files, unchanged apart from the first
line, the crate feature attribute. `flow.rs` follows `Table::packet`,
`remove` and `Conn`. The differences:

| PQSee | Port |
|---|---|
| A table of connections by address and port, with timers | One pair of ports. The caller says when a connection is removed (`expire`). |
| Calls to the TLS, SSH and DNS parsers and the protocol detection | A list of events: `Open`, `Data`, `End` |
| Server ports, the time since the last packet, whether a parser still reads, the budget of all connections | Inputs that the caller chooses freely, so the proof holds for any choice |
| `conn.facts.observe(..)` | The same call in a wrapper that writes its contract out for both sides |
| One function | Split into `payload`, `settle` and `Conn::packet` for the solver |

What each parser does with its bytes, the protocol detection that starts it, the
table itself (`bounded.rs` has its own Verus proofs) and the clocks stay outside.

## What the caller must ensure

`DnsPort::deliver` needs the same `known` for all bytes of a side. PQSee passes
`Connection::from_start`, and the flow component proves that it stays the same.
Stream offsets stay below 2^63 - 2^33, and a packet has less than 2^31 bytes.

## Comparison with the source

`scripts/pqsee/flow_compare.py` compiles PQSee's own `tcp.rs` with its
`bounded.rs`, `connection.rs` and `dnsside.rs`. Parsers that record their input
take the place of the real ones. After each packet it compares the connections, the facts of both
sides, the streams with their held segments, the bytes for the parsers, and the
bytes for the DNS parser. All 4,541 flows with 123,763 packets matched.

## The audit's two entries under "trusted: port"

`deliver` and `step` of `dnsside.rs` take a proof-only argument. For such a
function Verus makes a second one without it, for callers outside the proof. That
one has no contract, so nothing can depend on it. The verified functions are the
ones that the proofs call. Three broken variants of `dnsside.rs` show that their
bodies are checked.

## Correction: 32-bit processors

Earlier runs removed the assumption that `usize` has 64 bits from two files of
other cases, and left it in `scripts/pqsee/check.sh`. They did not test 32-bit
processors. With 32 bits, two obligations of `Endpoint::accept` failed. The port now
limits a packet to 2^31 - 1 bytes, which Rust guarantees for a slice there, and
proves that held segments lie past the delivered bytes, so that the cast
`(self.next - at) as usize` loses nothing. `PQSEE_USIZE=4 scripts/pqsee/check.sh` runs
the case for 32 bits; the compiler then stops after the verification,
because the host has 64.

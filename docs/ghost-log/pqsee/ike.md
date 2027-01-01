# The IKE component

Added for PQSee 1.1.0, which reads IKEv2, the key exchange of IPsec VPNs. This
component takes the first messages of one negotiation, as the parser gives them,
and decides when a record is written and what it holds.

## What is proved

[Port](../../../src/ports/pqsee/capture/ike.rs), for messages in any order, repeated, cut
off or missing, and with the end of the wait at any time:

- There is at most one record (`ike_ok`).
- The record holds the first response that accepted, or the copy of it of which the capture
  has most (`accepted`), with all its fields. Another response never takes its place.
- The request in it is the one that the response answers (`answered`): of the last eight different
  requests before the record (`held`), the last one with a key for the method that the response
  takes, or else the last one without a key. A later copy of an earlier request does not count as a new one.
  The request was observed, and it has no key for another method (`belongs`).
- If each request was refused, the record has the offers of the last one and nothing else of it.
- A response waits until it and the request that it answers are both
  whole, or until the wait ends. Only a better copy replaces it, and it is not lost.
- After the end of the wait, an accepted negotiation has its record and a refused one has none (`finished`).

## Code

`negotiation.rs` is PQSee's file, unchanged. `ike.rs` follows `Request::{ask, answered,
ready, on, log}` and the part of `IkeTable::datagram` after the parser. The differences:

| PQSee | Port |
|---|---|
| A table of negotiations by address, port and SPI, with timers | One negotiation. The caller says when the wait ends (`end`). |
| A message with the fields of the log | The fields that decide. `others` stands for the other algorithms that `Message::copy_of` compares, and `data` for the rest. |
| A line of JSON | The two requests and the response that the line is made from |
| The time of the response, kept next to it | Left out |

The layout of the messages (`ikewire.rs`) is verified in PQSee itself, with Verus
alone. What the numbers in a message mean, the table (`bounded.rs` has its own Verus
proofs), the clock and the text of the log stay outside.

A negotiation that PQSee has forgotten, a minute after its last message, starts anew.
A response that is sent again after that gives a second record. The proof is about
the time between.

## Comparison with the source

`scripts/pqsee/ike_compare.py` compiles PQSee's own `ike.rs` with its `ikewire.rs`,
`negotiation.rs` and `bounded.rs`, and gives it bytes. The port gets the same messages
as fields. Each message has its own number, so that a record shows which messages it is
from. Some negotiations have more than eight different requests. Messages are cut off at any byte, and copies of one message have the same content
and another number. The clock decides when a wait ends or a negotiation is forgotten. All 200,000
negotiations with 1,188,622 messages matched, with 90,776 records.

## Audited entry points

`datagram` and `end` are in the list of `scripts/locality/step_contracts.py`. A new entry
point that is missing there is not checked, and the script does not say so. The lists of
steps with input and output now also have `deliver`, `packet` and `expire` of the
DNS and flow components, which pass.

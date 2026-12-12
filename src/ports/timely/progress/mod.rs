//! Port of timely-dataflow `timely/src/progress/mod.rs` (pinned: third_party/timely.lock).
//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and
//! dropping external derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md. Measure against the original with
//! scripts/port_diff_timely.sh.

//! Progress tracking mechanisms to support notification in timely dataflow

use crate::ports::timely::shims::columnar::Columnar;
use crate::ports::timely::shims::serde::{Deserialize, Serialize};
pub use self::operate::Operate;
pub use self::subgraph::{Subgraph, SubgraphBuilder};
pub use self::timestamp::{Timestamp, PathSummary};
pub use self::change_batch::ChangeBatch;
pub use self::frontier::Antichain;
pub use self::stamp::Stamp;

pub mod change_batch;
pub mod stamp;
pub mod frontier;
pub mod timestamp;
pub mod operate;
pub mod broadcast;
pub mod reachability;
pub mod subgraph;

use vstd::prelude::*;

// [port, D2] The location types and their conversions are inside `verus!`
// (the verified modules index by them).
verus! {

/// A timely dataflow location.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
#[verifier::external_derive(PartialEq)] // the derived impls stay trusted against their hand-written specs (Verus 0.2026.12 verifies derives)
#[verifier::external_derive(PartialOrd)]
#[verifier::external_derive(Ord)]
pub struct Location {
    /// A scope-local operator identifier.
    pub node: usize,
    /// An operator port identifier.
    pub port: Port,
}

impl Location {
    /// Creates a new target location (operator input or scope output).
    pub fn new_target(node: usize, port: usize) -> (r: Location)
        ensures r == (Location { node, port: Port::Target(port) }),
    {
        Location { node, port: Port::Target(port) }
    }
    /// Creates a new source location (operator output or scope input).
    pub fn new_source(node: usize, port: usize) -> (r: Location)
        ensures r == (Location { node, port: Port::Source(port) }),
    {
        Location { node, port: Port::Source(port) }
    }
    /// If the location is a target.
    pub fn is_target(&self) -> bool { matches!(self.port, Port::Target(_)) }
    /// If the location is a source.
    pub fn is_source(&self) -> bool { matches!(self.port, Port::Source(_)) }
}

// [port, D2] vstd's `From` contract asks for the conversion's specification.
impl vstd::std_specs::convert::FromSpecImpl<Target> for Location {
    open spec fn obeys_from_spec() -> bool { true }
    open spec fn from_spec(target: Target) -> Self {
        Location { node: target.node, port: Port::Target(target.port) }
    }
}

impl vstd::std_specs::convert::FromSpecImpl<Source> for Location {
    open spec fn obeys_from_spec() -> bool { true }
    open spec fn from_spec(source: Source) -> Self {
        Location { node: source.node, port: Port::Source(source.port) }
    }
}

impl From<Target> for Location {
    fn from(target: Target) -> Self {
        Location {
            node: target.node,
            port: Port::Target(target.port),
        }
    }
}

impl From<Source> for Location {
    fn from(source: Source) -> Self {
        Location {
            node: source.node,
            port: Port::Source(source.port),
        }
    }
}

/// An operator port.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
#[verifier::external_derive(PartialEq)] // the derived impls stay trusted against their hand-written specs (Verus 0.2026.12 verifies derives)
#[verifier::external_derive(PartialOrd)]
#[verifier::external_derive(Ord)]
pub enum Port {
    /// An operator input.
    Target(usize),
    /// An operator output.
    Source(usize),
}

// [D3, G9] The derived `PartialEq` / `PartialOrd` / `Ord` of `Location` and `Port` are not
// analysed by Verus; their specs are stated: fieldwise equality, the lexicographic order
// (`node`, then `port`; a `Target` before a `Source`, then the index), which is what `derive`
// generates. Trusted; the pointstamp batches' keys `(Location, T)` get their laws from these
// (`alpha::lemma_key_laws_location`).
#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::PartialEqSpecImpl for Port {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { *self == *other }
}

/// The lexicographic order of `Port` (one spec fn, so `partial_cmp_spec` and `cmp_spec` are not a cycle).
pub open spec fn port_cmp_spec(a: Port, b: Port) -> core::cmp::Ordering {
    match (a, b) {
        (Port::Target(x), Port::Target(y)) => vstd::std_specs::cmp::OrdSpec::cmp_spec(&x, &y),
        (Port::Target(_), Port::Source(_)) => core::cmp::Ordering::Less,
        (Port::Source(_), Port::Target(_)) => core::cmp::Ordering::Greater,
        (Port::Source(x), Port::Source(y)) => vstd::std_specs::cmp::OrdSpec::cmp_spec(&x, &y),
    }
}

/// The lexicographic order of `Location`.
pub open spec fn location_cmp_spec(a: Location, b: Location) -> core::cmp::Ordering {
    match vstd::std_specs::cmp::OrdSpec::cmp_spec(&a.node, &b.node) {
        core::cmp::Ordering::Equal => port_cmp_spec(a.port, b.port),
        o => o,
    }
}

#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::PartialOrdSpecImpl for Port {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(port_cmp_spec(*self, *other))
    }
}

#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::OrdSpecImpl for Port {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Self) -> core::cmp::Ordering { port_cmp_spec(*self, *other) }
}

// [D3, G9] The derived `PartialEq` / `PartialOrd` / `Ord` of `Source` and `Target`: fieldwise
// equality, the lexicographic order (`node`, then `port`). The pointstamp batches of the tracker
// are keyed by them.
pub open spec fn port_pair_cmp_spec(a: (usize, usize), b: (usize, usize)) -> core::cmp::Ordering {
    match vstd::std_specs::cmp::OrdSpec::cmp_spec(&a.0, &b.0) {
        core::cmp::Ordering::Equal => vstd::std_specs::cmp::OrdSpec::cmp_spec(&a.1, &b.1),
        o => o,
    }
}

#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::PartialEqSpecImpl for Source {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { *self == *other }
}
#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::PartialOrdSpecImpl for Source {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<core::cmp::Ordering> { Some(port_pair_cmp_spec((self.node, self.port), (other.node, other.port))) }
}
#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::OrdSpecImpl for Source {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Self) -> core::cmp::Ordering { port_pair_cmp_spec((self.node, self.port), (other.node, other.port)) }
}
#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::PartialEqSpecImpl for Target {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { *self == *other }
}
#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::PartialOrdSpecImpl for Target {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<core::cmp::Ordering> { Some(port_pair_cmp_spec((self.node, self.port), (other.node, other.port))) }
}
#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::OrdSpecImpl for Target {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Self) -> core::cmp::Ordering { port_pair_cmp_spec((self.node, self.port), (other.node, other.port)) }
}

#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::PartialEqSpecImpl for Location {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { *self == *other }
}

#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::PartialOrdSpecImpl for Location {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(location_cmp_spec(*self, *other))
    }
}

#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::OrdSpecImpl for Location {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Self) -> core::cmp::Ordering { location_cmp_spec(*self, *other) }
}

/// Names a source of a data stream.
///
/// A source of data is either a child output, or an input from a parent.
/// Conventionally, `index` zero is used for parent input.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
#[verifier::external_derive(PartialEq)] // the derived impls stay trusted against their hand-written specs (Verus 0.2026.12 verifies derives)
#[verifier::external_derive(PartialOrd)]
#[verifier::external_derive(Ord)]
pub struct Source {
    /// Index of the source operator.
    pub node: usize,
    /// Number of the output port from the operator.
    pub port: usize,
}

impl Source {
    /// Creates a new source from node and port identifiers.
    pub fn new(node: usize, port: usize) -> (r: Self)
        ensures r.node == node, r.port == port,
    {
        Self { node, port }
    }
}

/// Names a target of a data stream.
///
/// A target of data is either a child input, or an output to a parent.
/// Conventionally, `index` zero is used for parent output.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Debug)]
#[verifier::external_derive(PartialEq)] // the derived impls stay trusted against their hand-written specs (Verus 0.2026.12 verifies derives)
#[verifier::external_derive(PartialOrd)]
#[verifier::external_derive(Ord)]
pub struct Target {
    /// Index of the target operator.
    pub node: usize,
    /// Number of the input port to the operator.
    pub port: usize,
}

impl Target {
    /// Creates a new target from node and port identifiers.
    pub fn new(node: usize, port: usize) -> (r: Self)
        ensures r.node == node, r.port == port,
    {
        Self { node, port }
    }
}

} // verus!

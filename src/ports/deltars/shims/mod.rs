//! [DL1] External crates of the ported files, as shims with the surface those files use (T1). Each item cites the
//! crate it stands for. Types the port only moves around are opaque (`external_body`); the functions on them are
//! trusted and listed in port-audit.md §4. In a build of delta-rs with the ported files, these paths are the real
//! crates again.
use vstd::prelude::*;

pub mod delta_kernel;
pub mod object_store;
pub mod glue;

/// `Box<dyn std::error::Error + Send + Sync + 'static>`: Verus rejects a `dyn` with more than one trait, so the
/// error sources of the ported enums are this newtype (DT1, port-audit.md §2).
pub struct DynError(pub Box<dyn std::error::Error + Send + Sync + 'static>);

impl DynError {
    /// `Box::new(err)` coerced to the boxed error (T11: the coercion has no Verus form).
    pub fn new<E: std::error::Error + Send + Sync + 'static>(err: E) -> DynError {
        DynError(Box::new(err))
    }
}

impl std::fmt::Debug for DynError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.0, f)
    }
}

impl std::fmt::Display for DynError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(&self.0, f)
    }
}

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDynError(DynError);

/// `std::error::Error`, declared to the verifier (the bound of `DynError::new`). No contract. Verus 0.2026.12 rejects
/// a bound on a trait it has not been told of (a warning before).
#[verifier::external_trait_specification]
pub trait ExError: core::fmt::Debug + core::fmt::Display {
    type ExternalTraitSpecificationFor: core::error::Error;
}

pub assume_specification<E: std::error::Error + Send + Sync + 'static>[ DynError::new::<E> ](err: E) -> DynError;

/// `String` obeys vstd's hash-table key model: hashing is deterministic and `==` and `clone` are by content. The
/// same trusted axiom as raft-rs's `axiom_vec_u8_obeys_key_model` (T7, port-audit.md §4).
pub broadcast proof fn axiom_string_obeys_key_model()
    ensures
        #[trigger] vstd::std_specs::hash::obeys_key_model::<String>(),
{
    admit();
}

/// A `String` is its characters: two with the same view are equal. vstd leaves `String`'s view uninterpreted and
/// states this of no string; the key model above already takes `==` on a `String` to be by content (trusted,
/// port-audit.md §4).
pub proof fn axiom_string_view_injective(a: String, b: String)
    requires
        a@ == b@,
    ensures
        a == b,
{
    admit();
}

} // verus!

/// tracing: the macros the ported files call compile to nothing (T1); `Span` records nothing.
pub mod tracing {
    use vstd::prelude::*;

    macro_rules! trace { ($($arg:tt)*) => {} }
    macro_rules! debug { ($($arg:tt)*) => {} }
    macro_rules! info { ($($arg:tt)*) => {} }
    macro_rules! warn_ { ($($arg:tt)*) => {} }
    macro_rules! error { ($($arg:tt)*) => {} }
    macro_rules! info_span { ($($arg:tt)*) => { $crate::ports::deltars::shims::tracing::Span::none() } }
    pub(crate) use {debug, error, info, info_span, trace};
    pub(crate) use warn_ as warn; // `warn` itself is ambiguous with the builtin attribute

    pub mod log {
        pub(crate) use super::{debug, error, info, trace, warn};
    }

    pub mod field {
        pub struct Empty;
    }

    verus! {

    pub struct Span;

    impl Span {
        pub fn none() -> Span {
            Span
        }

        pub fn current() -> Span {
            Span
        }

        pub fn record<V>(&self, field: &str, value: V) {
        }
    }

    } // verus!
}

/// serde_json: `Value` and `Error` are opaque to the port (commit metadata, operation parameters).
pub mod serde_json {
    use vstd::prelude::*;

    pub mod error {
        use vstd::prelude::*;

        #[derive(Debug)]
        pub struct Error(pub String);

        verus! {

        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExError(Error);

        } // verus!
    }

    #[derive(Debug, Clone)]
    pub struct Value(());

    verus! {

    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExValue(Value);

    } // verus!
}

/// bytes: `Bytes` is opaque to the port (the encoded commit).
pub mod bytes {
    use vstd::prelude::*;

    #[derive(Debug, Clone)]
    pub struct Bytes(pub Vec<u8>);

    verus! {

    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExBytes(Bytes);

    pub assume_specification[ <Bytes as Clone>::clone ](b: &Bytes) -> (r: Bytes)
        ensures
            r == *b;

    } // verus!
}

/// datafusion: an expression is opaque; its evaluation over files is a trusted function of `delta_datafusion`.
pub mod datafusion {
    pub mod logical_expr {
        use vstd::prelude::*;

        #[derive(Debug, Clone)]
        pub struct Expr(());

        verus! {

        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExExpr(Expr);

        pub assume_specification[ <Expr as Clone>::clone ](e: &Expr) -> (r: Expr)
            ensures
                r == *e;

        } // verus!
    }

    pub mod prelude {
        use vstd::prelude::*;

        pub struct SessionContext(());

        pub struct SessionState(());

        verus! {

        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExSessionContext(SessionContext);

        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExSessionState(SessionState);

        } // verus!

        impl SessionContext {
            pub fn new() -> Self {
                SessionContext(())
            }

            pub fn state(&self) -> SessionState {
                SessionState(())
            }
        }

        verus! {

        pub assume_specification[ SessionContext::new ]() -> SessionContext;

        pub assume_specification[ SessionContext::state ](c: &SessionContext) -> SessionState;

        } // verus!
    }
}

/// itertools: `Either`, as itertools defines it.
pub mod itertools {
    use vstd::prelude::*;

    verus! {

    pub enum Either<L, R> {
        Left(L),
        Right(R),
    }

    } // verus!
}

/// cfg-if 1.0: the `cfg_if!` macro (its `if #[cfg(..)] { .. } else { .. }` form), as the crate defines it.
pub mod cfg_if {
    macro_rules! cfg_if {
        (if #[cfg($meta:meta)] { $($tokens:tt)* } else { $($tokens2:tt)* }) => {
            #[cfg($meta)]
            $crate::ports::deltars::shims::cfg_if::identity! { $($tokens)* }
            #[cfg(not($meta))]
            $crate::ports::deltars::shims::cfg_if::identity! { $($tokens2)* }
        };
    }
    macro_rules! identity { ($($tokens:tt)*) => { $($tokens)* }; }
    pub(crate) use {cfg_if, identity};
}

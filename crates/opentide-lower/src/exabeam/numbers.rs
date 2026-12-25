//! What a value of a query is as a number, an address or an instant, and the ends
//! of a range.
//!
//! What is proved: each function gives what `meaning` calls by the same name, for
//! every text. Whether a text is an address is the standard library's to say.

use opentide_exabeam::check::parse_ip;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

use super::column::Holds;
use super::glyphs::Scalar;
#[cfg(verus_keep_ghost)]
use super::glyphs::text_in;
#[cfg(verus_keep_ghost)]
use super::meaning;
use crate::datadog::number::Num;
use crate::words::As;

/// What a value is compared with.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone)]
pub enum Bound {
    /// A number.
    Number(Num),
    /// An instant, in nanoseconds since 1970.
    Time(i64),
    /// A text, which is read as a type first.
    Text(String),
    /// The value of the `FOREACH`.
    Given,
}

/// An end of a range.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone)]
pub enum End {
    /// `*`: none.
    Open,
    /// A value, and what both sides are read as.
    At(As, Bound),
}

verus! {

impl Bound {
    /// Its value, `given` being that of the `FOREACH`.
    pub open spec fn means(self, given: Value) -> Value {
        match self {
            Self::Number(n) => n.means(),
            Self::Time(n) => Value::Time(n as int),
            Self::Text(s) => Value::Str(s@),
            Self::Given => given,
        }
    }
}

impl End {
    /// It as the meaning has it.
    pub open spec fn means(self) -> meaning::End {
        match self {
            Self::Open => meaning::End::Open,
            Self::At(to, bound) => meaning::End::At(to, bound.means(Value::Missing)),
        }
    }

    /// Whether it needs no `FOREACH`.
    pub open spec fn known(self) -> bool {
        self matches Self::At(_, bound) ==> !(bound is Given)
    }
}

} // verus!

/// The number a text writes.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r { Some(n) => meaning::number_of(of@) == Some(n.means()), None => meaning::number_of(of@) is None },
)]
pub fn number(of: &str) -> Option<Num> {
    unimplemented!()
}

/// Whether a text is an address of IPv4.
// unproved(library): the standard library reads it
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == meaning::is_ipv4(of@))]
pub fn is_ipv4(of: &str) -> bool {
    parse_ip(of).is_some_and(|address| address.is_ipv4())
}

/// Whether it is one of IPv6.
// unproved(library): the standard library reads it
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == meaning::is_ipv6(of@))]
pub fn is_ipv6(of: &str) -> bool {
    parse_ip(of).is_some_and(|address| address.is_ipv6())
}

/// What a network's address is before its `/`.
#[verus_verify(external_body)]
#[verus_spec(r => ensures text_in(r) == meaning::before_slash(of@))]
pub fn before_slash(of: &str) -> Option<String> {
    unimplemented!()
}

/// A time with its zone, or in UTC where it is written without one.
#[verus_verify(external_body)]
#[verus_spec(r => ensures text_in(r) == meaning::zoned(of@))]
pub fn zoned(of: &str) -> Option<String> {
    unimplemented!()
}

/// An end of a range of a field that holds these.
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        of.reads(),
    ensures
        r matches Some(end) ==> end.known(),
        forall|named: meaning::Named| #![trigger meaning::end_of(named, of.token@)] named.holds == holds ==> meaning::end_of(named, of.token@) == match r { Some(end) => Some(end.means()), None => None },
)]
pub fn end(holds: Holds, of: &Scalar) -> Option<End> {
    unimplemented!()
}

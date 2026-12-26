//! The values a module holds: constants, and what options of it are set to.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::value as formal;

/// A value.
///
/// One that an evaluation makes nests at most
/// [`MOST_NESTED`](crate::MOST_NESTED) levels. One made in Rust must not nest
/// deeper either: [`stand`](crate::stand()), [`same_key`](crate::same_key), the
/// functions on values and dropping it call themselves once a level and have no
/// limit of their own, so a deeper one can use up the stack.
#[verus_verify]
#[derive(Debug)]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub enum Value {
    /// No value.
    Missing,
    /// `true` or `false`.
    Bool(bool),
    /// A whole number.
    Int(i64),
    /// A double, as its bits.
    Real(u64),
    /// A text.
    Str(String),
    /// Nanoseconds since the epoch, in UTC.
    Time(i64),
    /// Nanoseconds.
    Duration(i64),
    /// An address: whether it is IPv6, and its number.
    Ip(bool, u128),
    /// Several values.
    List(Vec<Value>),
    /// Names to values, in ascending order of the names, each once.
    Map(Vec<(String, Value)>),
}

verus! {

/// What it is to the definition.
pub open spec fn value_of(of: Value) -> formal::Value
    decreases of,
{
    match of {
        Value::Missing => formal::Value::Missing,
        Value::Bool(b) => formal::Value::Bool(b),
        Value::Int(n) => formal::Value::Int(n as int),
        Value::Real(bits) => formal::Value::Real(bits),
        Value::Str(s) => formal::Value::Str(s@),
        Value::Time(n) => formal::Value::Time(n as int),
        Value::Duration(n) => formal::Value::Duration(n as int),
        Value::Ip(six, n) => formal::Value::Ip(six, n as nat),
        Value::List(all) => formal::Value::List(values_of(all)),
        Value::Map(all) => formal::Value::Map(record_of(all)),
    }
}

/// Some values, each as the definition has it.
pub open spec fn values_of(of: Vec<Value>) -> Seq<formal::Value>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                value_of(of@[i])
            } else {
                arbitrary()
            },
    )
}

/// Some values with their names, likewise.
pub open spec fn record_of(of: Vec<(String, Value)>) -> formal::Record
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                (of@[i].0@, value_of(of@[i].1))
            } else {
                arbitrary()
            },
    )
}

} // verus!

//! What the expressions of `eval` and `where` mean.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::plain;
#[cfg(verus_keep_ghost)]
use super::super::table::Column;
#[cfg(verus_keep_ghost)]
use super::{Layout, On, plain as as_splunk_has};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::read_number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

verus! {

// ---- A value and its type
/// The type a value has within one expression. Once it is stored, a value is its text.
pub ghost enum Ty {
    /// What a field holds: a number where its text reads as one, and it keeps its text.
    Field,
    /// A number that is written or computed.
    Num,
    /// A text that is written or made: never a number, also where it reads as one.
    Str,
    /// A condition's.
    Bool,
}

/// A value with its type. Of a list the type is that of each value. Nothing is
/// `Value::Missing`.
pub ghost struct Made {
    /// The value.
    pub v: Value,
    /// Its type.
    pub ty: Ty,
}

/// The number a value is where a number is asked for; none for a text that is written
/// or made (Splunk: `abs("5")` is refused), for a condition, for a list and for
/// nothing. A field's text is one as `isnum` says: `+4`, `.5`, `5.` and `1e1` are,
/// ` 7`, `0x1F`, `inf` and `nan` are not. A time is its seconds.
pub open spec fn as_number(of: Made) -> Option<Value> {
    if of.ty is Str || of.ty is Bool {
        None
    } else {
        number(as_splunk_has(of.v))
    }
}

/// The text a value is where a text is asked for: none for a condition, for a list and
/// for nothing. Splunk: `007 . ""` is 7, `_time . ""` is 1767225600.
pub open spec fn as_text_of(of: Made) -> Option<Text> {
    if of.ty is Bool {
        None
    } else {
        as_text(as_splunk_has(of.v))
    }
}

// ---- What is written
/// The text that is written as `"a text"`.
pub(in crate::spl) open spec fn written_text(of: plain::Expr) -> Option<Text> {
    match of.says {
        plain::Says::Text(text) => Some(text@),
        _ => None,
    }
}

/// The whole number that is written as `5`: no point and no power.
pub(in crate::spl) open spec fn digits_written(of: plain::Expr) -> Option<int> {
    match of.says {
        plain::Says::Number(text) => match read_number(text@) {
            Some(Value::Int(n)) => Some(n),
            _ => None,
        },
        _ => None,
    }
}

/// The whole number that is written as `5`, `-5` or `(5)`.
pub(in crate::spl) open spec fn written_whole(of: plain::Expr) -> Option<int> {
    match of.says {
        plain::Says::Minus(inner) => match digits_written(*inner) {
            Some(n) => Some(-n),
            None => None,
        },
        _ => digits_written(of),
    }
}

// ---- The meaning
/// What an expression gives. A time is a time, as in [`field`](super::field). Not
/// written yet (#5244): nothing is known of it.
pub uninterp spec fn value(on: On, of: plain::Expr) -> Value;

/// Whether an expression holds as a condition. Not written yet (#5244).
pub uninterp spec fn truth(on: On, of: plain::Expr) -> bool;

/// What is known of the value of an expression from the search alone. Not written
/// yet (#5244).
pub uninterp spec fn known(cols: Layout, of: plain::Expr) -> Column;

} // verus!

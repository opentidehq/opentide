//! What the functions of `eval` and `where` mean, by the values of their arguments.
//!
//! [`given`] is asked by [`values`](super::values) for every function that looks at the
//! values of its arguments, not into an expression. "Splunk:" quotes what Splunk
//! Enterprise 10.6.1 gave (#5244), "profile" a file in `data/catalogs/spl/mir/`.
//!
//! None is a box: Splunk's own answer, asked by the function's name and the values of
//! its arguments. It is taken for a function with a `box` row or without a row, where
//! an argument that the module needs as it is written is not written so, and where what
//! Splunk gives is not said here.
//!
//! Left out of the meaning: the known differences that [`values`](super::values) lists
//! (the digits of a computed number's text, a negative zero, the text of
//! `relative_time`, characters that `replace` cuts into bytes); a search that Splunk
//! refuses.
//!
//! When a time stays one: `now()` and `relative_time` give times, and `mvindex`,
//! `mvjoin`, `mvdedup` and `mvsort` of one value give it as it is. Everything else that
//! gives back a value it was given (`min`, `max`, `tonumber`, `mvappend`, a `replace`
//! that matches nothing) gives its seconds.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::plain as parts;
#[cfg(verus_keep_ghost)]
use super::values::{Made, Ty, as_text_of};
#[cfg(verus_keep_ghost)]
use super::{On, plain};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

pub mod conditions;
pub mod lists;
pub mod numbers;
pub mod texts;
pub mod times;

verus! {

/// What a call of a function gives; none where it is Splunk's own answer (a box).
/// `args` are the values of the arguments, `written` the arguments as they are
/// written. Each name is that of one of the files here at most.
///
/// Opaque, so that what calls it is checked without every function's rules: a proof
/// says `reveal(calls::given)`.
#[verifier::opaque]
pub(in crate::spl) open spec fn given(
    on: On,
    name: Text,
    args: Seq<Made>,
    written: Seq<parts::Expr>,
) -> Option<Made> {
    if args.len() != written.len() {
        None
    } else if texts::is_one(name) {
        texts::given(name, args, written)
    } else if lists::is_one(name) {
        lists::given(name, args, written)
    } else if conditions::is_one(name) {
        conditions::given(name, args, written)
    } else if numbers::is_one(name) {
        numbers::given(name, args, written)
    } else if times::is_one(name) {
        times::given(on, name, args, written)
    } else {
        None
    }
}

// ---- What a value holds
/// Whether there is no value: a list without values is none.
pub open spec fn gone(of: Made) -> bool {
    of.v is Missing || of.v == Value::List(Seq::empty())
}

/// Whether there are several values: "a list of one value is that value".
pub open spec fn several(of: Made) -> bool {
    one(of.v) is List && !gone(of)
}

/// The values: each of a list, the one of another, none of nothing.
pub open spec fn items(of: Made) -> Seq<Value> {
    if of.v is Missing {
        Seq::empty()
    } else {
        listed(of.v)
    }
}

/// The text of one value of a list, a time as its seconds.
pub open spec fn text_in(x: Value) -> Text {
    match opentide_semantics::json::as_text(plain(x)) {
        Some(s) => s,
        None => Seq::empty(),
    }
}

// ---- What is given back
/// Nothing, of a type.
pub open spec fn nothing(ty: Ty) -> Made {
    Made { v: Value::Missing, ty }
}

/// Several values: none is nothing, and one is that value.
pub open spec fn many(values: Seq<Value>, ty: Ty) -> Made {
    Made {
        v: if values.len() == 0 {
            Value::Missing
        } else if values.len() == 1 {
            values[0]
        } else {
            Value::List(values)
        },
        ty,
    }
}

/// A text that a function makes: "a text that the search writes or a function makes:
/// `String`, also where it reads as a number".
pub open spec fn made_text(s: Text) -> Made {
    Made { v: Value::Str(s), ty: Ty::Str }
}

/// A number that a function computes, or nothing.
pub open spec fn made_number(v: Value) -> Made {
    Made { v, ty: Ty::Num }
}

/// What a condition gives: `Bool`, or nothing where it is undecided.
pub open spec fn made_bool(v: Value) -> Made {
    Made { v, ty: Ty::Bool }
}

/// The text of an argument as a function of one text takes it: none for nothing and
/// for a list, whose values "functions of one value give nothing" for (profile,
/// "lists").
pub open spec fn text_given(of: Made) -> Option<Text> {
    if gone(of) || several(of) {
        None
    } else {
        as_text_of(of)
    }
}

} // verus!

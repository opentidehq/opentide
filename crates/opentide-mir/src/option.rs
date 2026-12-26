//! The options of a module as an environment takes them: the value written, or
//! the answer for an open one (specs/mir.md, "Traces, rows and environments").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, taken, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::is_plain;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{open_if, open_in};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value as Means};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Word;

use crate::given::{Ended, Given, Lacks};
#[cfg(verus_keep_ghost)]
use crate::given::{are_open, given_by, is_taken, lacking, lemma_asks_open};
use crate::json::{Json, Kind};
#[cfg(verus_keep_ghost)]
use crate::json::{json, sized};
use crate::keyed::again;
use crate::module::Choice;
#[cfg(verus_keep_ghost)]
use crate::shape::lemma_sound;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::value_of;
#[cfg(verus_keep_ghost)]
use crate::view::{amount_of, chosen, limit_of, option_of, span_of};
use crate::words::Worded;

/// One of an option's words.
#[verus_spec(r =>
    requires
        are_open(*of, open_in(chosen(*c))),
    ensures
        is_taken(*of, chosen(*c), r),
)]
pub(crate) fn word<T: Worded>(of: &Given<'_>, c: &Choice<T>) -> Result<T, Ended> {
    let open = match c {
        Choice::Set(v) => return Ok(*v),
        Choice::Open(open) => open,
    };
    proof! { broadcast use lemma_asks_open; }
    if let Some(all) = &open.candidates {
        let i = of.nth(&open.id, all.len())?;
        return Ok(all[i]);
    }
    let v = of.valued(&open.id)?;
    let kind = match v {
        Value::Bool(b) => Kind::Bool(b),
        Value::Int(n) => Kind::Int(n),
        Value::Str(s) => Kind::Str(s),
        _ => return Err(Ended::Lacks(Lacks::Fit(open.id.clone()))),
    };
    let j = Json { at: 0, kind };
    proof! {
        lemma_sound(j);
        reveal(is_plain);
        assert(formal::value_of(json(j)) == value_of(v));
    }
    match T::read(&j) {
        Some(v) => Ok(v),
        None => Err(Ended::Lacks(Lacks::Fit(open.id.clone()))),
    }
}

verus! {

/// A duration, likewise.
pub open(crate) spec fn as_whole(n: i64) -> int {
    n as int
}

/// A limit as the definition has it.
pub open(crate) spec fn as_nat(n: u64) -> nat {
    n as nat
}

/// A name, likewise.
pub open(crate) spec fn as_name(s: String) -> Text {
    s@
}

/// Whether an option was taken as every environment takes it, the value being
/// this one to the definition.
pub open(crate) spec fn is_as<T: Word, X>(
    of: Given,
    c: means::Choice<T>,
    r: Result<X, Ended>,
    is: spec_fn(X) -> T,
) -> bool {
    match r {
        Ok(v) => forall|e: Env| #[trigger] extends(e, given_by(of)) ==> taken(e, c) == is(v),
        Err(Ended::Lacks(what)) => lacking(of, what),
        Err(_) => false,
    }
}

/// Whether an open option has a candidate, or an answer.
pub open(crate) spec fn is_answered<T>(of: Given, c: Choice<T>) -> bool {
    c matches Choice::Open(open) ==> match open.candidates {
        Some(all) => all@.len() > 0,
        None => given_by(of).opened.contains_key(open.id@),
    }
}

/// Only one word is written this way.
proof fn lemma_only<T: Word>(v: T, x: Means)
    requires
        v.word() == x,
        forall|w: T| #[trigger] w.word() == x ==> w == v,
    ensures
        (choose|w: T| #[trigger] w.word() == x) == v,
{
}

} // verus!

/// A number that is not below 0.
#[verus_spec(r =>
    requires
        n >= 0,
    ensures
        r == n,
)]
#[expect(clippy::cast_sign_loss, reason = "it is not below 0")]
fn size(n: i64) -> u64 {
    n as u64
}

/// An option whose values are no words: numbers, durations, values and texts.
macro_rules! valued {
    ($(#[$doc:meta])+ $name:ident($of:ty) -> $formal:ty, $view:ident, $c:ident => $copy:expr, $is:ident, $pat:pat $(if $only:expr)? => $out:expr) => {
        $(#[$doc])+
        #[verus_spec(r =>
            requires
                are_open(*of, open_in($view(*c))),
            ensures
                is_as(*of, $view(*c), r, |v: $of| $is(v)),
                match r { Ok(_) => is_answered(*of, *c), Err(_) => true },
        )]
        pub(crate) fn $name(of: &Given<'_>, c: &Choice<$of>) -> Result<$of, Ended> {
            let open = match c {
                Choice::Set($c) => return Ok($copy),
                Choice::Open(open) => open,
            };
            proof! { broadcast use lemma_asks_open; }
            if let Some(all) = &open.candidates {
                let i = of.nth(&open.id, all.len())?;
                let $c = &all[i];
                return Ok($copy);
            }
            match of.valued(&open.id)? {
                $pat $(if $only)? => {
                    let made = $out;
                    proof! {
                        let v: $formal = $is(made);
                        lemma_only::<$formal>(v, v.word());
                    }
                    Ok(made)
                }
                #[allow(unreachable_patterns, reason = "a value may be any")]
                _ => Err(Ended::Lacks(Lacks::Fit(open.id.clone()))),
            }
        }
    };
}

valued! {
    /// A limit.
    limit(u64) -> nat, limit_of, v => *v, as_nat, Value::Int(v) if v >= 0 => size(v)
}

valued! {
    /// A value.
    amount(Value) -> Means, amount_of, v => again(v), value_of, v => v
}

valued! {
    /// A name.
    name(String) -> Text, option_of, v => v.clone(), as_name, Value::Str(v) => v
}

valued! {
    /// A duration, in nanoseconds.
    span(i64) -> int, span_of, v => *v, as_whole, Value::Duration(v) => v
}

verus! {

/// Whether an option that may be left out was taken as every environment takes
/// it.
pub open(crate) spec fn is_if<T: Word, X>(
    of: Given,
    c: Option<means::Choice<T>>,
    r: Result<Option<X>, Ended>,
    is: spec_fn(X) -> T,
) -> bool {
    match r {
        Ok(v) => forall|e: Env| #[trigger]
            extends(e, given_by(of)) ==> taken_if(e, c) == match v {
                Some(v) => Some(is(v)),
                None => None,
            },
        Err(Ended::Lacks(what)) => lacking(of, what),
        Err(_) => false,
    }
}

/// An option of words that may be left out, to the definition.
pub open(crate) spec fn chosen_if<T: Worded>(c: Option<Choice<T>>) -> Option<means::Choice<T>> {
    match c {
        Some(c) => Some(chosen(c)),
        None => None,
    }
}

/// A value that may be left out, to the definition.
pub open(crate) spec fn amount_of_if(c: Option<Choice<Value>>) -> Option<means::Choice<Means>> {
    match c {
        Some(c) => Some(amount_of(c)),
        None => None,
    }
}

/// A limit that may be left out, to the definition.
pub open(crate) spec fn limit_of_if(c: Option<Choice<u64>>) -> Option<means::Choice<nat>> {
    match c {
        Some(c) => Some(limit_of(c)),
        None => None,
    }
}

} // verus!

/// One of an option's words, where it is not left out.
#[verus_spec(r =>
    requires
        are_open(*of, open_if(chosen_if(*c))),
    ensures
        is_if(*of, chosen_if(*c), r, |v: T| v),
)]
pub(crate) fn word_if<T: Worded>(
    of: &Given<'_>,
    c: &Option<Choice<T>>,
) -> Result<Option<T>, Ended> {
    match c {
        Some(c) => Ok(Some(word(of, c)?)),
        None => Ok(None),
    }
}

/// A limit, where it is not left out.
#[verus_spec(r =>
    requires
        are_open(*of, open_if(limit_of_if(*c))),
    ensures
        is_if(*of, limit_of_if(*c), r, |v: u64| as_nat(v)),
)]
pub(crate) fn limit_if(of: &Given<'_>, c: &Option<Choice<u64>>) -> Result<Option<u64>, Ended> {
    match c {
        Some(c) => Ok(Some(limit(of, c)?)),
        None => Ok(None),
    }
}

/// A value, where it is not left out.
#[verus_spec(r =>
    requires
        are_open(*of, open_if(amount_of_if(*c))),
    ensures
        is_if(*of, amount_of_if(*c), r, |v: Value| value_of(v)),
)]
pub(crate) fn amount_if(of: &Given<'_>, c: &Option<Choice<Value>>) -> Result<Option<Value>, Ended> {
    match c {
        Some(c) => Ok(Some(amount(of, c)?)),
        None => Ok(None),
    }
}

verus! {

/// A duration that may be left out, to the definition.
pub open(crate) spec fn span_of_if(c: Option<Choice<i64>>) -> Option<means::Choice<int>> {
    match c {
        Some(c) => Some(span_of(c)),
        None => None,
    }
}

} // verus!

/// A duration, where it is not left out.
#[verus_spec(r =>
    requires
        are_open(*of, open_if(span_of_if(*c))),
    ensures
        is_if(*of, span_of_if(*c), r, |v: i64| as_whole(v)),
)]
pub(crate) fn span_if(of: &Given<'_>, c: &Option<Choice<i64>>) -> Result<Option<i64>, Ended> {
    match c {
        Some(c) => Ok(Some(span(of, c)?)),
        None => Ok(None),
    }
}

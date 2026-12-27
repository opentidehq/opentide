//! Casts that any language can use: a value as a number, a text or a time. SPL's
//! translation does.
//!
//! What is proved: each has the value that `opentide_semantics::number::cast`
//! gives, for every value, wherever it stands. What has none is `missing`.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, OnFail};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{
    calls, comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_one_again, made_call,
    of_calls,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Duration, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, each, plainly, put_in, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::Kind;

/// The names of keys and functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// `cast` to a type, with the length that a number is counted in.
pub open spec fn casts(to: Kind, unit: Option<int>) -> means::Function {
    means::Function::Cast {
        to,
        on_fail: means::Choice::Set(OnFail::Missing),
        unit,
        fraction: means::Choice::Set(Fraction::Cut),
    }
}

/// What a value is as another type; a fraction is cut off a whole number.
pub open spec fn as_kind(v: Value, to: Kind, unit: Option<int>) -> Value {
    cast(v, to, unit, Fraction::Cut)
}

/// A call of `cast` gives that.
proof fn lemma_cast(
    e: Env,
    to: Kind,
    unit: Option<int>,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        !(to is List),
    ensures
        call(e, casts(to, unit), seq![v], false, inner) == Ok::<Value, Stop>(as_kind(v, to, unit)),
{
    reveal(call);
    reveal(function);
    lemma_one_again(v);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![one(v)]);
    assert(own[0] == one(v));
    assert(some_missing(own) <==> one(v) is Missing);
    assert(some_list(own, 0) <==> one(v) is List);
}

/// What is read of a `cast` with its options.
proof fn lemma_read(
    j: formal::Json,
    args: formal::Json,
    to: Kind,
    unit: Option<i64>,
    deep: nat,
    f: means::Function,
)
    requires
        calls(j, "cast"@, args),
        get(j, "to"@) == Some(to.formal()),
        get(j, "on_fail"@) is None,
        get(j, "fraction"@) is None,
        get(j, "unit"@) == match unit {
            Some(n) => Some(Duration(n).formal()),
            None => None::<formal::Json>,
        },
        form::function_form(form::readers(deep), j) == Some(f),
    ensures
        f == casts(
            to,
            match unit {
                Some(n) => Some(n as int),
                None => None,
            },
        ),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast"];
    to.lemma_reads();
    reveal(form::function_form);
    reveal(form::cast_form);
    if let Some(n) = unit {
        crate::clock::lemma_length(n as int);
        reveal(form::a_duration);
        assert(form::a_duration(Duration(n).formal()) == Some(n as int));
    }
    assert(form::word_of::<Kind>(to.formal()) == Some(to));
}

/// Such a draft is that call.
proof fn lemma_made(bare: Term, typed: Term, r: Term, args: Seq<Term>, to: Kind, unit: Option<i64>)
    requires
        bare.formal() == crate::made::call_json("cast"@, each(args)),
        put_in(bare.formal(), "to"@, to.formal(), typed.formal()),
        match unit {
            Some(n) => put_in(typed.formal(), "unit"@, Duration(n).formal(), r.formal()),
            None => r == typed,
        },
    ensures
        plainly(r.formal()),
        made_call(
            r,
            casts(
                to,
                match unit {
                    Some(n) => Some(n as int),
                    None => None,
                },
            ),
            args,
        ),
{
    letters!["call" "args" "lists" "field" "const" "row" "to" "unit" "on_fail" "fraction"];
    lemma_calls("cast"@, each(args));
    assert(calls(typed.formal(), "cast"@, each(args)));
    assert(calls(r.formal(), "cast"@, each(args)));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == casts(
        to,
        match unit {
            Some(n) => Some(n as int),
            None => None,
        },
    ) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "cast"@, each(args), x);
        lemma_read(r.formal(), each(args), to, unit, deep, x->Call_0);
    }
}

} // verus!

/// A value as another type, a time or a duration counted in `unit`; `missing`
/// where it is none.
#[verus_spec(r =>
    requires
        !(to is List),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, as_kind(v, to, match unit { Some(n) => Some(n.0 as int), None => None })),
)]
pub fn as_a(of: Term, to: Kind, unit: Option<Duration>) -> Term {
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let bare = Term::call("cast", args);
    proof_decl! { let ghost first = bare; }
    let typed = bare.with("to", to);
    proof_decl! { let ghost second = typed; }
    proof_decl! { let ghost per = match unit { Some(n) => Some(n.0), None => None }; }
    let r = match unit {
        Some(unit) => typed.with("unit", unit),
        None => typed,
    };
    proof! {
        lemma_made(first, second, r, given, to, per);
        let per = match per { Some(n) => Some(n as int), None => None };
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(w, r, at, as_kind(v, to, per)) by {
            let values = seq![v];
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, casts(to, per), values, false, inner) == Ok::<Value, Stop>(as_kind(v, to, per)) by {
                lemma_cast(w.env, to, per, v, inner);
            }
            assert(comes_out(w.env, casts(to, per), values, as_kind(v, to, per)));
            lemma_call_worth(w, r, casts(to, per), given, at, values, as_kind(v, to, per));
        }
    }
    r
}

/// The time so many seconds since the epoch are.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, as_kind(v, Kind::Time, Some(1_000_000_000int))),
)]
pub fn moment(of: Term) -> Term {
    as_a(of, Kind::Time, Some(Duration(1_000_000_000)))
}

/// The seconds since the epoch that a time is, with a fraction.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, as_kind(v, Kind::Real, Some(1_000_000_000int))),
)]
pub fn seconds(of: Term) -> Term {
    as_a(of, Kind::Real, Some(Duration(1_000_000_000)))
}

/// A number, or nothing.
#[must_use]
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) ==> worth(w, r, at, as_kind(v, Kind::Real, None)),
)]
pub fn number(of: Term) -> Term {
    as_a(of, Kind::Real, None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_mir::Kind as Is;

    /// The options of a cast, each with its text.
    fn options(of: &Term) -> Vec<(&str, &str)> {
        let Is::Object(all) = &of.draft().kind else {
            return Vec::new();
        };
        all.iter()
            .filter_map(|(key, value)| match &value.kind {
                Is::Str(text) => Some((key.as_str(), text.as_str())),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn a_cast_writes_its_options() {
        let field = || Term::field("a", None);
        let to_real = [("call", "cast"), ("to", "real")];
        assert_eq!(options(&number(field())), to_real);
        assert_eq!(
            options(&seconds(field())),
            [to_real[0], to_real[1], ("unit", "1s")]
        );
        assert_eq!(
            options(&moment(field())),
            [to_real[0], ("to", "time"), ("unit", "1s")]
        );
        assert_eq!(
            options(&as_a(field(), Kind::Str, None)),
            [to_real[0], ("to", "string")]
        );
    }
}

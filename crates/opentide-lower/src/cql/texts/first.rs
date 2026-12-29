//! The first value that counts, which `coalesce` gives.
#![cfg_attr(not(verus_keep_ghost), allow(unused_imports))]
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, lemma_arguments_give, lemma_called, lemma_calls, lemma_option};
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{each, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::many::lemma_call_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::inner_of;

#[cfg(verus_keep_ghost)]
use crate::told::there;

#[cfg(verus_keep_ghost)]
use super::super::meaning::values::first_of;
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::strings;

/// Says the letters of some words.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The first of strings is one.
pub(super) proof fn lemma_first_string(values: Seq<Value>, skip: bool)
    requires
        strings(values),
    ensures
        one_string(first_of(values, skip)),
    decreases values.len(),
{
    if values.len() > 0 {
        assert(one_string(values[0]));
        assert(strings(values.skip(1))) by {
            assert forall|i: int| 0 <= i < values.skip(1).len() implies one_string(
                #[trigger] values.skip(1)[i],
            ) by {
                assert(values.skip(1)[i] == values[i + 1]);
            }
        }
        lemma_first_string(values.skip(1), skip);
    }
}

/// Each unit of time has a name and some length, the last of one nanosecond.
proof fn lemma_unit(i: int)
    requires
        0 <= i < 7,
    ensures
        opentide_semantics::text::units().len() == 7,
        opentide_semantics::text::units()[i].0.len() > 0,
        opentide_semantics::text::units()[i].1 > 0,
        i == 6 ==> opentide_semantics::text::units()[i].1 == 1,
{
    letters!["d" "h" "m" "s" "ms" "us" "ns"];
}

/// A unit's step writes its count and name, then the units after it.
#[verifier::spinoff_prover]
proof fn lemma_unit_step(n: int, i: nat)
    requires
        i < 7,
    ensures
        ({
            let (name, size) = opentide_semantics::text::units()[i as int];
            opentide_semantics::text::in_units(n, i).len() >= opentide_semantics::text::in_units(
                n % size,
                i + 1,
            ).len() && (n / size != 0 ==> opentide_semantics::text::in_units(n, i).len() > 0)
        }),
{
    hide(opentide_semantics::text::units);
    hide(opentide_semantics::text::int_text);
    lemma_unit(i as int);
}

/// What is under a unit is left to the units after it.
proof fn lemma_under_unit(n: int, size: int)
    by (nonlinear_arith)
    requires
        n > 0,
        size > 0,
        n / size == 0,
    ensures
        n % size == n,
{
}

/// Units of time down to one nanosecond write something for a time that is not 0.
#[verifier::spinoff_prover]
proof fn lemma_units_write(n: int, i: nat)
    requires
        n > 0,
        i < 7,
    ensures
        opentide_semantics::text::in_units(n, i).len() > 0,
    decreases 7 - i,
{
    hide(opentide_semantics::text::units);
    hide(opentide_semantics::text::in_units);
    lemma_unit(i as int);
    lemma_unit_step(n, i);
    let size = opentide_semantics::text::units()[i as int].1;
    if n / size == 0 {
        lemma_under_unit(n, size);
        if i == 6 {
            assert(size == 1 && n / 1 == n);
        } else {
            lemma_units_write(n, i + 1);
        }
    }
}

/// Only an empty string writes no text.
proof fn lemma_only_the_empty(v: Value)
    requires
        one_string(v),
        as_text(v) == Some(Seq::<char>::empty()),
    ensures
        v == Value::Str(Seq::empty()),
{
    letters!["true" "false" "-" "0s" "0" "::" ":" "."];
    match v {
        Value::Bool(b) => {},
        Value::Int(n) => {
            lemma_digits(
                if n < 0 {
                    (-n) as nat
                } else {
                    n as nat
                },
            );
        },
        Value::Real(bits) => {
            lemma_real_written(bits);
        },
        Value::Str(s) => {},
        Value::Time(n) => {},
        Value::Duration(n) => {
            if n != 0 {
                lemma_units_write(
                    if n < 0 {
                        -n
                    } else {
                        n as int
                    },
                    0,
                );
            }
        },
        Value::Ip(six, n) => {
            lemma_address_written(six, n);
        },
        _ => {},
    }
}

/// A number has a digit.
proof fn lemma_digits(n: nat)
    ensures
        opentide_semantics::text::decimal(n).len() > 0,
{
    reveal_with_fuel(opentide_semantics::text::decimal, 2);
}

/// A real is written with something.
proof fn lemma_real_written(bits: u64)
    ensures
        opentide_semantics::json::real_text(bits).len() > 0,
{
    letters!["0"];
}

/// An address is written with something.
proof fn lemma_address_written(six: bool, n: nat)
    ensures
        opentide_semantics::address::ip_text(six, n).len() > 0,
{
    reveal_with_fuel(opentide_semantics::text::joined, 2);
}

/// A call of `coalesce` is worth the first value that counts.
pub(super) proof fn lemma_coalesce_worth(
    first: formal::Json,
    r: Term,
    args: Seq<Term>,
    skip: bool,
    w: World,
    at: Scope,
    values: Seq<Value>,
)
    requires
        first == crate::made::call_json("coalesce"@, each(args)),
        skip ==> crate::made::put_in(first, "empty"@, formal::Json::Bool(true), r.formal()),
        !skip ==> r.formal() == first,
        args.len() > 0,
        all_worth(w, args, at, values),
        strings(values),
    ensures
        worth(w, r, at, first_of(values, skip)),
{
    letters!["empty" "call" "args" "coalesce"];
    lemma_calls("coalesce"@, each(args));
    if skip {
        lemma_option(
            first,
            "coalesce"@,
            each(args),
            "empty"@,
            formal::Json::Bool(true),
            r.formal(),
        );
    }
    assert(form::word_of::<bool>(formal::Json::Bool(true)) == Some(true)) by {
        reveal_with_fuel(opentide_semantics::json::value_of, 2);
        assert(opentide_semantics::words::Word::word(true) == opentide_semantics::json::value_of(
            formal::Json::Bool(true),
        ));
    }
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        first_of(values, skip),
    ) by {
        let deep = lemma_called(r.formal(), "coalesce"@, each(args), x);
        reveal(form::function_form);
        reveal(form::coalesce_form);
        let f = x->Call_0;
        assert(f == means::Function::Coalesce { empty: means::Choice::Set(skip) });
        lemma_arguments_give(w, args, x->Call_1, at, values);
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, f, values, false, inner) == Ok::<Value, Stop>(first_of(values, skip)) by {
            lemma_coalesced(w.env, skip, values, inner);
        }
        lemma_call_gives(w, f, x->Call_1, false, at, values, first_of(values, skip));
    }
}

/// The module's `coalesce` gives the first value that counts.
proof fn lemma_coalesced(
    e: Env,
    skip: bool,
    values: Seq<Value>,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        strings(values),
    ensures
        call(e, means::Function::Coalesce { empty: means::Choice::Set(skip) }, values, false, inner)
            == Ok::<Value, Stop>(first_of(values, skip)),
{
    reveal(call);
    let keep = |v: Value|
        !(v is Missing) && !(opentide_semantics::env::taken(e, means::Choice::Set(skip)) && v
            == Value::Str(Seq::empty()));
    lemma_first_kept(values, skip, keep);
}

/// The first value of those kept is the first that counts.
proof fn lemma_first_kept(values: Seq<Value>, skip: bool, keep: spec_fn(Value) -> bool)
    requires
        strings(values),
        forall|v: Value| #[trigger]
            keep(v) == (!(v is Missing) && !(skip && v == Value::Str(Seq::empty()))),
    ensures
        first_of(values, skip) == if values.filter(keep).len() == 0 {
            Value::Missing
        } else {
            values.filter(keep)[0]
        },
    decreases values.len(),
{
    broadcast use vstd::seq_lib::group_filter_ensures;

    reveal(Seq::filter);
    if values.len() > 0 {
        let v = values[0];
        let rest = values.skip(1);
        assert(strings(rest)) by {
            assert forall|i: int| 0 <= i < rest.len() implies one_string(#[trigger] rest[i]) by {
                assert(rest[i] == values[i + 1]);
            }
        }
        lemma_first_kept(rest, skip, keep);
        assert(values =~= seq![v] + rest);
        Seq::filter_distributes_over_add(seq![v], rest, keep);
        assert(seq![v].drop_last() =~= Seq::<Value>::empty());
        reveal_with_fuel(Seq::filter, 2);
        assert(seq![v].filter(keep) =~= if keep(v) {
            seq![v]
        } else {
            Seq::<Value>::empty()
        });
        assert(one_string(v));
        if as_text(v) == Some(Seq::<char>::empty()) {
            lemma_only_the_empty(v);
        }
        assert(as_text(Value::Str(Seq::empty())) == Some(Seq::<char>::empty()));
        assert(there(v) == !(v is Missing));
    }
}

} // verus!

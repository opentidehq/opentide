//! That a key of bins is covered where two rows fall in different bins: the box of the row of
//! `bin` is asked of exactly what the arguments come to, so an environment can answer it as the
//! row does.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop};
use opentide_semantics::value::{Record, Value, column};
use vstd::prelude::*;

use super::super::frame::{covered, lemma_timed_means};
use super::super::meaning::calls::{all_values, builtin, is_parse_json, is_window, typed_by};
use super::super::meaning::times::starts_a_bin;
use super::super::meaning::values::{by_row, expressed, row_for, year_one};
use super::super::meaning::{self, Asked, constant, found, kept_as, type_of, value};
use super::super::told_times::times_told;
use super::super::told_times::{Timed, lemma_times, timed_by, times_say};
use super::super::tree::{Argument, Call, Expr, Says, Stands};
use super::super::types::Type;
use super::{covers_key, only};
use crate::esql::value::doubled;
use crate::form::Constant;
use crate::told::outcomes::drafts::unknown_box;
use crate::told::outcomes::{Comes, just};
use crate::told::value_in;

verus! {

/// A column `f`, by its name alone.
spec fn is_f(e: Expr) -> bool {
    e.says matches Says::Name(n) && n.text@ == "f"@ && n.stands is Nothing
}

/// A `timespan` above 0 that the query writes, of so many nanoseconds.
spec fn is_width(e: Expr, k: int) -> bool {
    match e.says {
        Says::Literal(of) => match of.value {
            Some((c, Type::Span)) => c is Duration && k > 0 && (value_in(c) matches Some(
                Value::Duration(n),
            ) && n == k),
            _ => false,
        },
        _ => false,
    }
}

/// `bin(f, step)`, a call of KQL's own.
spec fn is_bin(e: Expr, f: Expr, step: Expr) -> bool {
    e.says matches Says::Call(c) && c.name@ == "bin"@ && meaning::own_function(c) is None && c.args@
        == seq![Argument::Of(f), Argument::Of(step)]
}

/// Whether, of each start of a bin, the box of the row of `bin` gives for the arguments at this
/// row this value alone, and so does the row's own expression where it has one.
spec fn box_says(here: Asked, f: Expr, step: Expr, k: int, v: Value) -> bool {
    forall|at: int| #[trigger]
        starts_a_bin(at, Value::Duration(k as _)) ==> {
            let args = seq![value(here, f), value(here, step), just(Value::Time(at as _))];
            let row = row_for(here.rows, "function"@, "bin::datetime"@, 3);
            &&& forall|o: Fate<Value>| #[trigger]
                unknown_box(here.env, "bin::datetime"@, args)(o) <==> o == Ok::<Value, Stop>(v)
            &&& row matches Some(of) ==> (of.template is Some ==> forall|o: Fate<Value>| #[trigger]
                expressed(here, of, args)(o) <==> o == Ok::<Value, Stop>(v))
        }
}

/// What the function of times says of the call at a row, its width written in the query.
spec fn bin_comes(here: Asked, f: Expr, step: Expr, k: int, c: Option<Value>) -> Comes {
    times_say(
        here,
        Timed::Bin,
        seq![value(here, f), value(here, step)],
        seq![Type::Time, Type::Span],
        seq![c, Some(Value::Duration(k as _))],
    )
}

/// What the two arguments of the call are at a row, or at none.
proof fn lemma_arguments_of_bin(q: Asked, f: Expr, step: Expr, k: int)
    requires
        q.group is None,
        found(q.columns, "f"@) == Some(Type::Time),
        is_f(f),
        is_width(step, k),
    ensures
        covered(q, f),
        covered(q, step),
        type_of(q, f) == Type::Time,
        type_of(q, step) == Type::Span,
        constant(q, step) == Some(Value::Duration(k as _)),
{
    reveal_strlit("f");
    assert(doubled("f"@) =~= "f"@);
}

/// The types of the two arguments of the call, which the walk of the meaning reads.
proof fn lemma_bin_types(q: Asked, e: Expr, f: Expr, step: Expr, k: int)
    requires
        q.group is None,
        found(q.columns, "f"@) == Some(Type::Time),
        is_f(f),
        is_width(step, k),
        is_bin(e, f, step),
    ensures
        meaning::argument_types(q, e) == seq![Type::Time, Type::Span],
{
    hide(type_of);
    hide(constant);
    hide(covered);
    lemma_arguments_of_bin(q, f, step, k);
    assert(meaning::argument_types(q, e) =~= seq![Type::Time, Type::Span]);
}

/// Their constants.
proof fn lemma_bin_constants(q: Asked, e: Expr, f: Expr, step: Expr, k: int, c: Call)
    requires
        q.group is None,
        found(q.columns, "f"@) == Some(Type::Time),
        is_f(f),
        is_width(step, k),
        is_bin(e, f, step),
        e.says == Says::Call(c),
    ensures
        meaning::constants(q, c) == seq![constant(q, f), Some(Value::Duration(k as _))],
{
    hide(type_of);
    hide(constant);
    hide(covered);
    lemma_arguments_of_bin(q, f, step, k);
    assert(meaning::constants(q, c) =~= seq![constant(q, f), Some(Value::Duration(k as _))]);
}

/// What else the walk of the meaning reads of the call.
proof fn lemma_bin_reads(q: Asked, e: Expr, f: Expr, step: Expr, c: Call)
    requires
        is_f(f),
        is_bin(e, f, step),
        e.says == Says::Call(c),
    ensures
        meaning::arguments(q, e) == seq![value(q, f), value(q, step)],
        timed_by(c.name@, c.args@) == Some(Timed::Bin),
        all_values(c.args@),
        !meaning::of_a_decimal(c),
{
    assert(meaning::arguments(q, e) =~= seq![value(q, f), value(q, step)]);
    reveal_strlit("bin");
}

/// A call of `bin` whose arguments are covered, of types and a width that are told, is covered.
proof fn lemma_is_covered(q: Asked, e: Expr, c: Call)
    requires
        e.says == Says::Call(c),
        q.group is None,
        meaning::own_function(c) is None,
        forall|i: int|
            0 <= i < c.args@.len() ==> (#[trigger] c.args@[i] matches Argument::Of(a) && covered(
                q,
                a,
            )),
        timed_by(c.name@, c.args@) == Some(Timed::Bin),
        times_told(Timed::Bin, meaning::argument_types(q, e), meaning::constants(q, c)),
    ensures
        covered(q, e),
{
}

/// The call is covered.
proof fn lemma_bin_covered(q: Asked, e: Expr, f: Expr, step: Expr, k: int)
    requires
        q.group is None,
        found(q.columns, "f"@) == Some(Type::Time),
        is_f(f),
        is_width(step, k),
        is_bin(e, f, step),
    ensures
        covered(q, e),
{
    lemma_arguments_of_bin(q, f, step, k);
    if let Says::Call(c) = e.says {
        lemma_bin_reads(q, e, f, step, c);
        lemma_bin_types(q, e, f, step, k);
        lemma_bin_constants(q, e, f, step, k, c);
        assert forall|i: int| 0 <= i < c.args@.len() implies (
        #[trigger] c.args@[i] matches Argument::Of(a) && covered(q, a)) by {}
        lemma_is_covered(q, e, c);
    }
}

/// It is a time, and comes to at least what the function of times says.
proof fn lemma_bin_at_least(q: Asked, e: Expr, f: Expr, step: Expr, k: int)
    requires
        q.group is None,
        found(q.columns, "f"@) == Some(Type::Time),
        is_f(f),
        is_width(step, k),
        is_bin(e, f, step),
    ensures
        type_of(q, e) == Type::Time,
        forall|o: Fate<Value>| #[trigger]
            bin_comes(q, f, step, k, constant(q, f))(o) ==> value(q, e)(o),
{
    if let Says::Call(c) = e.says {
        lemma_bin_reads(q, e, f, step, c);
        lemma_bin_types(q, e, f, step, k);
        lemma_bin_constants(q, e, f, step, k, c);
        lemma_timed_means(q, e, c, Timed::Bin);
    }
}

/// A call of KQL's own that is neither of a window nor reads JSON comes to its function.
proof fn lemma_is_builtin(q: Asked, e: Expr, c: Call)
    requires
        e.says == Says::Call(c),
        q.group is None,
        meaning::own_function(c) is None,
        !is_window(c.name@),
        !is_parse_json(c.name@),
        all_values(c.args@),
        !meaning::of_a_decimal(c),
    ensures
        value(q, e) == builtin(
            q,
            c.name@,
            meaning::arguments(q, e),
            meaning::argument_types(q, e),
            meaning::constants(q, c),
            meaning::writtens(q, c),
            typed_by(c.args@),
        ),
{
    assert(value(q, e) == meaning::plain(q, e));
    assert(meaning::plain(q, e) == meaning::call(q, e));
}

/// It comes to no more than that.
proof fn lemma_bin_no_more(q: Asked, e: Expr, f: Expr, step: Expr, k: int)
    requires
        q.group is None,
        found(q.columns, "f"@) == Some(Type::Time),
        is_f(f),
        is_width(step, k),
        is_bin(e, f, step),
    ensures
        forall|o: Fate<Value>| #[trigger]
            value(q, e)(o) ==> bin_comes(q, f, step, k, constant(q, f))(o),
{
    if let Says::Call(c) = e.says {
        lemma_bin_reads(q, e, f, step, c);
        lemma_bin_types(q, e, f, step, k);
        lemma_bin_constants(q, e, f, step, k, c);
        let args = meaning::arguments(q, e);
        let types = meaning::argument_types(q, e);
        let consts = meaning::constants(q, c);
        let written = meaning::writtens(q, c);
        lemma_times(q, c.name@, c.args@, args, types, consts, written, typed_by(c.args@));
        lemma_is_builtin(q, e, c);
    }
}

/// With a box that answers as the row does, the function of times gives one value.
proof fn lemma_one_start(here: Asked, f: Expr, step: Expr, k: int, c: Option<Value>, v: Value)
    requires
        k > 0,
        v is Time,
        box_says(here, f, step, k, v),
    ensures
        forall|o: Fate<Value>| #[trigger]
            bin_comes(here, f, step, k, c)(o) <==> o == Ok::<Value, Stop>(v),
{
    let width = Value::Duration(k as _);
    let args = seq![value(here, f), value(here, step)];
    let said = bin_comes(here, f, step, k, c);
    assert forall|o: Fate<Value>| #[trigger] said(o) implies o == Ok::<Value, Stop>(v) by {
        let at = choose|at: int| #[trigger]
            starts_a_bin(at, width) && by_row(
                here,
                "function"@,
                "bin::datetime"@,
                seq![args[0], args[1], just(Value::Time(at as _))],
            )(o);
        assert(seq![args[0], args[1], just(Value::Time(at as _))] =~= seq![
            value(here, f),
            value(here, step),
            just(Value::Time(at as _)),
        ]);
    }
    assert(said(Ok(v))) by {
        let at = year_one();
        assert(starts_a_bin(at, width));
        let three = seq![value(here, f), value(here, step), just(Value::Time(at as _))];
        assert(three =~= seq![args[0], args[1], just(Value::Time(at as _))]);
        assert(unknown_box(here.env, "bin::datetime"@, three)(Ok(v)));
        assert(by_row(here, "function"@, "bin::datetime"@, three)(Ok(v)));
    }
}

proof fn lemma_bin_at_a_row(q: Asked, e: Expr, f: Expr, step: Expr, k: int, r: Record, v: Value)
    requires
        q.group is None,
        found(q.columns, "f"@) == Some(Type::Time),
        is_f(f),
        is_width(step, k),
        is_bin(e, f, step),
        v is Time,
        box_says(Asked { row: r, ..q }, f, step, k, v),
    ensures
        covers_key(Asked { row: r, ..q }, q, e),
        only(value(Asked { row: r, ..q }, e), v),
        value(Asked { row: r, ..q }, e)(Ok(v)),
{
    let here = Asked { row: r, ..q };
    lemma_bin_covered(here, e, f, step, k);
    lemma_bin_at_least(here, e, f, step, k);
    lemma_bin_at_least(q, e, f, step, k);
    lemma_bin_no_more(here, e, f, step, k);
    lemma_one_start(here, f, step, k, constant(here, f), v);
    assert(bin_comes(here, f, step, k, constant(here, f))(Ok(v)));
    assert(only(value(here, e), v));
}

/// `summarize count() by bin(f, 1h)` of two rows with different times in different bins: the
/// key is covered at both, with a value of its own at each.
proof fn check_two_bins_are_covered(
    q: Asked,
    e: Expr,
    f: Expr,
    step: Expr,
    k: int,
    r1: Record,
    r2: Record,
    t1: int,
    t2: int,
    v1: Value,
    v2: Value,
)
    requires
        q.group is None,
        found(q.columns, "f"@) == Some(Type::Time),
        is_f(f),
        is_width(step, k),
        is_bin(e, f, step),
        column(Value::Map(r1), kept_as(q.stored, "f"@)) == Value::Time(t1 as _),
        column(Value::Map(r2), kept_as(q.stored, "f"@)) == Value::Time(t2 as _),
        Value::Time(t1 as _) != Value::Time(t2 as _),
        v1 is Time,
        v2 is Time,
        v1 != v2,
        box_says(Asked { row: r1, ..q }, f, step, k, v1),
        box_says(Asked { row: r2, ..q }, f, step, k, v2),
    ensures
        covers_key(Asked { row: r1, ..q }, q, e),
        covers_key(Asked { row: r2, ..q }, q, e),
        only(value(Asked { row: r1, ..q }, e), v1),
        only(value(Asked { row: r2, ..q }, e), v2),
        value(Asked { row: r1, ..q }, e)(Ok(v1)),
        value(Asked { row: r2, ..q }, e)(Ok(v2)),
{
    lemma_bin_at_a_row(q, e, f, step, k, r1, v1);
    lemma_bin_at_a_row(q, e, f, step, k, r2, v2);
}

} // verus!

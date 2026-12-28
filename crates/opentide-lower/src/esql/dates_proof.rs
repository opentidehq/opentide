//! The proofs of the functions of dates and spans: `DATE_EXTRACT`, `DAY_NAME`,
//! `MONTH_NAME`, `TO_DATEPERIOD` and `TO_TIMEDURATION`.

#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Call, Expr, Says};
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
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::DatePart;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::fits::{
    agrees_date_functions, agrees_date_value, agrees_period, agrees_span_text, calls, cols_of,
    column_in, const_of, covered, everywhere, fits, gives_call, gives_constant, gives_converted,
    gives_expr, has_code, keeps, shaped, steady, typed, whole_literal, written_only,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::texts_proof::{function_names, lemma_argument, lemma_call_value, lemma_one_option};
#[cfg(verus_keep_ghost)]
use super::value::{Ty, Val};
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_call_worth, lemma_called, lemma_calls, made_call};
#[cfg(verus_keep_ghost)]
use crate::form::{Constant, Duration, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, each, plainly, put_in, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::worth;

verus! {

/// A call of `date_part` with its part is one, by the clocks of UTC.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_part_call(first: Term, r: Term, part: DatePart, args: Seq<Term>)
    requires
        first.formal() == call_json("date_part"@, each(args)),
        plainly(first.formal()),
        put_in(first.formal(), "part"@, part.formal(), r.formal()),
    ensures
        plainly(r.formal()),
        const_of(r) is None,
        column_in(r) is None,
        made_call(r, means::Function::DatePart { part, zone: means::Choice::Set("UTC"@) }, args),
{
    function_names!();
    reveal_strlit("part");
    reveal_strlit("zone");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("row");
    lemma_calls("date_part"@, each(args));
    lemma_one_option(first.formal(), "date_part"@, each(args), "part"@, part.formal(), r.formal());
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::DatePart {
        part,
        zone: means::Choice::Set("UTC"@),
    }) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "date_part"@, each(args), x);
        part.lemma_reads();
        reveal(form::function_form);
        reveal(form::date_part_form);
        assert(form::date_part_form(form::readers(deep), r.formal()) is Some);
        assert(opentide_semantics::canonical::get(r.formal(), "zone"@) is None);
        assert(form::word_of::<DatePart>(part.formal()) == Some(part));
    }
}

/// A call of `format_time` with its format is one, by the clocks of UTC.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_format_call(first: Term, r: Term, format: Text, args: Seq<Term>)
    requires
        first.formal() == call_json("format_time"@, each(args)),
        plainly(first.formal()),
        put_in(first.formal(), "format"@, formal::Json::Str(format), r.formal()),
    ensures
        plainly(r.formal()),
        const_of(r) is None,
        column_in(r) is None,
        made_call(
            r,
            means::Function::FormatTime { format, zone: means::Choice::Set("UTC"@) },
            args,
        ),
{
    function_names!();
    reveal_strlit("format");
    reveal_strlit("zone");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("row");
    lemma_calls("format_time"@, each(args));
    lemma_one_option(
        first.formal(),
        "format_time"@,
        each(args),
        "format"@,
        formal::Json::Str(format),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::FormatTime {
        format,
        zone: means::Choice::Set("UTC"@),
    }) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "format_time"@, each(args), x);
        reveal(form::function_form);
        reveal(form::format_time_form);
        assert(form::format_time_form(form::readers(deep), r.formal()) is Some);
        assert(opentide_semantics::canonical::get(r.formal(), "zone"@) is None);
        assert(form::a_format(formal::Json::Str(format)) == Some(format));
    }
}

/// What a part of a time is, and of nothing else.
pub(super) open spec fn part_of(v: Value, part: DatePart) -> Value {
    match one(v) {
        Value::Time(at) => Value::Int(opentide_semantics::function::date_part(at, part, "UTC"@)),
        _ => Value::Missing,
    }
}

/// A function of one value, which gives nothing but of a time.
#[verifier::spinoff_prover]
proof fn lemma_part_value(
    e: Env,
    part: DatePart,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    ensures
        call(
            e,
            means::Function::DatePart { part, zone: means::Choice::Set("UTC"@) },
            seq![v],
            false,
            inner,
        ) == Ok::<Value, Stop>(part_of(v, part)),
{
    lemma_alone(v);
    reveal(call);
    reveal(function);
}

/// The same of a time written out.
#[verifier::spinoff_prover]
proof fn lemma_format_value(
    e: Env,
    format: Text,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    ensures
        call(
            e,
            means::Function::FormatTime { format, zone: means::Choice::Set("UTC"@) },
            seq![v],
            false,
            inner,
        ) == Ok::<Value, Stop>(meaning::named_of(format, v)),
{
    lemma_alone(v);
    reveal(call);
    reveal(function);
}

/// What a function of one value is given.
proof fn lemma_alone(v: Value)
    ensures
        ({
            let given = seq![v].map_values(|v: Value| one(v));
            &&& given =~= seq![one(v)]
            &&& opentide_semantics::function::some_missing(given) == (one(v) is Missing)
            &&& opentide_semantics::function::some_list(given, 0) == (one(v) is List)
        }),
{
    let given = seq![v].map_values(|v: Value| one(v));
    assert(given[0] == one(v));
}

/// What holds of a covered call of a function of dates.
pub(super) proof fn lemma_dated_call(q: Asked, choosing: bool, e: Expr, c: Call)
    requires
        e.says == Says::Call(c),
        has_code(c.name@),
        covered(q, choosing, e),
    ensures
        !(c.kind is Aggregate),
        agrees_date_functions(q, c),
{
    hide(meaning::value);
    hide(meaning::type_of);
    hide(super::fits::agrees_list_functions);
    assert(super::fits::agrees_functions(q, e));
    reveal(agrees_date_functions);
}

/// The argument of a date, converted, at every place that reads the argument.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_dated_argument(
    l: Lower<'_>,
    of: Val,
    read: Val,
    e: Expr,
    c: Call,
    i: int,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        e.says == Says::Call(c),
        has_code(c.name@),
        0 <= i < c.args@.len(),
        gives_expr(l, of, c.args@[i], stands),
        gives_converted(of, Ty::Time, read),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
        agrees_date_value(c.args@[i], meaning::value(q, c.args@[i])),
    ensures
        plainly(read.term.formal()),
        stays_worth(w, read.term, at, meaning::converted(Ty::Time, meaning::value(q, c.args@[i]))),
{
    hide(meaning::value);
    hide(meaning::type_of);
    hide(meaning::converted);
    lemma_argument(l, l, of, e, c, i, stands, q, w, at);
}

/// `DATE_EXTRACT` gives what `meaning` does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_date_extract(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    of: Val,
    read: Val,
    part: DatePart,
    r: Val,
)
    requires
        args.len() == 2,
        gives_expr(l, of, args[1], stands),
        gives_converted(of, Ty::Time, read),
        meaning::text_literal(args[0]) matches Some(s) && meaning::known_part(s) == Some(part),
        r.ty == Ty::Long,
        r.one,
        plainly(r.term.formal()),
        const_of(r.term) is None,
        column_in(r.term) is None,
        made_call(
            r.term,
            means::Function::DatePart { part, zone: means::Choice::Set("UTC"@) },
            seq![read.term],
        ),
    ensures
        gives_call(l, r, "date_extract"@, args, stands),
{
    hide(meaning::value);
    hide(meaning::type_of);
    let cols = cols_of(l.env);
    assert forall|e: Expr| #[trigger] calls(e, "date_extract"@, args) implies gives_expr(
        l,
        r,
        e,
        stands,
    ) by {
        let c = match e.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        lemma_extract_shape(cols, e, c);
        assert(shaped(cols, r, e));
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) ==> {
                &&& stays_worth(w, r.term, at, meaning::value(q, e))
                &&& r.one ==> !(meaning::value(q, e) is List)
            } by {
            if fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) {
                lemma_extract_at(l, args, stands, of, read, part, r, e, c, q, w, at);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_extract_shape(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "date_extract"@,
    ensures
        meaning::type_of(cols, of) == Ty::Long,
        meaning::single(cols, of),
        meaning::text_literal(of) is None,
        whole_literal(of) is None,
{
    function_names!();
}

#[verifier::spinoff_prover]
proof fn lemma_extract_meant(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "date_extract"@,
        c.args@.len() == 2,
        !(c.kind is Aggregate),
    ensures
        meaning::value(q, of) == meaning::date_extract(
            q,
            c,
            meaning::taken_args(c.name@, meaning::values_to(q, of, 2)),
        ),
        meaning::taken_args(c.name@, meaning::values_to(q, of, 2))[1] == meaning::converted(
            Ty::Time,
            meaning::value(q, c.args@[1]),
        ),
{
    function_names!();
    lemma_call_value(q, of, c);
    reveal(meaning::called);
}

#[verifier::spinoff_prover]
proof fn lemma_extract_at(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    of: Val,
    read: Val,
    part: DatePart,
    r: Val,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        args.len() == 2,
        gives_expr(l, of, args[1], stands),
        gives_converted(of, Ty::Time, read),
        meaning::text_literal(args[0]) matches Some(s) && meaning::known_part(s) == Some(part),
        made_call(
            r.term,
            means::Function::DatePart { part, zone: means::Choice::Set("UTC"@) },
            seq![read.term],
        ),
        e.says == Says::Call(c),
        calls(e, "date_extract"@, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, e)),
        !(meaning::value(q, e) is List),
{
    hide(meaning::value);
    hide(meaning::type_of);
    hide(meaning::converted);
    function_names!();
    assert(has_code(c.name@));
    lemma_dated_call(q, stands.choosing, e, c);
    let v = meaning::value(q, c.args@[1]);
    assert(c.args@[1] == args[1] && c.args@[0] == args[0]);
    assert(agrees_date_value(c.args@[1], v)) by {
        reveal(agrees_date_functions);
    }
    lemma_dated_argument(l, of, read, e, c, 1, stands, q, w, at);
    let cv = meaning::converted(Ty::Time, v);
    lemma_extract_meant(q, e, c);
    assert(meaning::written_text(c, 0) == meaning::text_literal(args[0])) by {
        assert(!written_only(c.args@[0])) by {
            assert(meaning::text_literal(args[0]) is Some);
        }
    }
    let got = meaning::value(q, e);
    assert(got == part_of(cv, part));
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
        w,
        r.term,
        here,
        got,
    ) by {
        assert(worth(w, read.term, here, cv));
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(
                w.env,
                means::Function::DatePart { part, zone: means::Choice::Set("UTC"@) },
                seq![cv],
                false,
                inner,
            ) == Ok::<Value, Stop>(got) by {
            lemma_part_value(w.env, part, cv, inner);
        }
        lemma_call_worth(
            w,
            r.term,
            means::Function::DatePart { part, zone: means::Choice::Set("UTC"@) },
            seq![read.term],
            here,
            seq![cv],
            got,
        );
    }
}

/// `DAY_NAME` and `MONTH_NAME` are `format_time` by their format.
pub(super) open spec fn formats(name: Text, format: Text) -> bool {
    ||| name == "day_name"@ && format == "%A"@
    ||| name == "month_name"@ && format == "%B"@
}

/// `DAY_NAME` and `MONTH_NAME` give what `meaning` does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_named(
    l: Lower<'_>,
    name: Text,
    format: Text,
    args: Seq<Expr>,
    stands: Stands,
    of: Val,
    read: Val,
    r: Val,
)
    requires
        formats(name, format),
        args.len() == 1,
        gives_expr(l, of, args[0], stands),
        gives_converted(of, Ty::Time, read),
        r.ty == Ty::Text,
        r.one,
        plainly(r.term.formal()),
        const_of(r.term) is None,
        column_in(r.term) is None,
        made_call(
            r.term,
            means::Function::FormatTime { format, zone: means::Choice::Set("UTC"@) },
            seq![read.term],
        ),
    ensures
        gives_call(l, r, name, args, stands),
{
    hide(meaning::value);
    hide(meaning::type_of);
    let cols = cols_of(l.env);
    assert forall|e: Expr| #[trigger] calls(e, name, args) implies gives_expr(l, r, e, stands) by {
        let c = match e.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        lemma_named_shape(cols, e, c);
        assert(shaped(cols, r, e));
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) ==> {
                &&& stays_worth(w, r.term, at, meaning::value(q, e))
                &&& r.one ==> !(meaning::value(q, e) is List)
            } by {
            if fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) {
                lemma_named_at(l, name, format, args, stands, of, read, r, e, c, q, w, at);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_named_shape(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "day_name"@ || c.name@ == "month_name"@,
    ensures
        meaning::type_of(cols, of) == Ty::Text,
        meaning::single(cols, of),
        meaning::text_literal(of) is None,
        whole_literal(of) is None,
{
    function_names!();
}

#[verifier::spinoff_prover]
proof fn lemma_named_meant(q: Asked, of: Expr, c: Call, format: Text)
    requires
        of.says == Says::Call(c),
        formats(c.name@, format),
        c.args@.len() == 1,
        !(c.kind is Aggregate),
    ensures
        meaning::value(q, of) == meaning::named_of(
            format,
            meaning::converted(Ty::Time, meaning::value(q, c.args@[0])),
        ),
{
    function_names!();
    reveal_strlit("%A");
    reveal_strlit("%B");
    lemma_call_value(q, of, c);
    reveal(meaning::called);
}

#[verifier::spinoff_prover]
proof fn lemma_named_at(
    l: Lower<'_>,
    name: Text,
    format: Text,
    args: Seq<Expr>,
    stands: Stands,
    of: Val,
    read: Val,
    r: Val,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        formats(name, format),
        args.len() == 1,
        gives_expr(l, of, args[0], stands),
        gives_converted(of, Ty::Time, read),
        made_call(
            r.term,
            means::Function::FormatTime { format, zone: means::Choice::Set("UTC"@) },
            seq![read.term],
        ),
        e.says == Says::Call(c),
        calls(e, name, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, e)),
        !(meaning::value(q, e) is List),
{
    hide(meaning::value);
    hide(meaning::type_of);
    hide(meaning::converted);
    function_names!();
    assert(has_code(c.name@));
    lemma_dated_call(q, stands.choosing, e, c);
    let v = meaning::value(q, c.args@[0]);
    assert(c.args@[0] == args[0]);
    assert(agrees_date_value(c.args@[0], v)) by {
        reveal(agrees_date_functions);
    }
    lemma_dated_argument(l, of, read, e, c, 0, stands, q, w, at);
    let cv = meaning::converted(Ty::Time, v);
    lemma_named_meant(q, e, c, format);
    let got = meaning::value(q, e);
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
        w,
        r.term,
        here,
        got,
    ) by {
        assert(worth(w, read.term, here, cv));
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(
                w.env,
                means::Function::FormatTime { format, zone: means::Choice::Set("UTC"@) },
                seq![cv],
                false,
                inner,
            ) == Ok::<Value, Stop>(got) by {
            lemma_format_value(w.env, format, cv, inner);
        }
        lemma_call_worth(
            w,
            r.term,
            means::Function::FormatTime { format, zone: means::Choice::Set("UTC"@) },
            seq![read.term],
            here,
            seq![cv],
            got,
        );
    }
}

// A span that the query writes ------------------------------------------------------
/// Whether a span is one of so many nanoseconds.
pub(super) open spec fn lasts(span: Option<meaning::Span>, of: int) -> bool {
    match span {
        Some(meaning::Span::Clock(n)) => n == of,
        Some(meaning::Span::Days(d)) => d * 86_400_000_000_000 == of,
        _ => false,
    }
}

/// `TO_DATEPERIOD` and `TO_TIMEDURATION` of a span of days or of the clock give
/// what `meaning` does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_span_made(
    l: Lower<'_>,
    name: Text,
    args: Seq<Expr>,
    of: i64,
    r: Val,
    stands: Stands,
)
    requires
        args.len() == 1,
        name == "to_dateperiod"@ || name == "to_timeduration"@,
        args[0].says is Interval || args[0].says is Text,
        agrees_span_text(args[0]) ==> lasts(meaning::span_of(args[0]), of as int),
        gives_constant(r, Constant::Duration(Duration(of)), Ty::Span),
    ensures
        gives_call(l, r, name, args, stands),
{
    hide(meaning::value);
    hide(meaning::type_of);
    let cols = cols_of(l.env);
    assert forall|e: Expr| #[trigger] calls(e, name, args) implies gives_expr(l, r, e, stands) by {
        let c = match e.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        if l.aggs is None && !written_only(e) && typed(cols, e) {
            lemma_span_made_shape(cols, e, c);
            assert(shaped(cols, r, e));
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) ==> {
                &&& stays_worth(w, r.term, at, meaning::value(q, e))
                &&& r.one ==> !(meaning::value(q, e) is List)
            } by {
            if fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) {
                lemma_span_made_meant(q, stands.choosing, e, c, of as int);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_span_made_shape(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "to_dateperiod"@ || c.name@ == "to_timeduration"@,
        typed(cols, of),
    ensures
        meaning::type_of(cols, of) == Ty::Span,
        meaning::single(cols, of),
        meaning::text_literal(of) is None,
        whole_literal(of) is None,
{
    function_names!();
    reveal(agrees_period);
    assert(agrees_period(of));
}

#[verifier::spinoff_prover]
proof fn lemma_span_made_meant(q: Asked, choosing: bool, e: Expr, c: Call, of: int)
    requires
        e.says == Says::Call(c),
        c.name@ == "to_dateperiod"@ || c.name@ == "to_timeduration"@,
        c.args@.len() == 1,
        c.args@[0].says is Interval || c.args@[0].says is Text,
        agrees_span_text(c.args@[0]) ==> lasts(meaning::span_of(c.args@[0]), of),
        covered(q, choosing, e),
    ensures
        meaning::value(q, e) == Value::Duration(of),
{
    hide(meaning::value);
    hide(meaning::type_of);
    function_names!();
    assert(has_code(c.name@));
    assert(super::fits::agrees_functions(q, e));
    assert(agrees_span_text(c.args@[0])) by {
        reveal_with_fuel(everywhere, 1);
        assert(typed(q.cols, e));
        assert(typed(q.cols, c.args@[0]));
    }
    lemma_call_value(q, e, c);
    reveal(meaning::called);
}

} // verus!

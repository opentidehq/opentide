//! The proofs of the functions of dates and spans: `BUCKET`, `DATE_DIFF`,
//! `DATE_EXTRACT`, `DATE_TRUNC`, `DAY_NAME`, `MONTH_NAME`, `TBUCKET`,
//! `TO_DATEPERIOD` and `TO_TIMEDURATION`.

#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Call, Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, date_diff, function, trimmed_end, trimmed_start};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::value_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::term;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{divide, towards_zero};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::inner_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, fold, leading};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_space;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, listed, one, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, DateCount, DatePart, DateUnit, Quotient, Word as _};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::compared_proof::lemma_text_value;
#[cfg(verus_keep_ghost)]
use super::dates::Counted;
#[cfg(verus_keep_ghost)]
use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::expr_proof::{lemma_blanks, lemma_digits_lead};
#[cfg(verus_keep_ghost)]
use super::fits::{
    agrees_date_format, agrees_date_functions, agrees_date_parse, agrees_date_value,
    agrees_difference, agrees_instant, agrees_period, agrees_truncation, calls, cols_of, column_in,
    const_of, counts_fit, covered, everywhere, fits, fixed_span, gives_call, gives_constant,
    gives_converted, gives_expr, has_code, instant, keeps, of_32_bits, shaped, spans, steady,
    typed, whole_literal, written_only,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::once::{held_as, holding, lemma_held, premises};
#[cfg(verus_keep_ghost)]
use super::texts_proof::{
    function_names, lemma_argument, lemma_call_of_ones, lemma_call_value, lemma_choose_one,
    lemma_one_option, lemma_two_to,
};
#[cfg(verus_keep_ghost)]
use super::value::{Length, Ty, Val};
#[cfg(verus_keep_ghost)]
use crate::called::{
    lemma_call_gives, lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Constant, Duration, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::form::{Op, Predicate};
#[cfg(verus_keep_ghost)]
use crate::made::constant_says;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::lemma_amount;
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, cases_say, compares, each, each_says, lemma_usual, plainly, put_in,
    says, says_function, says_term, terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::lemma_constant_worth;
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_all_tells, lemma_tests_tell, one_meets, plain, tells, tests, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::OnFail;

verus! {

/// The number of a span's text, with its sign: `-3` of `"-3 days"`.
pub open spec fn signed_count(negative: bool, count: Text) -> int {
    if negative {
        -(digits_value(count) as int)
    } else {
        digits_value(count) as int
    }
}

/// The text `yyyy` is four `y`.
pub proof fn lemma_yyyy()
    ensures
        "yyyy"@ == seq!['y', 'y', 'y', 'y'],
{
    reveal_strlit("yyyy");
    assert("yyyy"@ =~= seq!['y', 'y', 'y', 'y']);
}

/// Whether a format has a quote: `meaning::module_format` has no word for what
/// stands between quotes, and the lowering has.
pub open spec fn quoted(f: Text) -> bool {
    exists|i: int| 0 <= i < f.len() && #[trigger] f[i] == '\''
}

/// What `meaning::module_format` says of a run of `n` letters or marks `c`
/// that starts a format, before the rest of it.
pub open spec fn format_piece(f: Text, c: char, n: nat) -> Option<Text> {
    let letter = ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z');
    if c == 'y' && n == 4 {
        Some("%Y"@)
    } else if c == 'M' && n == 2 {
        Some("%m"@)
    } else if c == 'd' && n == 2 {
        Some("%d"@)
    } else if c == 'H' && n == 2 {
        Some("%H"@)
    } else if c == 'm' && n == 2 {
        Some("%M"@)
    } else if c == 's' && n == 2 {
        Some("%S"@)
    } else if c == 'S' && n == 3 {
        Some("%3f"@)
    } else if letter || c == '\'' || c == '[' || c == ']' || c == '{' || c == '}' || c == '#' {
        None
    } else if c == '%' {
        Some(Seq::new(2 * n, |i: int| '%'))
    } else {
        Some(f.take(n as int))
    }
}

/// A format is its first run and the rest.
pub proof fn lemma_format_step(f: Text)
    requires
        f.len() > 0,
    ensures
        ({
            let n = meaning::run(f, f[0]);
            &&& 1 <= n <= f.len()
            &&& meaning::module_format(f) == match (
                format_piece(f, f[0], n),
                meaning::module_format(f.skip(n as int)),
            ) {
                (Some(made), Some(rest)) => Some(made + rest),
                _ => None,
            }
        }),
{
    reveal_strlit("%Y");
    reveal_strlit("%m");
    reveal_strlit("%d");
    reveal_strlit("%H");
    reveal_strlit("%M");
    reveal_strlit("%S");
    reveal_strlit("%3f");
    assert(meaning::run(f, f[0]) >= 1);
    meaning::run_within(f, f[0]);
    reveal(meaning::module_format);
}

/// A run that stops where the text ends or has another character is as long as
/// its letters.
pub proof fn lemma_run_is(s: Text, c: char, n: nat)
    requires
        n <= s.len(),
        forall|k: int| 0 <= k < n ==> #[trigger] s[k] == c,
        n < s.len() ==> s[n as int] != c,
    ensures
        meaning::run(s, c) == n,
    decreases n,
{
    if n > 0 {
        let t = s.skip(1);
        assert forall|k: int| 0 <= k < n - 1 implies #[trigger] t[k] == c by {
            assert(t[k] == s[k + 1]);
        }
        if n - 1 < t.len() {
            assert(t[(n - 1) as int] == s[n as int]);
        }
        lemma_run_is(t, c, (n - 1) as nat);
    } else if s.len() > 0 {
        assert(s[0] != c);
    }
}

/// A text whose blanks end at a place is the rest once they are stripped, by any
/// test that finds the blanks.
proof fn lemma_blanks_any(s: Text, n: int)
    requires
        0 <= n <= s.len(),
        forall|i: int| 0 <= i < n ==> unicode_space(#[trigger] s[i]),
        n < s.len() ==> !unicode_space(s[n]),
    ensures
        forall|blank: spec_fn(char) -> bool|
            (forall|c: char| #[trigger] blank(c) == unicode_space(c)) ==> #[trigger] trimmed_start(
                s,
                blank,
            ) == s.skip(n),
{
    assert forall|blank: spec_fn(char) -> bool|
        (forall|c: char| #[trigger] blank(c) == unicode_space(c)) implies #[trigger] trimmed_start(
        s,
        blank,
    ) == s.skip(n) by {
        lemma_blanks(s, n, blank);
    }
}

/// What a span in a text is, by where its sign, its number and its unit start:
/// a text with no blank at its end. `meaning::span_text` strips the blanks,
/// takes a `-` or a `+` before the number, reads the digits that follow and
/// then the unit.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_span_text_signed(s: Text, start: int, from: int, cut: int, unit: int)
    requires
        0 <= start <= from <= cut <= unit <= s.len(),
        s.len() > 0 ==> !unicode_space(s.last()),
        forall|i: int| 0 <= i < start ==> unicode_space(#[trigger] s[i]),
        start < s.len() ==> !unicode_space(s[start]),
        from == start || (from == start + 1 && (s[start] == '-' || s[start] == '+')),
        from == start && start < s.len() ==> !(s[start] == '-' || s[start] == '+'),
        forall|i: int| from <= i < cut ==> '0' <= #[trigger] s[i] <= '9',
        cut < s.len() ==> !('0' <= s[cut] <= '9'),
        forall|i: int| cut <= i < unit ==> unicode_space(#[trigger] s[i]),
        unit < s.len() ==> !unicode_space(s[unit]),
    ensures
        cut > from ==> meaning::span_text(s) == meaning::span_parts(
            signed_count(from > start && s[start] == '-', s.subrange(from, cut)),
            s.skip(unit),
        ),
        cut == from ==> meaning::span_text(s) is None,
{
    let rest = s.skip(start);
    lemma_blanks_any(s, start);
    assert(trimmed_end(rest, |c: char| unicode_space(c)) == rest) by {
        if rest.len() > 0 {
            assert(rest.last() == s.last());
        }
    }
    if start < s.len() {
        assert(rest[0] == s[start]);
    }
    let signed = rest.len() > 0 && (rest[0] == '-' || rest[0] == '+');
    assert(signed == (from > start));
    let number = if signed {
        rest.skip(1)
    } else {
        rest
    };
    assert(number =~= s.skip(from));
    let many = cut - from;
    assert forall|i: int| 0 <= i < many implies '0' <= #[trigger] number[i] <= '9' by {
        assert(number[i] == s[from + i]);
    }
    if cut < s.len() {
        assert(number[many] == s[cut]);
    }
    lemma_digits_lead(number, many);
    if many == 0 {
        return;
    }
    let after = number.skip(many);
    assert(after =~= s.skip(cut));
    assert forall|i: int| 0 <= i < unit - cut implies unicode_space(#[trigger] after[i]) by {
        assert(after[i] == s[cut + i]);
    }
    if unit < s.len() {
        assert(after[unit - cut] == s[unit]);
    }
    lemma_blanks_any(after, unit - cut);
    assert(after.skip(unit - cut) =~= s.skip(unit));
    assert(number.take(many) =~= s.subrange(from, cut));
}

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
    state: Lower<'_>,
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
        keeps(l, state),
        gives_expr(state, of, c.args@[i], stands),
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
    // `gives_converted` asks for the text of a text.
    lemma_text_value(q, c.args@[i]);
    lemma_argument(l, state, of, e, c, i, stands, q, w, at);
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
    lemma_dated_argument(l, l, of, read, e, c, 1, stands, q, w, at);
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
    lemma_dated_argument(l, l, of, read, e, c, 0, stands, q, w, at);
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

// DATE_FORMAT ------------------------------------------------------------------------
/// The arguments of a call of `DATE_FORMAT`, by the format that the lowering
/// makes of them and the date it reads: `DATE_FORMAT(d)`, or
/// `DATE_FORMAT("yyyy-MM-dd", d)` with no quote, whose format `meaning` says.
pub open spec fn formats_date(args: Seq<Expr>, of: Expr, format: Text) -> bool {
    ||| args.len() == 1 && args[0] == of && format == "%Y-%m-%dT%H:%M:%S.%3fZ"@
    ||| args.len() == 2 && args[1] == of && meaning::text_literal(args[0]) is Some && (!quoted(
        meaning::text_literal(args[0])->0,
    ) ==> meaning::module_format(meaning::text_literal(args[0])->0) == Some(format))
}

/// What `meaning` gives for a date and a format, and what the module's
/// `format_time` of the converted date gives, are one answer where the date is
/// not a list whose one value is a text.
proof fn lemma_format_same(format: Text, v: Value)
    requires
        !(v is List) || !(one(v) is Str),
    ensures
        meaning::named_of(format, meaning::converted(Ty::Time, v)) == match meaning::converted(
            Ty::Time,
            one(v),
        ) {
            Value::Time(at) => Value::Str(
                opentide_semantics::dated::format_time(format, "UTC"@, at),
            ),
            _ => Value::Missing,
        },
{
    reveal(meaning::converted);
}

#[verifier::spinoff_prover]
proof fn lemma_date_format_shape(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "date_format"@,
    ensures
        meaning::type_of(cols, of) == Ty::Text,
        meaning::single(cols, of),
        meaning::text_literal(of) is None,
        whole_literal(of) is None,
{
    function_names!();
}

#[verifier::spinoff_prover]
proof fn lemma_date_format_meant(q: Asked, of: Expr, c: Call, format: Text)
    requires
        of.says == Says::Call(c),
        c.name@ == "date_format"@,
        c.args@.len() == 1 || c.args@.len() == 2,
        formats_date(c.args@, c.args@[c.args@.len() - 1], format),
        c.args@.len() == 2 ==> !quoted(meaning::text_literal(c.args@[0])->0),
        !(c.kind is Aggregate),
    ensures
        meaning::value(q, of) == match meaning::converted(
            Ty::Time,
            one(meaning::value(q, c.args@[c.args@.len() - 1])),
        ) {
            Value::Time(at) => Value::Str(
                opentide_semantics::dated::format_time(format, "UTC"@, at),
            ),
            _ => Value::Missing,
        },
{
    function_names!();
    reveal_strlit("%Y-%m-%dT%H:%M:%S.%3fZ");
    lemma_call_value(q, of, c);
    reveal(meaning::called);
    let values = meaning::values_to(q, of, c.args@.len());
    assert(values.last() == meaning::value(q, c.args@[c.args@.len() - 1]));
    if c.args@.len() == 2 {
        assert(meaning::written(c, 0) is Some);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_date_format_at(
    l: Lower<'_>,
    args: Seq<Expr>,
    format: Text,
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
        formats_date(args, args[args.len() - 1], format),
        args.len() == 1 || args.len() == 2,
        gives_expr(l, of, args[args.len() - 1], stands),
        gives_converted(of, Ty::Time, read),
        made_call(
            r.term,
            means::Function::FormatTime { format, zone: means::Choice::Set("UTC"@) },
            seq![read.term],
        ),
        e.says == Says::Call(c),
        calls(e, "date_format"@, args),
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
    let last = args.len() - 1;
    let v = meaning::value(q, c.args@[last]);
    assert(c.args@[last] == args[last]);
    assert(agrees_date_format(q, c)) by {
        reveal(agrees_date_functions);
    }
    assert(agrees_date_value(c.args@[last], v));
    lemma_dated_argument(l, l, of, read, e, c, last, stands, q, w, at);
    let cv = meaning::converted(Ty::Time, v);
    if args.len() == 2 {
        assert(meaning::is_value_argument(args[0]));
        assert(meaning::written_text(c, 0) == meaning::text_literal(c.args@[0]));
    }
    lemma_date_format_meant(q, e, c, format);
    lemma_format_same(format, v);
    let got = meaning::value(q, e);
    assert(got == meaning::named_of(format, cv));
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

/// `DATE_FORMAT` gives what `meaning` does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_date_format(
    l: Lower<'_>,
    args: Seq<Expr>,
    format: Text,
    stands: Stands,
    of: Val,
    read: Val,
    r: Val,
)
    requires
        args.len() == 1 || args.len() == 2,
        formats_date(args, args[args.len() - 1], format),
        gives_expr(l, of, args[args.len() - 1], stands),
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
        gives_call(l, r, "date_format"@, args, stands),
{
    hide(meaning::value);
    hide(meaning::type_of);
    hide(covered);
    hide(fits);
    hide(steady);
    hide(typed);
    let cols = cols_of(l.env);
    assert forall|e: Expr| #[trigger] calls(e, "date_format"@, args) implies gives_expr(
        l,
        r,
        e,
        stands,
    ) by {
        let c = match e.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        lemma_date_format_shape(cols, e, c);
        assert(shaped(cols, r, e));
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) implies {
            &&& stays_worth(w, r.term, at, meaning::value(q, e))
            &&& r.one ==> !(meaning::value(q, e) is List)
        } by {
            lemma_date_format_at(l, args, format, stands, of, read, r, e, c, q, w, at);
        }
        assert(super::fits::worth_of(l, r, e, stands));
    }
}

// DATE_PARSE -------------------------------------------------------------------------
/// The arguments of a call of `DATE_PARSE`, by the format that the lowering
/// makes of them: the year is said, and the format is `meaning`'s where it has
/// no quote.
pub open spec fn formats_parse(args: Seq<Expr>, format: Text) -> bool {
    &&& args.len() == 2
    &&& meaning::text_literal(args[0]) is Some
    &&& meaning::says_year(meaning::text_literal(args[0])->0)
    &&& !quoted(meaning::text_literal(args[0])->0) ==> meaning::module_format(
        meaning::text_literal(args[0])->0,
    ) == Some(format)
}

/// A call of `parse_time` with its format is one, by the clocks of UTC, and
/// gives `missing` for a text it does not read.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_parse_call(first: Term, r: Term, format: Text, args: Seq<Term>)
    requires
        first.formal() == call_json("parse_time"@, each(args)),
        plainly(first.formal()),
        put_in(first.formal(), "format"@, formal::Json::Str(format), r.formal()),
    ensures
        plainly(r.formal()),
        const_of(r) is None,
        column_in(r) is None,
        made_call(
            r,
            means::Function::ParseTime {
                format,
                zone: means::Choice::Set("UTC"@),
                on_fail: means::Choice::Set(OnFail::Missing),
            },
            args,
        ),
{
    function_names!();
    reveal_strlit("format");
    reveal_strlit("zone");
    reveal_strlit("on_fail");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("row");
    lemma_calls("parse_time"@, each(args));
    lemma_one_option(
        first.formal(),
        "parse_time"@,
        each(args),
        "format"@,
        formal::Json::Str(format),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::ParseTime {
        format,
        zone: means::Choice::Set("UTC"@),
        on_fail: means::Choice::Set(OnFail::Missing),
    }) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "parse_time"@, each(args), x);
        reveal(form::function_form);
        reveal(form::parse_time_form);
        assert(form::parse_time_form(form::readers(deep), r.formal()) is Some);
        assert(opentide_semantics::canonical::get(r.formal(), "zone"@) is None);
        assert(opentide_semantics::canonical::get(r.formal(), "on_fail"@) is None);
        assert(form::a_read_format(formal::Json::Str(format)) == Some(format));
    }
}

/// What the module's `parse_time` gives for the value of a text.
proof fn lemma_parse_value(
    e: Env,
    format: Text,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        one(v) is Str || one(v) is Missing || one(v) is List,
    ensures
        call(
            e,
            means::Function::ParseTime {
                format,
                zone: means::Choice::Set("UTC"@),
                on_fail: means::Choice::Set(OnFail::Missing),
            },
            seq![v],
            false,
            inner,
        ) == Ok::<Value, Stop>(
            match one(v) {
                Value::Str(s) => match opentide_semantics::dated::parse_time(format, "UTC"@, s) {
                    Some(at) => opentide_semantics::number::time(at),
                    None => Value::Missing,
                },
                _ => Value::Missing,
            },
        ),
{
    lemma_alone(v);
    reveal(call);
    reveal(function);
}

#[verifier::spinoff_prover]
proof fn lemma_date_parse_shape(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "date_parse"@,
    ensures
        meaning::type_of(cols, of) == Ty::Time,
        meaning::single(cols, of),
        meaning::text_literal(of) is None,
        whole_literal(of) is None,
{
    function_names!();
}

#[verifier::spinoff_prover]
proof fn lemma_date_parse_meant(q: Asked, of: Expr, c: Call, format: Text)
    requires
        of.says == Says::Call(c),
        c.name@ == "date_parse"@,
        formats_parse(c.args@, format),
        meaning::module_format(meaning::text_literal(c.args@[0])->0) == Some(format),
        !(c.kind is Aggregate),
    ensures
        meaning::value(q, of) == match one(meaning::value(q, c.args@[1])) {
            Value::Str(s) => match opentide_semantics::dated::parse_time(format, "UTC"@, s) {
                Some(at) => opentide_semantics::number::time(at),
                None => Value::Missing,
            },
            _ => Value::Missing,
        },
{
    function_names!();
    lemma_call_value(q, of, c);
    reveal(meaning::called);
    assert(meaning::is_value_argument(c.args@[0]));
    assert(meaning::written_text(c, 0) == meaning::text_literal(c.args@[0]));
    let values = meaning::values_to(q, of, c.args@.len());
    assert(values[1] == meaning::value(q, c.args@[1]));
}

#[verifier::spinoff_prover]
proof fn lemma_date_parse_at(
    l: Lower<'_>,
    args: Seq<Expr>,
    format: Text,
    stands: Stands,
    of: Val,
    r: Val,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        formats_parse(args, format),
        gives_expr(l, of, args[1], stands),
        made_call(
            r.term,
            means::Function::ParseTime {
                format,
                zone: means::Choice::Set("UTC"@),
                on_fail: means::Choice::Set(OnFail::Missing),
            },
            seq![of.term],
        ),
        e.says == Says::Call(c),
        calls(e, "date_parse"@, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, e)),
        !(meaning::value(q, e) is List),
{
    hide(meaning::value);
    hide(meaning::type_of);
    function_names!();
    assert(has_code(c.name@));
    lemma_dated_call(q, stands.choosing, e, c);
    assert(c.args@[1] == args[1]);
    assert(agrees_date_parse(q, c)) by {
        reveal(agrees_date_functions);
    }
    let v = meaning::value(q, c.args@[1]);
    lemma_argument(l, l, of, e, c, 1, stands, q, w, at);
    assert(meaning::is_value_argument(c.args@[0]));
    assert(meaning::written_text(c, 0) == meaning::text_literal(c.args@[0]));
    lemma_date_parse_meant(q, e, c, format);
    let got = meaning::value(q, e);
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
        w,
        r.term,
        here,
        got,
    ) by {
        assert(worth(w, of.term, here, v));
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(
                w.env,
                means::Function::ParseTime {
                    format,
                    zone: means::Choice::Set("UTC"@),
                    on_fail: means::Choice::Set(OnFail::Missing),
                },
                seq![v],
                false,
                inner,
            ) == Ok::<Value, Stop>(got) by {
            lemma_parse_value(w.env, format, v, inner);
        }
        lemma_call_worth(
            w,
            r.term,
            means::Function::ParseTime {
                format,
                zone: means::Choice::Set("UTC"@),
                on_fail: means::Choice::Set(OnFail::Missing),
            },
            seq![of.term],
            here,
            seq![v],
            got,
        );
    }
}

/// `DATE_PARSE` gives what `meaning` does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_date_parse(
    l: Lower<'_>,
    args: Seq<Expr>,
    format: Text,
    stands: Stands,
    of: Val,
    r: Val,
)
    requires
        formats_parse(args, format),
        gives_expr(l, of, args[1], stands),
        r.ty == Ty::Time,
        r.one,
        plainly(r.term.formal()),
        const_of(r.term) is None,
        column_in(r.term) is None,
        made_call(
            r.term,
            means::Function::ParseTime {
                format,
                zone: means::Choice::Set("UTC"@),
                on_fail: means::Choice::Set(OnFail::Missing),
            },
            seq![of.term],
        ),
    ensures
        gives_call(l, r, "date_parse"@, args, stands),
{
    hide(meaning::value);
    hide(meaning::type_of);
    let cols = cols_of(l.env);
    assert forall|e: Expr| #[trigger] calls(e, "date_parse"@, args) implies gives_expr(
        l,
        r,
        e,
        stands,
    ) by {
        let c = match e.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        lemma_date_parse_shape(cols, e, c);
        assert(shaped(cols, r, e));
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) ==> {
                &&& stays_worth(w, r.term, at, meaning::value(q, e))
                &&& r.one ==> !(meaning::value(q, e) is List)
            } by {
            if fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) {
                lemma_date_parse_at(l, args, format, stands, of, r, e, c, q, w, at);
            }
        }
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
        lasts(meaning::span_of(args[0]), of as int),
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
        assert(super::fits::worth_of(l, r, e, stands));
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
        lasts(meaning::span_of(c.args@[0]), of),
        covered(q, choosing, e),
    ensures
        meaning::value(q, e) == Value::Duration(of),
{
    hide(meaning::value);
    hide(meaning::type_of);
    function_names!();
    assert(has_code(c.name@));
    assert(super::fits::agrees_functions(q, e));
    lemma_call_value(q, e, c);
    reveal(meaning::called);
}

// DATE_DIFF -------------------------------------------------------------------------
/// The unit that a module names by a word.
pub(super) open spec fn date_unit(word: Text) -> Option<DateUnit> {
    if word == "second"@ {
        Some(DateUnit::Second)
    } else if word == "minute"@ {
        Some(DateUnit::Minute)
    } else if word == "hour"@ {
        Some(DateUnit::Hour)
    } else if word == "day"@ {
        Some(DateUnit::Day)
    } else if word == "week"@ {
        Some(DateUnit::Week)
    } else if word == "month"@ {
        Some(DateUnit::Month)
    } else if word == "year"@ {
        Some(DateUnit::Year)
    } else {
        None
    }
}

/// The whole units passed from one time to another.
pub(super) open spec fn passed_units(a: int, b: int, unit: DateUnit) -> int {
    date_diff(a, b, unit, DateCount::Elapsed, "UTC"@)
}

/// What a way of counting finds between two times, before `integer` cuts it.
pub(super) open spec fn count_of(counted: Counted, a: int, b: int) -> int {
    match counted {
        Counted::Shorter(of) => towards_zero(b - a, of as int),
        Counted::Passed(word, _) => passed_units(a, b, date_unit(word@)->0),
        Counted::Quarters => towards_zero(passed_units(a, b, DateUnit::Month), 3),
    }
}

/// Whether a way of counting is that of a unit, given in lower case.
pub(super) open spec fn counts(counted: Counted, unit: Text) -> bool {
    &&& forall|s: Text, a: int, b: int|
        fold(Case::Ascii, s) == unit ==> #[trigger] meaning::diff_count(s, a, b) == Some(
            count_of(counted, a, b),
        )
    &&& countable_way(counted)
}

/// What holds of every way of counting: a span short enough that what 64 bits
/// cannot hold the count of an `integer` cannot either, and a unit of a module,
/// which may have more than an `integer` holds where it is the second.
pub(super) open spec fn countable_way(counted: Counted) -> bool {
    &&& counted matches Counted::Shorter(of) ==> 0 < of <= 1_000_000
    &&& counted matches Counted::Passed(word, large) ==> date_unit(word@) is Some && (!large ==> !(
    date_unit(word@) == Some(DateUnit::Second)))
}

/// Whether there may be more of a unit than an `integer` holds.
pub(super) open spec fn may_overflow(counted: Counted) -> bool {
    counted is Shorter || counted matches Counted::Passed(_, true)
}

/// What the two terms of a `DATE_DIFF` count of two values.
pub(super) open spec fn differed(counted: Counted, x: Value, y: Value) -> Value {
    match (one(x), one(y)) {
        (Value::Time(a), Value::Time(b)) => meaning::narrow(
            Ty::Int,
            Value::Int(count_of(counted, a, b)),
        ),
        _ => Value::Missing,
    }
}

/// The values the terms of a `DATE_DIFF` count right: times, and, of a unit
/// that is not cut to 32 bits, times of which an `integer` holds the count.
pub(super) open spec fn countable(counted: Counted, x: Value, y: Value) -> bool {
    &&& instant(x) && instant(y)
    &&& !may_overflow(counted) ==> (match (one(x), one(y)) {
        (Value::Time(a), Value::Time(b)) => counts_fit(a, b),
        _ => true,
    })
}

/// What the terms count before `integer` cuts it.
pub(super) open spec fn uncut(counted: Counted, x: Value, y: Value) -> Value {
    match counted {
        Counted::Shorter(of) => quotient(apart(x, y), of as int),
        Counted::Passed(word, _) => elapsed(date_unit(word@)->0, x, y),
        Counted::Quarters => thirds(elapsed(DateUnit::Month, x, y)),
    }
}

/// A third of a count of months.
pub(super) open spec fn thirds(months: Value) -> Value {
    quotient(months, 3)
}

/// The count that is cut where it may be too much, and left where it cannot
/// be, is what [`differed`] says.
pub(super) proof fn lemma_counted(counted: Counted, large: bool, x: Value, y: Value)
    requires
        countable_way(counted),
        countable(counted, x, y),
        counted matches Counted::Shorter(_) ==> large,
        counted matches Counted::Passed(_, l) ==> large == l,
        counted is Quarters ==> !large,
    ensures
        large ==> (uncut(counted, x, y) is Int || uncut(counted, x, y) is Missing)
            && meaning::narrow(Ty::Int, uncut(counted, x, y)) == differed(counted, x, y),
        !large ==> uncut(counted, x, y) == differed(counted, x, y),
{
    if let (Value::Time(a), Value::Time(b)) = (one(x), one(y)) {
        match counted {
            Counted::Shorter(of) => {
                if !opentide_semantics::text::fits(b - a) {
                    lemma_far(b - a, of as int);
                } else {
                    lemma_within_64(b - a, of as int);
                }
            },
            Counted::Passed(word, _) => {
                if !large {
                    assert(counts_fit(a, b));
                }
            },
            Counted::Quarters => {
                assert(counts_fit(a, b));
                lemma_within_64(passed_units(a, b, DateUnit::Month), 3);
            },
        }
    }
}

/// A part of a number of 64 bits has 64 bits.
pub(super) proof fn lemma_within_64(n: int, of: int)
    requires
        opentide_semantics::text::fits(n),
        0 < of,
    ensures
        opentide_semantics::text::fits(towards_zero(n, of)),
{
    let m = if n < 0 {
        -n
    } else {
        n
    };
    let d = opentide_semantics::number::down(m, of);
    assert(0 <= d <= m) by (nonlinear_arith)
        requires
            m >= 0,
            0 < of,
            d == m / of,
    ;
}

/// A span written as a constant is that span.
pub(super) proof fn lemma_span_constant(w: World, r: Term, of: i64, at: Scope)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Duration(Duration(of)).says(),
                v,
            )),
    ensures
        worth(w, r, at, Value::Duration(of as int)),
{
    lemma_constant_worth(w, Constant::Duration(Duration(of)), r, at);
}

/// The words of the units are not one another's.
pub(super) proof fn lemma_units()
    ensures
        date_unit("second"@) == Some(DateUnit::Second),
        date_unit("minute"@) == Some(DateUnit::Minute),
        date_unit("hour"@) == Some(DateUnit::Hour),
        date_unit("day"@) == Some(DateUnit::Day),
        date_unit("week"@) == Some(DateUnit::Week),
        date_unit("month"@) == Some(DateUnit::Month),
        date_unit("year"@) == Some(DateUnit::Year),
{
    reveal_strlit("second");
    reveal_strlit("minute");
    reveal_strlit("hour");
    reveal_strlit("day");
    reveal_strlit("week");
    reveal_strlit("month");
    reveal_strlit("year");
}

/// The ways of counting that [`super::dates::counted`] gives a spelling.
pub(super) open spec fn spelled(way: Counted, unit: Text) -> bool {
    if unit == "nanosecond"@ || unit == "nanoseconds"@ || unit == "ns"@ {
        way == Counted::Shorter(1)
    } else if unit == "microsecond"@ || unit == "microseconds"@ || unit == "mcs"@ {
        way == Counted::Shorter(1_000)
    } else if unit == "millisecond"@ || unit == "milliseconds"@ || unit == "ms"@ {
        way == Counted::Shorter(1_000_000)
    } else if unit == "second"@ || unit == "seconds"@ || unit == "ss"@ || unit == "s"@ {
        way == Counted::Passed("second", true)
    } else if unit == "minute"@ || unit == "minutes"@ || unit == "mi"@ || unit == "n"@ {
        way == Counted::Passed("minute", false)
    } else if unit == "hour"@ || unit == "hours"@ || unit == "hh"@ {
        way == Counted::Passed("hour", false)
    } else if unit == "day"@ || unit == "days"@ || unit == "dd"@ || unit == "d"@ {
        way == Counted::Passed("day", false)
    } else if unit == "week"@ || unit == "weeks"@ || unit == "wk"@ || unit == "ww"@ {
        way == Counted::Passed("week", false)
    } else if unit == "month"@ || unit == "months"@ || unit == "mm"@ || unit == "m"@ {
        way == Counted::Passed("month", false)
    } else if unit == "year"@ || unit == "years"@ || unit == "yyyy"@ || unit == "yy"@ {
        way == Counted::Passed("year", false)
    } else if unit == "quarter"@ || unit == "quarters"@ || unit == "qq"@ || unit == "q"@ {
        way == Counted::Quarters
    } else {
        false
    }
}

/// Each spelling counts what `meaning` does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_counts(way: Counted, unit: Text)
    requires
        spelled(way, unit),
    ensures
        counts(way, unit),
{
    lemma_units();
    reveal_strlit("year");
    reveal_strlit("years");
    reveal_strlit("yyyy");
    reveal_strlit("yy");
    reveal_strlit("quarter");
    reveal_strlit("quarters");
    reveal_strlit("qq");
    reveal_strlit("q");
    reveal_strlit("month");
    reveal_strlit("months");
    reveal_strlit("mm");
    reveal_strlit("m");
    reveal_strlit("week");
    reveal_strlit("weeks");
    reveal_strlit("wk");
    reveal_strlit("ww");
    reveal_strlit("day");
    reveal_strlit("days");
    reveal_strlit("dd");
    reveal_strlit("d");
    reveal_strlit("dayofyear");
    reveal_strlit("dy");
    reveal_strlit("y");
    reveal_strlit("weekday");
    reveal_strlit("weekdays");
    reveal_strlit("dw");
    reveal_strlit("hour");
    reveal_strlit("hours");
    reveal_strlit("hh");
    reveal_strlit("minute");
    reveal_strlit("minutes");
    reveal_strlit("mi");
    reveal_strlit("n");
    reveal_strlit("second");
    reveal_strlit("seconds");
    reveal_strlit("ss");
    reveal_strlit("s");
    reveal_strlit("millisecond");
    reveal_strlit("milliseconds");
    reveal_strlit("ms");
    reveal_strlit("microsecond");
    reveal_strlit("microseconds");
    reveal_strlit("mcs");
    reveal_strlit("nanosecond");
    reveal_strlit("nanoseconds");
    reveal_strlit("ns");
    assert forall|s: Text, a: int, b: int|
        fold(Case::Ascii, s) == unit implies #[trigger] meaning::diff_count(s, a, b) == Some(
        count_of(way, a, b),
    ) by {}
}

/// A call of `subtract` is one.
pub(super) proof fn lemma_subtract_call(r: Term, args: Seq<Term>)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(args),
                xs,
            ) && says_function(call_json("subtract"@, each(args)), f)),
    ensures
        made_call(r, means::Function::Subtract, args),
{
    function_names!();
    reveal_strlit("add");
    reveal_strlit("lower");
    reveal_strlit("upper");
    reveal_strlit("capture");
    reveal_strlit("join");
    reveal_strlit("truncate");
    reveal_strlit("cast");
    reveal_strlit("subtract");
    reveal_strlit("call");
    reveal_strlit("args");
    lemma_calls("subtract"@, each(args));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == means::Function::Subtract && terms_say(
        each(args),
        xs,
    )) by {
        reveal(says_function);
        reveal(form::function_form);
    }
}

/// A call of `divide` that cuts toward zero is one.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_divide_call(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("divide"@, each(args)),
        plainly(first.formal()),
        put_in(first.formal(), "result"@, formal::Json::Str("truncate"@), r.formal()),
    ensures
        plainly(r.formal()),
        get(r.formal(), "const"@) is None,
        get(r.formal(), "field"@) is None,
        made_call(
            r,
            means::Function::Divide { result: means::Choice::Set(Quotient::Truncate) },
            args,
        ),
{
    function_names!();
    reveal_strlit("result");
    reveal_strlit("truncate");
    reveal_strlit("real");
    reveal_strlit("floor");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("row");
    lemma_calls("divide"@, each(args));
    lemma_one_option(
        first.formal(),
        "divide"@,
        each(args),
        "result"@,
        formal::Json::Str("truncate"@),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Divide {
        result: means::Choice::Set(Quotient::Truncate),
    }) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "divide"@, each(args), x);
        reveal(form::function_form);
        reveal(form::divide_form);
        assert(form::divide_form(form::readers(deep), r.formal()) is Some);
        assert(Quotient::Truncate.word() == value_of(formal::Json::Str("truncate"@)));
        assert(form::word_of::<Quotient>(formal::Json::Str("truncate"@)) == Some(
            Quotient::Truncate,
        ));
    }
}

/// A call of `date_diff` with its unit, counting whole units, is one.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_diff_call(
    first: Term,
    second: Term,
    r: Term,
    word: Text,
    unit: DateUnit,
    args: Seq<Term>,
)
    requires
        first.formal() == call_json("date_diff"@, each(args)),
        plainly(first.formal()),
        date_unit(word) == Some(unit),
        put_in(first.formal(), "unit"@, formal::Json::Str(word), second.formal()),
        put_in(second.formal(), "count"@, formal::Json::Str("elapsed"@), r.formal()),
    ensures
        plainly(r.formal()),
        get(r.formal(), "const"@) is None,
        get(r.formal(), "field"@) is None,
        made_call(
            r,
            means::Function::DateDiff {
                unit,
                count: DateCount::Elapsed,
                zone: means::Choice::Set("UTC"@),
            },
            args,
        ),
{
    function_names!();
    reveal_strlit("unit");
    reveal_strlit("count");
    reveal_strlit("zone");
    reveal_strlit("elapsed");
    reveal_strlit("boundaries");
    reveal_strlit("second");
    reveal_strlit("minute");
    reveal_strlit("hour");
    reveal_strlit("day");
    reveal_strlit("week");
    reveal_strlit("month");
    reveal_strlit("year");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("row");
    lemma_calls("date_diff"@, each(args));
    lemma_one_option(
        first.formal(),
        "date_diff"@,
        each(args),
        "unit"@,
        formal::Json::Str(word),
        second.formal(),
    );
    lemma_option(
        second.formal(),
        "date_diff"@,
        each(args),
        "count"@,
        formal::Json::Str("elapsed"@),
        r.formal(),
    );
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::DateDiff {
        unit,
        count: DateCount::Elapsed,
        zone: means::Choice::Set("UTC"@),
    }) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "date_diff"@, each(args), x);
        reveal(form::function_form);
        reveal(form::date_diff_form);
        assert(form::date_diff_form(form::readers(deep), r.formal()) is Some);
        assert(get(r.formal(), "zone"@) is None);
        assert(get(r.formal(), "unit"@) == Some(formal::Json::Str(word)));
        assert(unit.word() == value_of(formal::Json::Str(word)));
        assert(form::word_of::<DateUnit>(formal::Json::Str(word)) == Some(unit));
        assert(DateCount::Elapsed.word() == value_of(formal::Json::Str("elapsed"@)));
        assert(form::word_of::<DateCount>(formal::Json::Str("elapsed"@)) == Some(
            DateCount::Elapsed,
        ));
    }
}

/// What a function of two values is given.
proof fn lemma_two(x: Value, y: Value)
    ensures
        ({
            let given = seq![x, y].map_values(|v: Value| one(v));
            &&& given =~= seq![one(x), one(y)]
            &&& opentide_semantics::function::some_missing(given) == (one(x) is Missing || one(
                y,
            ) is Missing)
            &&& opentide_semantics::function::some_list(given, 0) == (one(x) is List || one(
                y,
            ) is List)
        }),
{
    let given = seq![x, y].map_values(|v: Value| one(v));
    assert(given[0] == one(x));
    assert(given[1] == one(y));
}

/// Whole units passed between two times, and nothing of anything else.
pub(super) open spec fn elapsed(unit: DateUnit, x: Value, y: Value) -> Value {
    match (one(x), one(y)) {
        (Value::Time(a), Value::Time(b)) => Value::Int(passed_units(a, b, unit)),
        _ => Value::Missing,
    }
}

/// `date_diff` of two values.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_diff_value(
    w: World,
    r: Term,
    unit: DateUnit,
    from: Term,
    to: Term,
    at: Scope,
    x: Value,
    y: Value,
)
    requires
        made_call(
            r,
            means::Function::DateDiff {
                unit,
                count: DateCount::Elapsed,
                zone: means::Choice::Set("UTC"@),
            },
            seq![from, to],
        ),
        worth(w, from, at, x),
        worth(w, to, at, y),
        instant(x),
        instant(y),
    ensures
        worth(w, r, at, elapsed(unit, x, y)),
{
    let f = means::Function::DateDiff {
        unit,
        count: DateCount::Elapsed,
        zone: means::Choice::Set("UTC"@),
    };
    let out = elapsed(unit, x, y);
    let pair = seq![x, y];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, f, pair, false, inner) == Ok::<Value, Stop>(out) by {
        lemma_two(x, y);
        reveal(call);
        reveal(function);
    }
    lemma_call_worth(w, r, f, seq![from, to], at, pair, out);
}

/// The difference of two times, and nothing where it has more than 64 bits.
pub(super) open spec fn apart(x: Value, y: Value) -> Value {
    match (one(x), one(y)) {
        (Value::Time(a), Value::Time(b)) => opentide_semantics::number::duration(b - a),
        _ => Value::Missing,
    }
}

/// `subtract` of the first of two times from the second.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_apart_value(
    w: World,
    r: Term,
    from: Term,
    to: Term,
    at: Scope,
    x: Value,
    y: Value,
)
    requires
        made_call(r, means::Function::Subtract, seq![to, from]),
        worth(w, from, at, x),
        worth(w, to, at, y),
        instant(x),
        instant(y),
    ensures
        worth(w, r, at, apart(x, y)),
{
    let out = apart(x, y);
    let pair = seq![y, x];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, means::Function::Subtract, pair, false, inner) == Ok::<Value, Stop>(out) by {
        lemma_two(y, x);
        reveal(call);
        reveal(function);
    }
    lemma_call_worth(w, r, means::Function::Subtract, seq![to, from], at, pair, out);
}

/// What `divide` gives of a span or a whole number by a positive one of its
/// kind, cut toward zero.
pub(super) open spec fn quotient(v: Value, by: int) -> Value {
    match v {
        Value::Duration(n) => opentide_semantics::number::int_value(towards_zero(n, by)),
        Value::Int(n) => opentide_semantics::number::int_value(towards_zero(n, by)),
        _ => Value::Missing,
    }
}

/// What `divide` of a module is as a function, cut toward zero.
#[verifier::spinoff_prover]
proof fn lemma_function_divide(e: Env, args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(
            e,
            means::Function::Divide { result: means::Choice::Set(Quotient::Truncate) },
            args,
            inner,
        ) == Ok::<Value, Stop>(divide(args[0], args[1], Quotient::Truncate)),
{
    reveal(function);
}

/// The call of it for two spans or two whole numbers.
#[verifier::spinoff_prover]
proof fn lemma_quotient_called(
    e: Env,
    v: Value,
    by: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        (v is Duration && by is Duration && by->Duration_0 > 0) || (v is Int && by is Int
            && by->Int_0 > 0) || (v is Missing && (by is Duration || by is Int)),
    ensures
        call(
            e,
            means::Function::Divide { result: means::Choice::Set(Quotient::Truncate) },
            seq![v, by],
            false,
            inner,
        ) == Ok::<Value, Stop>(
            quotient(
                v,
                if by is Duration {
                    by->Duration_0
                } else {
                    by->Int_0
                },
            ),
        ),
{
    let f = means::Function::Divide { result: means::Choice::Set(Quotient::Truncate) };
    let pair = seq![v, by];
    let ones = pair.map_values(|x: Value| one(x));
    lemma_two(v, by);
    assert(ones =~= pair);
    lemma_call_of_ones(e, f, pair, ones, inner);
    lemma_function_divide(e, ones, inner);
    assert(pair[0] == v && pair[1] == by);
    if !(v is Missing) {
        lemma_divided(v, by);
    }
}

/// What the division itself gives, cut toward zero.
#[verifier::spinoff_prover]
proof fn lemma_divided(v: Value, by: Value)
    requires
        (v is Duration && by is Duration && by->Duration_0 > 0) || (v is Int && by is Int
            && by->Int_0 > 0),
    ensures
        divide(v, by, Quotient::Truncate) == quotient(
            v,
            if by is Duration {
                by->Duration_0
            } else {
                by->Int_0
            },
        ),
{
}

/// `divide` of a span by a span, or of a whole number by a whole number.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_quotient_value(
    w: World,
    r: Term,
    of: Term,
    under: Term,
    at: Scope,
    v: Value,
    by: Value,
)
    requires
        made_call(
            r,
            means::Function::Divide { result: means::Choice::Set(Quotient::Truncate) },
            seq![of, under],
        ),
        worth(w, of, at, v),
        worth(w, under, at, by),
        (v is Duration && by is Duration && by->Duration_0 > 0) || (v is Int && by is Int
            && by->Int_0 > 0) || (v is Missing && (by is Duration || by is Int)),
    ensures
        worth(
            w,
            r,
            at,
            quotient(
                v,
                if by is Duration {
                    by->Duration_0
                } else {
                    by->Int_0
                },
            ),
        ),
{
    let n = if by is Duration {
        by->Duration_0
    } else {
        by->Int_0
    };
    let f = means::Function::Divide { result: means::Choice::Set(Quotient::Truncate) };
    let out = quotient(v, n);
    let pair = seq![v, by];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, f, pair, false, inner) == Ok::<Value, Stop>(out) by {
        lemma_quotient_called(w.env, v, by, inner);
    }
    lemma_call_worth(w, r, f, seq![of, under], at, pair, out);
}

/// A span of more than 64 bits has more of each short unit than an `integer`
/// holds.
pub(super) proof fn lemma_far(n: int, of: int)
    requires
        !opentide_semantics::text::fits(n),
        0 < of <= 1_000_000,
    ensures
        !of_32_bits(towards_zero(n, of)),
{
    let m = if n < 0 {
        -n
    } else {
        n
    };
    let d = opentide_semantics::number::down(m, of);
    assert(m >= 0x7fff_ffff_ffff_ffff);
    assert(d > 0x8000_0000) by (nonlinear_arith)
        requires
            m >= 0x7fff_ffff_ffff_ffff,
            0 < of <= 1_000_000,
            d == m / of,
    ;
}

/// A test against one whole number tells how two compare; a null is neither
/// more nor less than one.
pub(super) proof fn lemma_compared_whole(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    v: Value,
    m: int,
)
    requires
        op is Ge || op is Le,
        v is Int || v is Missing,
    ensures
        one_meets(e, own, op, Case::Exact, v, seq![Value::Int(m)]) == (v matches Value::Int(n) && (
        if op is Ge {
            n >= m
        } else {
            n <= m
        })),
{
    let same = plain(op, Case::Exact);
    let values = seq![Value::Int(m)];
    assert(one(v) == v);
    assert(listed(v) =~= seq![v]);
    if let Value::Int(n) = v {
        lemma_two_to(1074);
        let unit = two_to(1074) as int;
        assert((n * unit >= m * unit) == (n >= m)) by (nonlinear_arith)
            requires
                unit > 0,
        ;
        assert((n * unit <= m * unit) == (n <= m)) by (nonlinear_arith)
            requires
                unit > 0,
        ;
        assert(compare(e, own, same, Value::Int(n), Value::Int(m)) is True == (if op is Ge {
            n >= m
        } else {
            n <= m
        }));
    } else {
        assert(!(compare(e, own, same, Value::Missing, Value::Int(m)) is True));
    }
    assert(compare(e, own, same, listed(one(v))[0], values[0]) is True == compare(
        e,
        own,
        same,
        v,
        Value::Int(m),
    ) is True);
}

/// A test of a whole number against one end of a range tells how they compare.
pub(super) proof fn lemma_end_tells(
    w: World,
    at: Scope,
    r: Predicate,
    of: Term,
    end: Term,
    op: Op,
    m: int,
    v: Value,
    p: means::Predicate,
)
    requires
        op is Ge || op is Le,
        compares(r.formal(), of.formal(), op, each(seq![end]), Truth::False.formal()),
        says(r.formal(), p),
        worth(w, of, at, v),
        forall|w: World, at: Scope| #[trigger] worth(w, end, at, Value::Int(m)),
        v is Int || v is Missing,
    ensures
        tells(
            w,
            p,
            at,
            v matches Value::Int(n) && (if op is Ge {
                n >= m
            } else {
                n <= m
            }),
        ),
{
    let values = each(seq![end]);
    lemma_usual(r.formal(), of.formal(), op, values, Truth::False.formal(), p);
    Truth::False.lemma_reads();
    assert(values->List_0.len() == 1);
    assert(values->List_0[0] == end.formal());
    assert(tests(p, of, op, seq![end]));
    assert(worth(w, end, at, Value::Int(m)));
    lemma_tests_tell(w, p, of, op, seq![end], at, v, seq![Value::Int(m)]);
    let t = p->Test_0;
    assert(taken(w.env, t.case) == Case::Exact);
    lemma_compared_whole(w.env, w.module.tokenizers, t.op, v, m);
}

/// A term under the range of `integer` is what it is where it is within it, and
/// nothing where it is not.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_cut(
    w: World,
    at: Scope,
    r: Term,
    of: Term,
    low: Predicate,
    high: Predicate,
    within: Predicate,
    least: Term,
    most: Term,
    v: Value,
)
    requires
        compares(low.formal(), of.formal(), Op::Ge, each(seq![least]), Truth::False.formal()),
        compares(high.formal(), of.formal(), Op::Le, each(seq![most]), Truth::False.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, least, at, Value::Int(-0x8000_0000)),
        forall|w: World, at: Scope| #[trigger] worth(w, most, at, Value::Int(0x7fff_ffff)),
        forall|p: means::Predicate| #[trigger]
            says(within.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![low, high],
                ps,
            )),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
                seq![(within, of)],
                ps,
            ) && other is None),
        worth(w, of, at, v),
        v is Int || v is Missing,
    ensures
        worth(w, r, at, meaning::narrow(Ty::Int, v)),
{
    let holds = v matches Value::Int(n) && of_32_bits(n as int);
    assert forall|p: means::Predicate| #[trigger] says(within.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
        let ps = p->All_0;
        let hold = seq![
            v matches Value::Int(n) && n >= -0x8000_0000,
            v matches Value::Int(n) && n <= 0x7fff_ffff,
        ];
        assert(seq![low, high][0] == low);
        assert(seq![low, high][1] == high);
        assert(says(low.formal(), ps[0]));
        assert(says(high.formal(), ps[1]));
        assert(ps.len() == 2);
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
            if i == 0 {
                lemma_end_tells(w, at, low, of, least, Op::Ge, -0x8000_0000, v, ps[0]);
            } else {
                assert(i == 1);
                lemma_end_tells(w, at, high, of, most, Op::Le, 0x7fff_ffff, v, ps[1]);
            }
        }
        lemma_all_tells(w, ps, at, hold);
        assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == holds) by {
            assert(hold[0] == (v matches Value::Int(n) && n >= -0x8000_0000));
            assert(hold[1] == (v matches Value::Int(n) && n <= 0x7fff_ffff));
        }
    }
    lemma_choose_one(w, r, within, of, at, holds, v);
    assert(meaning::narrow(Ty::Int, v) == if holds {
        v
    } else {
        Value::Missing
    });
}

#[verifier::spinoff_prover]
proof fn lemma_diff_shape(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "date_diff"@,
    ensures
        meaning::type_of(cols, of) == Ty::Int,
        meaning::single(cols, of),
        meaning::text_literal(of) is None,
        whole_literal(of) is None,
{
    function_names!();
}

#[verifier::spinoff_prover]
proof fn lemma_diff_meant(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "date_diff"@,
        c.args@.len() == 3,
        !(c.kind is Aggregate),
    ensures
        meaning::value(q, of) == meaning::date_difference(
            q,
            c,
            meaning::taken_args(c.name@, meaning::values_to(q, of, 3)),
        ),
        meaning::taken_args(c.name@, meaning::values_to(q, of, 3))[1] == meaning::converted(
            Ty::Time,
            meaning::value(q, c.args@[1]),
        ),
        meaning::taken_args(c.name@, meaning::values_to(q, of, 3))[2] == meaning::converted(
            Ty::Time,
            meaning::value(q, c.args@[2]),
        ),
{
    function_names!();
    lemma_call_value(q, of, c);
    reveal(meaning::called);
}

/// What the terms of a `DATE_DIFF` are of the values they are given.
pub(super) open spec fn counted_right(counted: Counted, from: Term, to: Term, term: Term) -> bool {
    forall|w: World, at: Scope, x: Value, y: Value|
        #![trigger worth(w, from, at, x), worth(w, to, at, y)]
        worth(w, from, at, x) && worth(w, to, at, y) && countable(counted, x, y) ==> worth(
            w,
            term,
            at,
            differed(counted, x, y),
        )
}

/// What the terms count, of the values they are given, before `integer` cuts
/// it.
pub(super) open spec fn counting(counted: Counted, from: Term, to: Term, count: Term) -> bool {
    forall|w: World, at: Scope, x: Value, y: Value|
        #![trigger worth(w, from, at, x), worth(w, to, at, y)]
        worth(w, from, at, x) && worth(w, to, at, y) && instant(x) && instant(y) ==> worth(
            w,
            count,
            at,
            uncut(counted, x, y),
        )
}

/// A third of the months passed, cut toward zero, is what a quarter counts.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_quarters(from: Term, to: Term, months: Term, under: Term, r: Term)
    requires
        counting(Counted::Passed("month", false), from, to, months),
        forall|w: World, at: Scope| #[trigger] worth(w, under, at, Value::Int(3)),
        made_call(
            r,
            means::Function::Divide { result: means::Choice::Set(Quotient::Truncate) },
            seq![months, under],
        ),
    ensures
        counting(Counted::Quarters, from, to, r),
{
    lemma_units();
    assert forall|w: World, at: Scope, x: Value, y: Value|
        #![trigger worth(w, from, at, x), worth(w, to, at, y)]
        worth(w, from, at, x) && worth(w, to, at, y) && instant(x) && instant(y) implies worth(
        w,
        r,
        at,
        uncut(Counted::Quarters, x, y),
    ) by {
        let passed = elapsed(DateUnit::Month, x, y);
        assert(uncut(Counted::Passed("month", false), x, y) == passed);
        assert(worth(w, months, at, passed));
        assert(worth(w, under, at, Value::Int(3)));
        lemma_quotient_value(w, r, months, under, at, passed, Value::Int(3));
    }
}

/// `r` is a whole number that `of` is, cut to 32 bits.
pub(super) open spec fn cut_to(of: Term, r: Term) -> bool {
    forall|w: World, at: Scope, v: Value|
        #![trigger worth(w, of, at, v)]
        worth(w, of, at, v) && (v is Int || v is Missing) ==> worth(
            w,
            r,
            at,
            meaning::narrow(Ty::Int, v),
        )
}

/// Terms that count, cut to 32 bits where there may be too much, give what
/// [`differed`] says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_counted_right(
    counted: Counted,
    large: bool,
    from: Term,
    to: Term,
    count: Term,
    r: Term,
)
    requires
        countable_way(counted),
        counted matches Counted::Shorter(_) ==> large,
        counted matches Counted::Passed(_, l) ==> large == l,
        counted is Quarters ==> !large,
        counting(counted, from, to, count),
        large ==> cut_to(count, r),
        !large ==> r == count,
    ensures
        counted_right(counted, from, to, r),
{
    assert forall|w: World, at: Scope, x: Value, y: Value|
        #![trigger worth(w, from, at, x), worth(w, to, at, y)]
        worth(w, from, at, x) && worth(w, to, at, y) && countable(counted, x, y) implies worth(
        w,
        r,
        at,
        differed(counted, x, y),
    ) by {
        lemma_counted(counted, large, x, y);
        assert(worth(w, count, at, uncut(counted, x, y)));
    }
}

/// How the two dates of a `DATE_DIFF` reach the terms that count: each large
/// one held where the terms write it again, or as it is.
pub(super) open spec fn passed_on(
    counted: Counted,
    read_from: Val,
    read_to: Val,
    values: Seq<Val>,
    held: Seq<(String, Term)>,
    from: Term,
    to: Term,
) -> bool {
    if may_overflow(counted) {
        &&& held_as(seq![read_from, read_to], values, held)
        &&& from.formal() == values[0].term.formal()
        &&& to.formal() == values[1].term.formal()
    } else {
        &&& held.len() == 0
        &&& from == read_from.term
        &&& to == read_to.term
    }
}

/// What [`super::once::bound`] makes of a term and what is held around it.
pub(super) open spec fn written_around(term: Term, held: Seq<(String, Term)>, r: Term) -> bool {
    &&& plainly(term.formal()) ==> plainly(r.formal())
    &&& held.len() == 0 ==> r.formal() == term.formal()
    &&& get(term.formal(), "const"@) is None && get(term.formal(), "field"@) is None ==> get(
        r.formal(),
        "const"@,
    ) is None && get(r.formal(), "field"@) is None
    &&& forall|w: World, at: Scope, kept: Seq<Value>, v: Value| #[trigger]
        premises(w, term, held, at, kept, v) ==> stays_worth(w, r, at, v)
}

/// `DATE_DIFF` gives what `meaning` does of one call.
#[verifier::spinoff_prover]
proof fn lemma_date_diff_expr(
    l: Lower<'_>,
    second_state: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    first: Val,
    second: Val,
    read_from: Val,
    read_to: Val,
    counted: Counted,
    values: Seq<Val>,
    held: Seq<(String, Term)>,
    from: Term,
    to: Term,
    term: Term,
    r: Val,
    e: Expr,
)
    requires
        calls(e, "date_diff"@, args),
        args.len() == 3,
        gives_expr(l, first, args[1], stands),
        keeps(l, second_state),
        gives_expr(second_state, second, args[2], stands),
        gives_converted(first, Ty::Time, read_from),
        gives_converted(second, Ty::Time, read_to),
        meaning::text_literal(args[0]) matches Some(s) && counts(counted, fold(Case::Ascii, s)),
        passed_on(counted, read_from, read_to, values, held, from, to),
        plainly(read_from.term.formal()) && plainly(read_to.term.formal()) ==> plainly(
            term.formal(),
        ),
        get(term.formal(), "const"@) is None,
        get(term.formal(), "field"@) is None,
        counted_right(counted, from, to, term),
        written_around(term, held, r.term),
        r.ty == Ty::Int,
        r.one,
    ensures
        gives_expr(l, r, e, stands),
{
    hide(meaning::value);
    hide(meaning::type_of);
    hide(counted_right);
    hide(written_around);
    let cols = cols_of(l.env);
    assert(plainly(r.term.formal()) && column_in(r.term) is None && const_of(r.term) is None) by {
        assert(plainly(first.term.formal()));
        assert(plainly(second.term.formal()));
        reveal(written_around);
    }
    let c = match e.says {
        Says::Call(c) => c,
        _ => arbitrary(),
    };
    lemma_diff_shape(cols, e, c);
    assert(r.ty == meaning::type_of(cols, e));
    assert(r.one ==> meaning::single(cols, e));
    assert(super::fits::text_of(r) == meaning::text_literal(e));
    assert(super::fits::int_of(r) == whole_literal(e));
    assert(shaped(cols, r, e));
    assert(plainly(r.term.formal()));
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
        fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) ==> {
            &&& stays_worth(w, r.term, at, meaning::value(q, e))
            &&& r.one ==> !(meaning::value(q, e) is List)
        } by {
        if fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) {
            lemma_date_diff_at(
                l,
                second_state,
                args,
                stands,
                first,
                second,
                read_from,
                read_to,
                counted,
                values,
                held,
                from,
                to,
                term,
                r,
                e,
                c,
                q,
                w,
                at,
            );
        }
    }
    assert(super::fits::worth_of(l, r, e, stands));
    assert(l.aggs is None && !written_only(e) && typed(cols, e) ==> shaped(cols, r, e));
}

/// `DATE_DIFF` gives what `meaning` does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_date_diff(
    l: Lower<'_>,
    second_state: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    first: Val,
    second: Val,
    read_from: Val,
    read_to: Val,
    counted: Counted,
    values: Seq<Val>,
    held: Seq<(String, Term)>,
    from: Term,
    to: Term,
    term: Term,
    r: Val,
)
    requires
        args.len() == 3,
        gives_expr(l, first, args[1], stands),
        keeps(l, second_state),
        gives_expr(second_state, second, args[2], stands),
        gives_converted(first, Ty::Time, read_from),
        gives_converted(second, Ty::Time, read_to),
        meaning::text_literal(args[0]) matches Some(s) && counts(counted, fold(Case::Ascii, s)),
        passed_on(counted, read_from, read_to, values, held, from, to),
        plainly(read_from.term.formal()) && plainly(read_to.term.formal()) ==> plainly(
            term.formal(),
        ),
        get(term.formal(), "const"@) is None,
        get(term.formal(), "field"@) is None,
        counted_right(counted, from, to, term),
        written_around(term, held, r.term),
        r.ty == Ty::Int,
        r.one,
    ensures
        gives_call(l, r, "date_diff"@, args, stands),
{
    hide(meaning::value);
    hide(meaning::type_of);
    hide(counted_right);
    hide(written_around);
    let cols = cols_of(l.env);
    assert(plainly(r.term.formal()) && column_in(r.term) is None && const_of(r.term) is None) by {
        assert(plainly(first.term.formal()));
        assert(plainly(second.term.formal()));
        reveal(written_around);
    }
    assert forall|e: Expr| #[trigger] calls(e, "date_diff"@, args) implies gives_expr(
        l,
        r,
        e,
        stands,
    ) by {
        lemma_date_diff_expr(
            l,
            second_state,
            args,
            stands,
            first,
            second,
            read_from,
            read_to,
            counted,
            values,
            held,
            from,
            to,
            term,
            r,
            e,
        );
    }
}

#[verifier::spinoff_prover]
proof fn lemma_date_diff_at(
    l: Lower<'_>,
    second_state: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    first: Val,
    second: Val,
    read_from: Val,
    read_to: Val,
    counted: Counted,
    values: Seq<Val>,
    held: Seq<(String, Term)>,
    from: Term,
    to: Term,
    term: Term,
    r: Val,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        args.len() == 3,
        gives_expr(l, first, args[1], stands),
        keeps(l, second_state),
        gives_expr(second_state, second, args[2], stands),
        gives_converted(first, Ty::Time, read_from),
        gives_converted(second, Ty::Time, read_to),
        meaning::text_literal(args[0]) matches Some(s) && counts(counted, fold(Case::Ascii, s)),
        passed_on(counted, read_from, read_to, values, held, from, to),
        counted_right(counted, from, to, term),
        written_around(term, held, r.term),
        e.says == Says::Call(c),
        calls(e, "date_diff"@, args),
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
    hide(counted_right);
    hide(written_around);
    hide(passed_on);
    let x = meaning::converted(Ty::Time, meaning::value(q, args[1]));
    let y = meaning::converted(Ty::Time, meaning::value(q, args[2]));
    lemma_date_diff_dates(
        l,
        second_state,
        args,
        stands,
        first,
        second,
        read_from,
        read_to,
        counted,
        e,
        c,
        q,
        w,
        at,
    );
    lemma_date_diff_held(
        w,
        at,
        counted,
        read_from,
        read_to,
        values,
        held,
        from,
        to,
        term,
        r.term,
        x,
        y,
    );
}

/// The dates of a `DATE_DIFF` are worth what `meaning` reads, and it counts
/// them as the terms do.
#[verifier::spinoff_prover]
proof fn lemma_date_diff_dates(
    l: Lower<'_>,
    second_state: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    first: Val,
    second: Val,
    read_from: Val,
    read_to: Val,
    counted: Counted,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        args.len() == 3,
        gives_expr(l, first, args[1], stands),
        keeps(l, second_state),
        gives_expr(second_state, second, args[2], stands),
        gives_converted(first, Ty::Time, read_from),
        gives_converted(second, Ty::Time, read_to),
        meaning::text_literal(args[0]) matches Some(s) && counts(counted, fold(Case::Ascii, s)),
        e.says == Says::Call(c),
        calls(e, "date_diff"@, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
    ensures
        ({
            let x = meaning::converted(Ty::Time, meaning::value(q, args[1]));
            let y = meaning::converted(Ty::Time, meaning::value(q, args[2]));
            &&& plainly(read_from.term.formal()) && plainly(read_to.term.formal())
            &&& stays_worth(w, read_from.term, at, x)
            &&& stays_worth(w, read_to.term, at, y)
            &&& countable(counted, x, y)
            &&& meaning::value(q, e) == differed(counted, x, y)
            &&& !(meaning::value(q, e) is List)
        }),
{
    hide(meaning::value);
    hide(meaning::type_of);
    hide(meaning::converted);
    hide(meaning::diff_count);
    hide(date_diff);
    hide(covered);
    hide(steady);
    hide(fits);
    hide(gives_expr);
    hide(gives_converted);
    function_names!();
    assert(has_code(c.name@));
    lemma_dated_call(q, stands.choosing, e, c);
    assert(c.args@ == args);
    assert(c.args@[0] == args[0] && c.args@[1] == args[1] && c.args@[2] == args[2]);
    assert(agrees_difference(q, c)) by {
        reveal(agrees_date_functions);
    }
    let v = meaning::value(q, c.args@[1]);
    let u = meaning::value(q, c.args@[2]);
    lemma_dated_argument(l, l, first, read_from, e, c, 1, stands, q, w, at);
    lemma_dated_argument(l, second_state, second, read_to, e, c, 2, stands, q, w, at);
    let x = meaning::converted(Ty::Time, v);
    let y = meaning::converted(Ty::Time, u);
    lemma_read_date(q, c.args@[1]);
    lemma_read_date(q, c.args@[2]);
    assert(countable(counted, x, y));
    lemma_diff_meant(q, e, c);
    let written = meaning::text_literal(args[0])->0;
    assert(meaning::written_text(c, 0) == meaning::text_literal(args[0])) by {
        assert(!written_only(c.args@[0]));
    }
    assert(meaning::value(q, e) == differed(counted, x, y)) by {
        if let (Value::Time(a), Value::Time(b)) = (one(x), one(y)) {
            assert(meaning::diff_count(written, a, b) == Some(count_of(counted, a, b)));
        }
    }
}

/// The terms of a `DATE_DIFF` are worth what they count, whether its dates are
/// held or written as they are.
#[verifier::spinoff_prover]
proof fn lemma_date_diff_held(
    w: World,
    at: Scope,
    counted: Counted,
    read_from: Val,
    read_to: Val,
    values: Seq<Val>,
    held: Seq<(String, Term)>,
    from: Term,
    to: Term,
    term: Term,
    r: Term,
    x: Value,
    y: Value,
)
    requires
        plainly(read_from.term.formal()),
        plainly(read_to.term.formal()),
        stays_worth(w, read_from.term, at, x),
        stays_worth(w, read_to.term, at, y),
        countable(counted, x, y),
        passed_on(counted, read_from, read_to, values, held, from, to),
        counted_right(counted, from, to, term),
        written_around(term, held, r),
    ensures
        stays_worth(w, r, at, differed(counted, x, y)),
{
    let got = differed(counted, x, y);
    let kept = if may_overflow(counted) {
        let asked = seq![read_from, read_to];
        assert forall|i: int| 0 <= i < 2 implies plainly((#[trigger] asked[i]).term.formal())
            && stays_worth(w, asked[i].term, at, seq![x, y][i]) by {
            if i == 0 {
            } else {
                assert(i == 1);
            }
        }
        lemma_held(w, at, asked, values, held, seq![x, y])
    } else {
        Seq::<Value>::empty()
    };
    assert forall|here: Scope|
        elsewhere(here, at) && holding(here, held, kept) implies #[trigger] worth(
        w,
        term,
        here,
        got,
    ) by {
        if may_overflow(counted) {
            assert(worth(w, values[0].term, here, seq![x, y][0]));
            assert(worth(w, values[1].term, here, seq![x, y][1]));
        } else {
            assert(worth(w, read_from.term, here, x));
            assert(worth(w, read_to.term, here, y));
        }
        assert(worth(w, from, here, x) && worth(w, to, here, y));
    }
    assert(premises(w, term, held, at, kept, got));
}

/// A date that is read alike, converted, is a time or nothing to a function.
proof fn lemma_read_date(q: Asked, of: Expr)
    requires
        agrees_date_value(of, meaning::value(q, of)),
        meaning::text_literal(of) is None ==> instant(meaning::value(q, of)),
    ensures
        instant(meaning::converted(Ty::Time, meaning::value(q, of))),
{
    if meaning::text_literal(of) is Some {
        let s = meaning::text_literal(of)->0;
        reveal_with_fuel(meaning::value, 1);
        assert(meaning::value(q, of) == Value::Str(s));
        assert(meaning::converted(Ty::Time, Value::Str(s)) is Time);
    }
}

// DATE_TRUNC, BUCKET and TBUCKET ----------------------------------------------------
/// A time cut to a span, and nothing of what is no time.
pub(super) open spec fn cut_to_span(span: meaning::Span, v: Value) -> Value {
    match one(v) {
        Value::Time(at) => meaning::truncated(span, at),
        _ => Value::Missing,
    }
}

/// A term is its date cut to the span that the query writes.
pub(super) open spec fn truncating(of: Term, r: Term, span: Expr) -> bool {
    forall|w: World, at: Scope, v: Value|
        #![trigger worth(w, of, at, v)]
        worth(w, of, at, v) && instant(v) ==> worth(
            w,
            r,
            at,
            cut_to_span(meaning::span_of(span)->0, v),
        )
}

/// What a `bin` of a time by a length of time is, from an origin.
pub(super) open spec fn binned_from(v: Value, width: int, origin: int) -> Value {
    match one(v) {
        Value::Time(_) => opentide_semantics::number::bin(
            v,
            Value::Duration(width),
            Value::Time(origin),
        ),
        _ => Value::Missing,
    }
}

/// A call of `bin` by a length of time, with no origin, is that `bin`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_bin_plain(first: Term, r: Term, of: Term, width: Duration)
    requires
        first.formal() == call_json("bin"@, each(seq![of])),
        plainly(first.formal()),
        put_in(first.formal(), "width"@, width.formal(), r.formal()),
    ensures
        plainly(r.formal()),
        get(r.formal(), "const"@) is None,
        get(r.formal(), "field"@) is None,
        made_call(
            r,
            means::Function::Bin {
                width: means::Choice::Set(Value::Duration(width.0 as int)),
                origin: None,
            },
            seq![of],
        ),
{
    function_names!();
    reveal_strlit("width");
    reveal_strlit("origin");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("row");
    let args = seq![of];
    lemma_calls("bin"@, each(args));
    lemma_one_option(first.formal(), "bin"@, each(args), "width"@, width.formal(), r.formal());
    assert(get(r.formal(), "origin"@) is None);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (means::Function::Bin {
        width: means::Choice::Set(Value::Duration(width.0 as int)),
        origin: None,
    }) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "bin"@, each(args), x);
        reveal(form::function_form);
        reveal(form::bin_form);
        assert(form::bin_form(form::readers(deep), r.formal()) is Some);
        let c = form::amount(width.formal());
        assert(c is Some);
        lemma_amount(width, c->0);
    }
}

/// A `bin` from no origin, of a time, counts from 1970.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_binned_plain(w: World, r: Term, of: Term, width: int, at: Scope, v: Value)
    requires
        made_call(
            r,
            means::Function::Bin {
                width: means::Choice::Set(Value::Duration(width)),
                origin: None,
            },
            seq![of],
        ),
        worth(w, of, at, v),
        instant(v),
    ensures
        worth(w, r, at, binned_from(v, width, 0)),
{
    let f = means::Function::Bin {
        width: means::Choice::Set(Value::Duration(width)),
        origin: None,
    };
    let out = binned_from(v, width, 0);
    let given = seq![v];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, f, given, false, inner) == Ok::<Value, Stop>(out) by {
        lemma_alone(v);
        lemma_settled_one(v);
        reveal(call);
        reveal(function);
    }
    lemma_call_worth(w, r, f, seq![of], at, given, out);
}

/// Asking a second time for the one value of a time or of nothing changes
/// nothing.
proof fn lemma_settled_one(v: Value)
    requires
        instant(v),
    ensures
        one(one(v)) == one(v),
{
    opentide_semantics::value::lemma_one_is_settled(v);
}

/// A call of `bin` by a length of time from a time is that `bin`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_bin_from(
    first: Term,
    second: Term,
    r: Term,
    of: Term,
    width: Duration,
    origin: Term,
    from: i64,
    x: means::Term,
) -> (parts: (means::Term, means::Term))
    requires
        first.formal() == call_json("bin"@, each(seq![of])),
        put_in(first.formal(), "width"@, width.formal(), second.formal()),
        put_in(second.formal(), "origin"@, origin.formal(), r.formal()),
        origin.formal() is Object,
        forall|x: means::Term| #[trigger]
            says_term(origin.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Time(from).says(),
                v,
            )),
        says_term(r.formal(), x),
    ensures
        x == means::Term::Call(
            means::Function::Bin {
                width: means::Choice::Set(Value::Duration(width.0 as int)),
                origin: Some(Box::new(parts.1)),
            },
            seq![parts.0],
            false,
        ),
        says_term(of.formal(), parts.0),
        says_term(origin.formal(), parts.1),
{
    function_names!();
    reveal_strlit("width");
    reveal_strlit("origin");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("row");
    let args = seq![of];
    lemma_calls("bin"@, each(args));
    lemma_one_option(first.formal(), "bin"@, each(args), "width"@, width.formal(), second.formal());
    lemma_option(second.formal(), "bin"@, each(args), "origin"@, origin.formal(), r.formal());
    let deep = lemma_called(r.formal(), "bin"@, each(args), x);
    reveal(form::function_form);
    reveal(form::bin_form);
    let readers = form::readers(deep);
    assert(form::bin_form(readers, r.formal()) is Some);
    assert(get(r.formal(), "origin"@) == Some(origin.formal()));
    assert(get(r.formal(), "width"@) == Some(width.formal()));
    let c = form::amount(width.formal());
    assert(c is Some);
    lemma_amount(width, c->0);
    let y = x->Call_1[0];
    assert(x->Call_1 =~= seq![y]);
    let o = (readers.term)(origin.formal())->0;
    assert((readers.term)(origin.formal()) is Some);
    assert(says_term(origin.formal(), o)) by {
        reveal(crate::made::says_term);
    }
    assert(each(args)->List_0[0] == of.formal());
    (y, o)
}

/// A `bin` of a time from a time that is written.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_binned_from(
    w: World,
    first: Term,
    second: Term,
    r: Term,
    of: Term,
    width: Duration,
    origin: Term,
    from: i64,
    at: Scope,
    v: Value,
)
    requires
        first.formal() == call_json("bin"@, each(seq![of])),
        put_in(first.formal(), "width"@, width.formal(), second.formal()),
        put_in(second.formal(), "origin"@, origin.formal(), r.formal()),
        origin.formal() is Object,
        forall|x: means::Term| #[trigger]
            says_term(origin.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Time(from).says(),
                v,
            )),
        worth(w, of, at, v),
        instant(v),
    ensures
        worth(w, r, at, binned_from(v, width.0 as int, from as int)),
{
    let out = binned_from(v, width.0 as int, from as int);
    lemma_constant_worth(w, Constant::Time(from), origin, at);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        out,
    ) by {
        let parts = lemma_bin_from(first, second, r, of, width, origin, from, x);
        let f = means::Function::Bin {
            width: means::Choice::Set(Value::Duration(width.0 as int)),
            origin: Some(Box::new(parts.1)),
        };
        let given = seq![v];
        assert(gives(w, parts.1, at, Value::Time(from as int)));
        assert forall|here: Scope| #[trigger] alike(here, at) implies call(
            w.env,
            f,
            given,
            false,
            inner_of(w, f, here),
        ) == Ok::<Value, Stop>(out) by {
            assert(term(w, parts.1, here) == Ok::<Value, Stop>(Value::Time(from as int))) by {
                reveal(gives);
            }
            lemma_alone(v);
            lemma_settled_one(v);
            reveal(call);
            reveal(function);
        }
        assert(worth(w, of, at, v));
        assert(gives(w, parts.0, at, v));
        lemma_call_gives(w, f, seq![parts.0], at, given, out);
    }
}

/// The arguments of `DATE_TRUNC` and `BUCKET` of a span and a date.
pub(super) open spec fn truncation_of(name: Text, args: Seq<Expr>, span: Expr, date: Expr) -> bool {
    ||| name == "date_trunc"@ && args == seq![span, date]
    ||| name == "bucket"@ && args == seq![date, span]
}

#[verifier::spinoff_prover]
proof fn lemma_truncation_shape(cols: meaning::Columns, of: Expr, c: Call, span: Expr, date: Expr)
    requires
        of.says == Says::Call(c),
        truncation_of(c.name@, c.args@, span, date),
        typed(cols, of),
    ensures
        fixed_span(span),
        meaning::type_of(cols, of) == Ty::Time,
        meaning::single(cols, of),
        meaning::text_literal(of) is None,
        whole_literal(of) is None,
{
    function_names!();
    assert(agrees_truncation(cols, of));
    meaning::lemma_types_to(cols, of, 2);
}

/// Which function of `meaning` the two calls are, and nothing else in sight.
#[verifier::spinoff_prover]
proof fn lemma_truncation_called(
    q: Asked,
    c: Call,
    args: Seq<Value>,
    types: Seq<Ty>,
    ids: Seq<Text>,
)
    requires
        c.name@ == "date_trunc"@ || c.name@ == "bucket"@,
        !(c.kind is Aggregate),
        types.len() > 0,
    ensures
        c.name@ == "date_trunc"@ ==> meaning::called(q, c, args, types, ids) == meaning::date_trunc(
            q,
            c,
            args,
        ),
        c.name@ == "bucket"@ ==> meaning::called(q, c, args, types, ids) == meaning::bucket(
            q,
            c,
            types[0],
            args,
        ),
{
    hide(meaning::date_trunc);
    hide(meaning::bucket);
    function_names!();
    reveal(meaning::called);
}

#[verifier::spinoff_prover]
proof fn lemma_truncation_meant(q: Asked, of: Expr, c: Call, span: Expr, date: Expr)
    requires
        of.says == Says::Call(c),
        truncation_of(c.name@, c.args@, span, date),
        !(c.kind is Aggregate),
        fixed_span(span),
        meaning::truncates(meaning::span_of(span)->0),
    ensures
        meaning::value(q, of) == (match meaning::converted(Ty::Time, one(meaning::value(q, date))) {
            Value::Time(at) => meaning::truncated(meaning::span_of(span)->0, at),
            _ => Value::Missing,
        }),
{
    hide(meaning::value);
    hide(meaning::converted);
    hide(meaning::truncated);
    hide(meaning::span_of);
    function_names!();
    lemma_call_value(q, of, c);
    lemma_truncation_called(
        q,
        c,
        meaning::values_to(q, of, 2),
        meaning::argument_types(q, c),
        meaning::argument_ids(q, c),
    );
    assert(!written_only(span));
    assert(meaning::is_value_argument(span));
}

/// A date that is read alike is cut as `meaning` cuts the value of it.
proof fn lemma_cut_converted(q: Asked, of: Expr, span: meaning::Span)
    requires
        agrees_date_value(of, meaning::value(q, of)),
        meaning::text_literal(of) is None ==> instant(meaning::value(q, of)),
    ensures
        instant(meaning::converted(Ty::Time, meaning::value(q, of))),
        cut_to_span(span, meaning::converted(Ty::Time, meaning::value(q, of))) == (
        match meaning::converted(Ty::Time, one(meaning::value(q, of))) {
            Value::Time(at) => meaning::truncated(span, at),
            _ => Value::Missing,
        }),
{
    lemma_read_date(q, of);
    let v = meaning::value(q, of);
    if meaning::text_literal(of) is Some {
        let s = meaning::text_literal(of)->0;
        reveal_with_fuel(meaning::value, 1);
        assert(v == Value::Str(s));
        assert(one(v) == v);
        assert(one(meaning::converted(Ty::Time, v)) == meaning::converted(Ty::Time, v));
    } else {
        assert(!(v is Str));
        assert(!(one(v) is Str));
        assert(meaning::converted(Ty::Time, v) == v);
        assert(meaning::converted(Ty::Time, one(v)) == one(v));
        opentide_semantics::value::lemma_one_is_settled(v);
    }
}

/// `DATE_TRUNC` and `BUCKET` of a date give what `meaning` does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_truncation(
    l: Lower<'_>,
    name: Text,
    args: Seq<Expr>,
    span: Expr,
    date: Expr,
    of: Val,
    read: Val,
    r: Val,
    stands: Stands,
)
    requires
        truncation_of(name, args, span, date),
        gives_expr(l, of, date, stands),
        gives_converted(of, Ty::Time, read),
        plainly(read.term.formal()) ==> plainly(r.term.formal()),
        fixed_span(span) ==> {
            &&& r.ty == Ty::Time && r.one
            &&& const_of(r.term) is None && column_in(r.term) is None
            &&& meaning::truncates(meaning::span_of(span)->0)
            &&& truncating(read.term, r.term, span)
        },
    ensures
        gives_call(l, r, name, args, stands),
{
    hide(meaning::value);
    hide(meaning::type_of);
    hide(truncating);
    assert forall|e: Expr| #[trigger] calls(e, name, args) implies gives_expr(l, r, e, stands) by {
        lemma_truncation_expr(l, name, args, span, date, of, read, r, stands, e);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_truncation_expr(
    l: Lower<'_>,
    name: Text,
    args: Seq<Expr>,
    span: Expr,
    date: Expr,
    of: Val,
    read: Val,
    r: Val,
    stands: Stands,
    e: Expr,
)
    requires
        truncation_of(name, args, span, date),
        gives_expr(l, of, date, stands),
        gives_converted(of, Ty::Time, read),
        plainly(read.term.formal()) ==> plainly(r.term.formal()),
        fixed_span(span) ==> {
            &&& r.ty == Ty::Time && r.one
            &&& const_of(r.term) is None && column_in(r.term) is None
            &&& meaning::truncates(meaning::span_of(span)->0)
            &&& truncating(read.term, r.term, span)
        },
        calls(e, name, args),
    ensures
        gives_expr(l, r, e, stands),
{
    hide(meaning::value);
    hide(meaning::type_of);
    hide(truncating);
    let cols = cols_of(l.env);
    assert(plainly(r.term.formal())) by {
        assert(plainly(of.term.formal()));
    }
    let c = match e.says {
        Says::Call(c) => c,
        _ => arbitrary(),
    };
    if l.aggs is None && !written_only(e) && typed(cols, e) {
        lemma_truncation_shape(cols, e, c, span, date);
        assert(shaped(cols, r, e));
    }
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
        fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) ==> {
            &&& stays_worth(w, r.term, at, meaning::value(q, e))
            &&& r.one ==> !(meaning::value(q, e) is List)
        } by {
        if fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) {
            lemma_truncation_at(l, name, args, span, date, of, read, r, stands, e, c, q, w, at);
        }
    }
    assert(super::fits::worth_of(l, r, e, stands));
    assert(l.aggs is None && !written_only(e) && typed(cols, e) ==> shaped(cols, r, e));
}

#[verifier::spinoff_prover]
proof fn lemma_truncation_at(
    l: Lower<'_>,
    name: Text,
    args: Seq<Expr>,
    span: Expr,
    date: Expr,
    of: Val,
    read: Val,
    r: Val,
    stands: Stands,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        truncation_of(name, args, span, date),
        gives_expr(l, of, date, stands),
        gives_converted(of, Ty::Time, read),
        fixed_span(span) ==> meaning::truncates(meaning::span_of(span)->0) && truncating(
            read.term,
            r.term,
            span,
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
    hide(meaning::truncated);
    hide(meaning::span_of);
    function_names!();
    assert(has_code(c.name@));
    lemma_dated_call(q, stands.choosing, e, c);
    let i: int = if name == "date_trunc"@ {
        1
    } else {
        0
    };
    assert(c.name@ == name && c.args@ == args);
    assert(c.args@[i] == date);
    assert(agrees_instant(q, date)) by {
        reveal(agrees_date_functions);
    }
    assert(typed(q.cols, e));
    lemma_truncation_shape(q.cols, e, c, span, date);
    lemma_dated_argument(l, l, of, read, e, c, i, stands, q, w, at);
    let v = meaning::value(q, date);
    let cv = meaning::converted(Ty::Time, v);
    let cut = meaning::span_of(span)->0;
    lemma_truncation_meant(q, e, c, span, date);
    lemma_cut_converted(q, date, cut);
    let got = meaning::value(q, e);
    assert(got == cut_to_span(cut, cv));
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
        w,
        r.term,
        here,
        got,
    ) by {
        assert(worth(w, read.term, here, cv));
    }
    assert(!(got is List)) by {
        reveal(meaning::truncated);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_tbucket_meant(q: Asked, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "tbucket"@,
        c.args@.len() == 1,
        !(c.kind is Aggregate),
        fixed_span(c.args@[0]),
        meaning::truncates(meaning::span_of(c.args@[0])->0),
    ensures
        meaning::value(q, of) == (match meaning::converted(
            Ty::Time,
            one(meaning::read(q, "@timestamp"@)),
        ) {
            Value::Time(at) => meaning::truncated(meaning::span_of(c.args@[0])->0, at),
            _ => Value::Missing,
        }),
{
    hide(meaning::value);
    hide(meaning::converted);
    hide(meaning::truncated);
    hide(meaning::span_of);
    hide(meaning::read);
    function_names!();
    lemma_call_value(q, of, c);
    reveal(meaning::called);
    assert(!written_only(c.args@[0]));
    assert(meaning::is_value_argument(c.args@[0]));
}

#[verifier::spinoff_prover]
proof fn lemma_tbucket_shape(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "tbucket"@,
        c.args@.len() == 1,
        typed(cols, of),
    ensures
        fixed_span(c.args@[0]),
        meaning::type_of(cols, of) == Ty::Time,
        meaning::single(cols, of),
        meaning::text_literal(of) is None,
        whole_literal(of) is None,
{
    function_names!();
    assert(agrees_truncation(cols, of));
}

/// `TBUCKET` gives what `meaning` does: the time of the event, cut.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_tbucket(
    l: Lower<'_>,
    args: Seq<Expr>,
    stored: Text,
    time: Term,
    r: Val,
    stands: Stands,
)
    requires
        args.len() == 1,
        stored == meaning::stored(cols_of(l.env), "@timestamp"@),
        forall|w: World, at: Scope|
            #![trigger worth(w, time, at, one(column(Value::Map(at.row), stored)))]
            worth(w, time, at, one(column(Value::Map(at.row), stored))),
        plainly(time.formal()) ==> plainly(r.term.formal()),
        plainly(time.formal()),
        fixed_span(args[0]) ==> {
            &&& r.ty == Ty::Time && r.one
            &&& const_of(r.term) is None && column_in(r.term) is None
            &&& meaning::truncates(meaning::span_of(args[0])->0)
            &&& truncating(time, r.term, args[0])
        },
    ensures
        gives_call(l, r, "tbucket"@, args, stands),
{
    hide(meaning::value);
    hide(meaning::type_of);
    hide(truncating);
    let cols = cols_of(l.env);
    assert forall|e: Expr| #[trigger] calls(e, "tbucket"@, args) implies gives_expr(
        l,
        r,
        e,
        stands,
    ) by {
        let c = match e.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        if l.aggs is None && !written_only(e) && typed(cols, e) {
            lemma_tbucket_shape(cols, e, c);
            assert(r.ty == meaning::type_of(cols, e));
            assert(super::fits::text_of(r) == meaning::text_literal(e));
            assert(super::fits::int_of(r) == whole_literal(e));
            assert(shaped(cols, r, e));
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, e))]
            fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) ==> {
                &&& stays_worth(w, r.term, at, meaning::value(q, e))
                &&& r.one ==> !(meaning::value(q, e) is List)
            } by {
            if fits(l, q, w, at) && covered(q, stands.choosing, e) && steady(q, stands, e) {
                lemma_tbucket_at(l, args, stored, time, r, stands, e, c, q, w, at);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_tbucket_at(
    l: Lower<'_>,
    args: Seq<Expr>,
    stored: Text,
    time: Term,
    r: Val,
    stands: Stands,
    e: Expr,
    c: Call,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        args.len() == 1,
        stored == meaning::stored(cols_of(l.env), "@timestamp"@),
        forall|w: World, at: Scope|
            #![trigger worth(w, time, at, one(column(Value::Map(at.row), stored)))]
            worth(w, time, at, one(column(Value::Map(at.row), stored))),
        fixed_span(args[0]) ==> meaning::truncates(meaning::span_of(args[0])->0) && truncating(
            time,
            r.term,
            args[0],
        ),
        e.says == Says::Call(c),
        calls(e, "tbucket"@, args),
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
    hide(meaning::truncated);
    hide(meaning::span_of);
    function_names!();
    assert(has_code(c.name@));
    lemma_dated_call(q, stands.choosing, e, c);
    assert(c.args@ == args);
    let v = meaning::read(q, "@timestamp"@);
    assert(instant(v)) by {
        reveal(agrees_date_functions);
    }
    assert(typed(q.cols, e));
    lemma_tbucket_shape(q.cols, e, c);
    let cut = meaning::span_of(args[0])->0;
    lemma_tbucket_meant(q, e, c);
    assert(v == one(column(Value::Map(q.row), stored)));
    opentide_semantics::value::lemma_one_is_settled(column(Value::Map(q.row), stored));
    assert(one(v) == v);
    assert(meaning::converted(Ty::Time, v) == v) by {
        reveal(meaning::converted);
    }
    let got = meaning::value(q, e);
    assert(got == cut_to_span(cut, v));
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
        w,
        r.term,
        here,
        got,
    ) by {
        assert(here.row == at.row);
        assert(worth(w, time, here, v));
    }
    assert(!(got is List)) by {
        reveal(meaning::truncated);
    }
}

/// What a span of days or of the clock cuts a time to is its `bin`: of weeks
/// from a Monday, else from 1970.
pub(super) proof fn lemma_cut_is_bin(span: Expr, length: Length, width: i64)
    requires
        fixed_span(span),
        spans(span, Some(length)),
        length matches Length::Fixed(n) ==> n == width,
        length matches Length::Days(n) ==> n * 86_400_000_000_000 == width,
        !(length is Months),
        width > 0,
    ensures
        meaning::truncates(meaning::span_of(span)->0),
        forall|v: Value| #[trigger]
            cut_to_span(meaning::span_of(span)->0, v) == binned_from(
                v,
                width as int,
                if length == Length::Days(7) {
                    4int * 86_400_000_000_000
                } else {
                    0
                },
            ),
{
}

/// A `bin` with no origin of a date is the date cut to a span that counts from
/// 1970.
pub(super) proof fn lemma_from_1970(first: Term, r: Term, date: Term, width: Duration, span: Expr)
    requires
        first.formal() == call_json("bin"@, each(seq![date])),
        plainly(first.formal()),
        put_in(first.formal(), "width"@, width.formal(), r.formal()),
        forall|v: Value| #[trigger]
            cut_to_span(meaning::span_of(span)->0, v) == binned_from(v, width.0 as int, 0),
    ensures
        truncating(date, r, span),
{
    lemma_bin_plain(first, r, date, width);
    assert forall|w: World, at: Scope, v: Value|
        #![trigger worth(w, date, at, v)]
        worth(w, date, at, v) && instant(v) implies worth(
        w,
        r,
        at,
        cut_to_span(meaning::span_of(span)->0, v),
    ) by {
        lemma_binned_plain(w, r, date, width.0 as int, at, v);
    }
}

/// And with a Monday as its origin it is the date cut to a week.
pub(super) proof fn lemma_from_monday(
    first: Term,
    second: Term,
    r: Term,
    date: Term,
    width: Duration,
    origin: Term,
    span: Expr,
)
    requires
        first.formal() == call_json("bin"@, each(seq![date])),
        put_in(first.formal(), "width"@, width.formal(), second.formal()),
        put_in(second.formal(), "origin"@, origin.formal(), r.formal()),
        plainly(origin.formal()),
        forall|x: means::Term| #[trigger]
            says_term(origin.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Time((4 * 86_400_000_000_000int) as i64).says(),
                v,
            )),
        forall|v: Value| #[trigger]
            cut_to_span(meaning::span_of(span)->0, v) == binned_from(
                v,
                width.0 as int,
                4int * 86_400_000_000_000,
            ),
    ensures
        truncating(date, r, span),
{
    assert forall|w: World, at: Scope, v: Value|
        #![trigger worth(w, date, at, v)]
        worth(w, date, at, v) && instant(v) implies worth(
        w,
        r,
        at,
        cut_to_span(meaning::span_of(span)->0, v),
    ) by {
        lemma_binned_from(
            w,
            first,
            second,
            r,
            date,
            width,
            origin,
            (4 * 86_400_000_000_000int) as i64,
            at,
            v,
        );
    }
}

} // verus!

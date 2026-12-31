//! The part of a grid that a time is in, which is a part of a key where time frames lie on a grid.
//!
//! Of a `timespan` that has a length it is one from 1970. Of months and years it is the calendar's,
//! in UTC, as a `bin` of the number of the month.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, date_part, function, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, key, one};
#[cfg(verus_keep_ghost)]
use opentide_sigma::rule::Correlation;

#[cfg(verus_keep_ghost)]
use super::super::correlated::{months, place, seconds, span};
use super::Whole;
#[cfg(verus_keep_ghost)]
use super::says::seen;
#[cfg(verus_keep_ghost)]
use super::windows::drafted::{bin_json, lemma_bin_form};
#[cfg(verus_keep_ghost)]
use super::windows::rows::{Says, read_of};
use crate::form::{Constant, Term, Value as _, int};
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
#[cfg(verus_keep_ghost)]
use crate::made::{
    call_json, constant_says, lemma_absent, lemma_read_term, lemma_there, says_function, says_term,
    terms_say,
};
use crate::words::DatePart;

verus! {

// ---- the widths of a grid ----
/// What a grid is made of: a length of time, or so many months.
#[cfg(verus_keep_ghost)]
pub ghost enum Grid {
    Length(int),
    Months(int),
}

/// The grid of a correlation.
pub open spec fn grid(of: Correlation) -> Grid {
    match months(of) {
        Some(n) => Grid::Months(n),
        None => Grid::Length(span(of)->0),
    }
}

/// Whether a width is one that a grid can have: a time, or no more months than are one.
pub open spec fn is_width(g: Grid) -> bool {
    match g {
        Grid::Length(s) => 0 < s <= i64::MAX,
        Grid::Months(n) => 0 < n <= 3507,
    }
}

/// A correlation with a `timespan` has a grid of such a width.
pub proof fn lemma_width(of: Correlation)
    requires
        span(of) is Some,
    ensures
        is_width(grid(of)),
{
    let t = of.timespan->0;
    let s = seconds(t.unit)->0;
    assert(s > 0);
    assert(t.count * s * 1_000_000_000 > 0) by (nonlinear_arith)
        requires
            t.count > 0,
            s > 0,
    ;
}

// ---- the term ----
/// A part of the date of a time, in UTC.
pub open spec fn dated(part: DatePart, y: means::Term) -> means::Term {
    means::Term::Call(
        means::Function::DatePart { part, zone: means::Choice::Set("UTC"@) },
        seq![y],
        false,
    )
}

/// A whole number that is written.
pub open spec fn number(n: int) -> means::Term {
    means::Term::Const(Value::Int(n))
}

/// A function of two terms.
pub open spec fn both(f: means::Function, a: means::Term, b: means::Term) -> means::Term {
    means::Term::Call(f, seq![a, b], false)
}

/// The number of a time's month: twelve times its year, and its month.
pub open spec fn month_term(y: means::Term) -> means::Term {
    both(
        means::Function::Add,
        both(means::Function::Multiply, dated(DatePart::Year, y), number(12)),
        dated(DatePart::Month, y),
    )
}

/// The key of a grid, of the time that a term reads. January of the year 1 is the month 13.
pub open spec fn part_term(g: Grid, y: means::Term) -> means::Term {
    match g {
        Grid::Length(s) => means::Term::Call(
            means::Function::Bin { width: means::Choice::Set(Value::Duration(s)), origin: None },
            seq![y],
            false,
        ),
        Grid::Months(n) => means::Term::Call(
            means::Function::Bin {
                width: means::Choice::Set(Value::Int(n)),
                origin: Some(Box::new(number(13))),
            },
            seq![month_term(y)],
            false,
        ),
    }
}

// ---- its value ----
/// The number of the month that a time is in.
pub open spec fn month_of(t: int) -> int {
    date_part(t, DatePart::Year, "UTC"@) * 12 + date_part(t, DatePart::Month, "UTC"@)
}

/// The key of a time.
pub open spec fn part_of(t: int, g: Grid) -> Value {
    match g {
        Grid::Length(s) => Value::Time((t / s) * s),
        Grid::Months(n) => Value::Int(13 + ((month_of(t) - 13) / n) * n),
    }
}

/// What the key has of a value, time or not.
pub open spec fn value_of(v: Value, g: Grid) -> Value {
    match g {
        Grid::Length(s) => opentide_semantics::number::bin(
            v,
            Value::Duration(s),
            match one(v) {
                Value::Time(_) => Value::Time(0),
                Value::Duration(_) => Value::Duration(0),
                _ => Value::Int(0),
            },
        ),
        Grid::Months(n) => opentide_semantics::number::bin(
            match v {
                Value::Time(t) => arithmetic(
                    Operation::Add,
                    arithmetic(
                        Operation::Multiply,
                        Value::Int(date_part(t, DatePart::Year, "UTC"@)),
                        Value::Int(12),
                    ),
                    Value::Int(date_part(t, DatePart::Month, "UTC"@)),
                ),
                _ => Value::Missing,
            },
            Value::Int(n),
            Value::Int(13),
        ),
    }
}

/// What it reads of a row whose time is in a column.
pub open spec fn part_read(tc: Text, g: Grid) -> spec_fn(Record) -> Value {
    |row: Record| value_of(seen(row, tc), g)
}

/// The calendar of a time that 64 bits of nanoseconds hold: its year has four digits.
proof fn lemma_dated(t: int)
    requires
        i64::MIN <= t <= i64::MAX,
    ensures
        0 <= date_part(t, DatePart::Year, "UTC"@) < 10000,
        1 <= date_part(t, DatePart::Month, "UTC"@) <= 12,
{
    crate::clock::lemma_calendar(t);
}

/// Of a time, it is its key.
pub proof fn lemma_part(row: Record, tc: Text, t: int, g: Grid)
    requires
        seen(row, tc) == Value::Time(t),
        is_width(g),
        i64::MIN <= t <= i64::MAX,
        g matches Grid::Length(s) ==> i64::MIN + s <= t,
    ensures
        (part_read(tc, g))(row) == part_of(t, g),
{
    match g {
        Grid::Length(s) => {
            super::windows::frames::lemma_steps(t, t, s);
        },
        Grid::Months(n) => {
            lemma_dated(t);
            let x = month_of(t);
            let steps = (x - 13) / n;
            super::windows::frames::lemma_steps(x - 13, x - 13, n);
            assert(opentide_semantics::number::down(x - 13, n) == steps);
            assert(13 + steps * n <= x);
            assert(x - n < 13 + steps * n);
        },
    }
}

/// The unit of a number's key is one that tells numbers apart.
proof fn lemma_unit(n: nat)
    ensures
        opentide_semantics::value::two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_unit((n - 1) as nat);
    }
}

/// Two times have one key exactly where they lie in one part of the grid.
pub proof fn lemma_places(of: Correlation, a: int, b: int)
    requires
        span(of) is Some,
    ensures
        part_of(a, grid(of)) == part_of(b, grid(of)) <==> place(of, a) == place(of, b),
        key(part_of(a, grid(of))) == key(part_of(b, grid(of))) <==> place(of, a) == place(of, b),
{
    lemma_width(of);
    match grid(of) {
        Grid::Length(s) => {
            super::windows::frames::lemma_steps(a, b, s);
            assert(key(part_of(a, grid(of))) == opentide_semantics::value::Key::Time((a / s) * s));
            assert(key(part_of(b, grid(of))) == opentide_semantics::value::Key::Time((b / s) * s));
        },
        Grid::Months(n) => {
            let (x, y) = (month_of(a) - 13, month_of(b) - 13);
            super::windows::frames::lemma_steps(x, y, n);
            assert(place(of, a) == x / n);
            assert(place(of, b) == y / n);
            let (p, q) = (13 + (x / n) * n, 13 + (y / n) * n);
            let unit = opentide_semantics::value::two_to(1074) as int;
            lemma_unit(1074);
            assert(p * unit == q * unit <==> p == q) by (nonlinear_arith)
                requires
                    unit > 0,
            ;
            assert(key(part_of(a, grid(of))) == opentide_semantics::value::Key::Number(p * unit));
            assert(key(part_of(b, grid(of))) == opentide_semantics::value::Key::Number(q * unit));
        },
    }
}

// ---- no two times of one part are far apart ----
/// Where the first day of a month is, against the mean month from the year 0: within a few days.
proof fn lemma_month_start(year: int, month: int)
    requires
        0 <= year < 10000,
        1 <= month <= 12,
    ensures
        -3_453_895_000 <= 4800 * opentide_semantics::text::day_number(year, month, 1) - 146_097 * (
        12 * year + month) <= -3_453_870_000,
{
}

/// Two times in one part of a grid of months are nearer to each other than the longest time: 3,507
/// months are some 106,750 days.
pub proof fn lemma_far(of: Correlation, a: int, b: int)
    requires
        months(of) is Some,
        i64::MIN <= a <= i64::MAX,
        i64::MIN <= b <= i64::MAX,
        place(of, a) == place(of, b),
    ensures
        -i64::MAX < b - a < i64::MAX,
{
    lemma_width(of);
    let n = months(of)->0;
    crate::clock::lemma_calendar(a);
    crate::clock::lemma_calendar(b);
    let c = opentide_semantics::text::civil("UTC"@, a);
    let d = opentide_semantics::text::civil("UTC"@, b);
    let (x, y) = (12 * c.year + c.month - 13, 12 * d.year + d.month - 13);
    assert(place(of, a) == x / n);
    assert(place(of, b) == y / n);
    assert(-3507 < y - x < 3507) by (nonlinear_arith)
        requires
            x / n == y / n,
            0 < n <= 3507,
    ;
    lemma_month_start(c.year, c.month);
    lemma_month_start(d.year, d.month);
    let first = opentide_semantics::text::day_number(c.year, c.month, 1);
    let other = opentide_semantics::text::day_number(d.year, d.month, 1);
    assert(-106_750 < opentide_semantics::text::day_number(d.year, d.month, d.day)
        - opentide_semantics::text::day_number(c.year, c.month, c.day) < 106_750);
}

// ---- how it is evaluated ----
/// A part of the date of one value.
proof fn lemma_call_dated(
    e: Env,
    part: DatePart,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        one(v) == v,
    ensures
        call(e, dated(part, number(0))->Call_0, seq![v], false, inner) == Ok::<Value, Stop>(
            match v {
                Value::Time(t) => Value::Int(date_part(t, part, "UTC"@)),
                _ => Value::Missing,
            },
        ),
{
    reveal(call);
    reveal(function);
    let args = seq![v].map_values(|u: Value| one(u));
    assert(args =~= seq![v]);
    assert(args[0] == v);
}

/// A sum or a product of a whole number, or of nothing, and a whole number.
proof fn lemma_call_both(
    e: Env,
    f: means::Function,
    a: Value,
    b: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f == means::Function::Add || f == means::Function::Multiply,
        a is Int || a is Missing,
        b is Int || b is Missing,
    ensures
        call(e, f, seq![a, b], false, inner) == Ok::<Value, Stop>(
            arithmetic(
                if f == means::Function::Add {
                    Operation::Add
                } else {
                    Operation::Multiply
                },
                a,
                b,
            ),
        ),
{
    reveal(call);
    let of = seq![a, b];
    assert(of.map_values(|v: Value| one(v)) =~= of);
    assert(of[0] == a && of[1] == b);
    if a is Missing || b is Missing {
        assert(some_missing(of)) by {
            assert(of[0] is Missing || of[1] is Missing);
        }
    } else {
        assert(!some_missing(of));
        assert(!some_list(of, 0));
        if f == means::Function::Add {
            lemma_sum(e, of, inner);
        } else {
            lemma_product(e, of, inner);
        }
    }
}

/// What the sum of two is.
proof fn lemma_sum(e: Env, of: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, means::Function::Add, of, inner) == Ok::<Value, Stop>(
            arithmetic(Operation::Add, of[0], of[1]),
        ),
{
    hide(arithmetic);
    reveal(function);
}

/// And their product.
proof fn lemma_product(e: Env, of: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        function(e, means::Function::Multiply, of, inner) == Ok::<Value, Stop>(
            arithmetic(Operation::Multiply, of[0], of[1]),
        ),
{
    hide(arithmetic);
    reveal(function);
}

/// A call of one argument is worth what it is of that one's value.
proof fn lemma_unary(w: World, f: means::Function, x: means::Term, at: Scope, v: Value)
    requires
        term(w, x, at.part(0)) == Ok::<Value, Stop>(v),
    ensures
        term(w, means::Term::Call(f, seq![x], false), at) == call(
            w.env,
            f,
            seq![v],
            false,
            opentide_semantics::spelled::inner_of(w, f, at.part(1)),
        ),
{
    let args = seq![x];
    opentide_semantics::spelled::lemma_call(w, f, args, false, at);
    let h = opentide_semantics::spelled::nth_term(w, args, at);
    assert(h(0) == Ok::<Value, Stop>(v));
    crate::told::lemma_each(1, h);
    if let Ok(found) = opentide_semantics::env::each(1, h) {
        assert(h(0) == Ok::<Value, Stop>(found[0]));
        assert(found =~= seq![v]);
    }
}

/// And one of two.
proof fn lemma_binary(
    w: World,
    f: means::Function,
    x: means::Term,
    y: means::Term,
    at: Scope,
    a: Value,
    b: Value,
)
    requires
        term(w, x, at.part(0)) == Ok::<Value, Stop>(a),
        term(w, y, at.part(1)) == Ok::<Value, Stop>(b),
    ensures
        term(w, means::Term::Call(f, seq![x, y], false), at) == call(
            w.env,
            f,
            seq![a, b],
            false,
            opentide_semantics::spelled::inner_of(w, f, at.part(2)),
        ),
{
    let args = seq![x, y];
    opentide_semantics::spelled::lemma_call(w, f, args, false, at);
    let h = opentide_semantics::spelled::nth_term(w, args, at);
    assert(h(0) == Ok::<Value, Stop>(a));
    assert(h(1) == Ok::<Value, Stop>(b));
    crate::told::lemma_each(2, h);
    if let Ok(found) = opentide_semantics::env::each(2, h) {
        assert(h(0) == Ok::<Value, Stop>(found[0]));
        assert(h(1) == Ok::<Value, Stop>(found[1]));
        assert(found =~= seq![a, b]);
    }
}

/// The key of months at one place.
proof fn lemma_months_at(w: World, tc: Text, n: int, y: means::Term, at: Scope)
    requires
        crate::told::windowed::reads_row(w, y, read_of(Says::Column(tc))),
    ensures
        term(w, part_term(Grid::Months(n), y), at) == Ok::<Value, Stop>(
            (part_read(tc, Grid::Months(n)))(at.row),
        ),
{
    let v = seen(at.row, tc);
    assert(one(v) == v) by {
        opentide_semantics::value::lemma_one_is_settled(
            opentide_semantics::value::column(Value::Map(at.row), tc),
        );
    }
    // The count of months: its year and its month are read at places of their own.
    let count = month_term(y);
    let years = both(means::Function::Multiply, dated(DatePart::Year, y), number(12));
    let of_count = at.part(0);
    let of_years = of_count.part(0);
    let of_month = of_count.part(1);
    let of_year = of_years.part(0);
    assert(of_year.part(0).row == at.row);
    assert(of_month.part(0).row == at.row);
    crate::told::windowed::lemma_reads_row(w, y, read_of(Says::Column(tc)), of_year.part(0));
    crate::told::windowed::lemma_reads_row(w, y, read_of(Says::Column(tc)), of_month.part(0));
    let year = match v {
        Value::Time(t) => Value::Int(date_part(t, DatePart::Year, "UTC"@)),
        _ => Value::Missing,
    };
    let month = match v {
        Value::Time(t) => Value::Int(date_part(t, DatePart::Month, "UTC"@)),
        _ => Value::Missing,
    };
    let f_year = dated(DatePart::Year, y)->Call_0;
    let f_month = dated(DatePart::Month, y)->Call_0;
    lemma_unary(w, f_year, y, of_year, v);
    lemma_call_dated(
        w.env,
        DatePart::Year,
        v,
        opentide_semantics::spelled::inner_of(w, f_year, of_year.part(1)),
    );
    lemma_unary(w, f_month, y, of_month, v);
    lemma_call_dated(
        w.env,
        DatePart::Month,
        v,
        opentide_semantics::spelled::inner_of(w, f_month, of_month.part(1)),
    );
    opentide_semantics::spelled::lemma_const(w, Value::Int(12), of_years.part(1));
    let times = means::Function::Multiply;
    let plus = means::Function::Add;
    lemma_binary(w, times, dated(DatePart::Year, y), number(12), of_years, year, Value::Int(12));
    lemma_call_both(
        w.env,
        times,
        year,
        Value::Int(12),
        opentide_semantics::spelled::inner_of(w, times, of_years.part(2)),
    );
    let product = arithmetic(Operation::Multiply, year, Value::Int(12));
    lemma_binary(w, plus, years, dated(DatePart::Month, y), of_count, product, month);
    lemma_call_both(
        w.env,
        plus,
        product,
        month,
        opentide_semantics::spelled::inner_of(w, plus, of_count.part(2)),
    );
    let sum = arithmetic(Operation::Add, product, month);
    let f = part_term(Grid::Months(n), y)->Call_0;
    let inner = opentide_semantics::spelled::inner_of(w, f, at.part(1));
    lemma_unary(w, f, count, at, sum);
    assert(inner(0, sum) == Ok::<Value, Stop>(Value::Int(13))) by {
        opentide_semantics::spelled::lemma_const(w, Value::Int(13), at.part(1));
    }
    assert(one(sum) == sum);
    reveal(call);
    reveal(function);
    let args = seq![sum].map_values(|u: Value| one(u));
    assert(args =~= seq![sum]);
    assert(args[0] == sum);
}

/// The term reads the key of every row.
pub proof fn lemma_part_reads(w: World, tc: Text, g: Grid, y: means::Term)
    requires
        crate::told::windowed::reads_row(w, y, read_of(Says::Column(tc))),
    ensures
        crate::told::windowed::reads_row(w, part_term(g, y), part_read(tc, g)),
{
    let x = part_term(g, y);
    let read = part_read(tc, g);
    reveal(crate::told::gives);
    assert forall|at: Scope| #[trigger] crate::told::gives(w, x, at, read(at.row)) by {
        assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies (term(
            w,
            x,
            here,
        ) matches Ok(u) && u == read(at.row)) by {
            lemma_part_at(w, tc, g, y, here);
        }
    }
}

/// The same at one place.
pub proof fn lemma_part_at(w: World, tc: Text, g: Grid, y: means::Term, at: Scope)
    requires
        crate::told::windowed::reads_row(w, y, read_of(Says::Column(tc))),
    ensures
        term(w, part_term(g, y), at) == Ok::<Value, Stop>((part_read(tc, g))(at.row)),
{
    match g {
        Grid::Length(s) => {
            super::windows::drafted::lemma_bin_at(w, tc, s, y, at);
        },
        Grid::Months(n) => {
            lemma_months_at(w, tc, n, y, at);
        },
    }
}

// ---- how it is read ----
/// The grid that a correlation is lowered with.
pub(super) open spec fn width_of(of: Whole<'_>) -> Grid {
    match of.months {
        Some(n) => Grid::Months(n as int),
        None => Grid::Length(of.within.0 as int),
    }
}

/// Whether a draft of a term is read as nothing but this one.
pub open spec fn is_term(j: formal::Json, x: means::Term) -> bool {
    forall|y: means::Term| #[trigger] says_term(j, y) ==> y == x
}

/// The draft of a part of the date of a time.
spec fn dated_json(part: DatePart, of: formal::Json) -> formal::Json {
    formal::Json::Object(
        seq![
            ("call"@, formal::Json::Str("date_part"@)),
            ("args"@, formal::Json::List(seq![of])),
            ("part"@, part.formal()),
        ],
    )
}

/// It reads as that part, in UTC, which a part is where no zone is written.
proof fn lemma_dated_form(part: DatePart, of: formal::Json, x: means::Term) -> (y: means::Term)
    requires
        says_term(dated_json(part, of), x),
    ensures
        says_term(of, y),
        x == dated(part, y),
{
    reveal_names();
    let j = dated_json(part, of);
    let all = j->Object_0;
    let deep = lemma_read_term(j, x);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    reveal(opentide_semantics::form::term_form);
    reveal(opentide_semantics::form::function_form);
    reveal(opentide_semantics::form::date_part_form);
    let r = opentide_semantics::form::readers(deep);
    assert(opentide_semantics::form::function_form(r, j)
        == opentide_semantics::form::date_part_form(r, j));
    part.lemma_reads();
    assert(opentide_semantics::form::only(
        j,
        opentide_semantics::form::call_keys(seq!["part"@, "zone"@]),
    )) by {
        reveal(opentide_semantics::form::exactly);
        let keys = opentide_semantics::form::call_keys(seq!["part"@, "zone"@]);
        assert(keys[0] == "call"@ && keys[1] == "args"@ && keys[3] == "part"@);
    }
    let y = x->Call_1[0];
    assert(x->Call_1 =~= seq![y]);
    assert((r.term)(of) == Some(y));
    assert(says_term(of, y)) by {
        reveal(says_term);
    }
    y
}

/// The draft of the `bin` of a number of months.
spec fn months_json(n: int, of: formal::Json, origin: formal::Json) -> formal::Json {
    formal::Json::Object(
        seq![
            ("call"@, formal::Json::Str("bin"@)),
            ("args"@, formal::Json::List(seq![of])),
            ("width"@, formal::Json::Int(n)),
            ("origin"@, origin),
        ],
    )
}

/// It reads as that `bin`, from what the origin is read as.
proof fn lemma_months_form(n: int, of: formal::Json, origin: formal::Json, x: means::Term) -> (r: (
    means::Term,
    means::Term,
))
    requires
        0 < n <= i64::MAX,
        origin is Object,
        says_term(months_json(n, of, origin), x),
    ensures
        says_term(of, r.0),
        says_term(origin, r.1),
        x == means::Term::Call(
            means::Function::Bin {
                width: means::Choice::Set(Value::Int(n)),
                origin: Some(Box::new(r.1)),
            },
            seq![r.0],
            false,
        ),
{
    reveal_names();
    let j = months_json(n, of, origin);
    let all = j->Object_0;
    let deep = lemma_read_term(j, x);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    reveal(opentide_semantics::form::term_form);
    reveal(opentide_semantics::form::function_form);
    reveal(opentide_semantics::form::bin_form);
    let r = opentide_semantics::form::readers(deep);
    assert(opentide_semantics::form::function_form(r, j) == opentide_semantics::form::bin_form(
        r,
        j,
    ));
    let width = formal::Json::Int(n);
    assert(opentide_semantics::form::amount(width) == Some(means::Choice::Set(Value::Int(n)))) by {
        reveal(opentide_semantics::form::amount);
        reveal(opentide_semantics::form::number_or_duration);
        reveal(opentide_semantics::form::a_duration);
    }
    assert(opentide_semantics::form::only(
        j,
        opentide_semantics::form::call_keys(seq!["width"@, "origin"@]),
    )) by {
        reveal(opentide_semantics::form::exactly);
        let keys = opentide_semantics::form::call_keys(seq!["width"@, "origin"@]);
        assert(keys[0] == "call"@ && keys[1] == "args"@ && keys[3] == "width"@ && keys[4]
            == "origin"@);
    }
    let y = x->Call_1[0];
    assert(x->Call_1 =~= seq![y]);
    assert((r.term)(of) == Some(y));
    let o = *x->Call_0->Bin_origin->0;
    assert((r.term)(origin) == Some(o));
    assert(says_term(of, y) && says_term(origin, o)) by {
        reveal(says_term);
    }
    (y, o)
}

/// The names that these drafts are told apart by, letter by letter.
proof fn reveal_names() {
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("call");
    reveal_strlit("choose");
    reveal_strlit("bool");
    reveal_strlit("scalar");
    reveal_strlit("run");
    reveal_strlit("param");
    reveal_strlit("element");
    reveal_strlit("row");
    reveal_strlit("box");
    reveal_strlit("open");
    reveal_strlit("from");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("width");
    reveal_strlit("origin");
    reveal_strlit("part");
    reveal_strlit("zone");
    reveal_strlit("lower");
    reveal_strlit("upper");
    reveal_strlit("length");
    reveal_strlit("substring");
    reveal_strlit("concat");
    reveal_strlit("trim");
    reveal_strlit("replace");
    reveal_strlit("capture");
    reveal_strlit("split");
    reveal_strlit("join");
    reveal_strlit("truncate");
    reveal_strlit("cast");
    reveal_strlit("add");
    reveal_strlit("subtract");
    reveal_strlit("multiply");
    reveal_strlit("divide");
    reveal_strlit("modulo");
    reveal_strlit("abs");
    reveal_strlit("floor");
    reveal_strlit("ceil");
    reveal_strlit("sqrt");
    reveal_strlit("log");
    reveal_strlit("pow");
    reveal_strlit("round");
    reveal_strlit("least");
    reveal_strlit("greatest");
    reveal_strlit("coalesce");
    reveal_strlit("bin");
    reveal_strlit("date_diff");
    reveal_strlit("date_part");
}

/// A call of `add` or of `multiply` without options is one.
proof fn lemma_plain_call(name: Text, args: formal::Json, f: means::Function)
    requires
        name == "add"@ || name == "multiply"@,
        says_function(call_json(name, args), f),
    ensures
        f == if name == "add"@ {
            means::Function::Add
        } else {
            means::Function::Multiply
        },
{
    reveal_names();
    reveal(says_function);
    reveal(opentide_semantics::form::function_form);
    reveal_with_fuel(opentide_semantics::canonical::member, 3);
    let j = call_json(name, args);
    let of = j->Object_0;
    assert(of.drop_last().drop_last() =~= Seq::empty());
    assert(opentide_semantics::canonical::get(j, "call"@) == Some(formal::Json::Str(name)));
}

} // verus!

impl Whole<'_> {
    /// The key of the grid, of the time that a term reads: a `bin` of the time by the `timespan`,
    /// or of the number of its month by the months.
    #[verus_spec(r =>
        ensures
            is_width(width_of(*self)) ==> forall|t: means::Term| #[trigger]
                is_term(time.formal(), t) ==> is_term(r.formal(), part_term(width_of(*self), t)),
    )]
    pub(super) fn grid_key(&self, time: Term) -> Term {
        if let Some(months) = self.months {
            return number_of_months(time, months);
        }
        proof_decl! { let ghost time_j = time.formal(); }
        let width = self.within.json();
        proof_decl! { let ghost width_j = width; }
        let options = vec![("width", width)];
        proof! { assert(options@ =~= seq![("width", width_j)]); }
        let of = vec![time];
        proof_decl! { let ghost arguments = of@; }
        let r = Term::call_with("bin", of, options);
        proof! {
            let s = self.within.0 as int;
            let bin = bin_json(time_j, opentide_semantics::text::duration_text(s));
            assert(arguments.map_values(|t: Term| t.formal()) =~= seq![time_j]);
            assert(r.formal()->Object_0 =~= bin->Object_0);
            if 0 < s <= i64::MAX {
                assert forall|t: means::Term| #[trigger] is_term(time_j, t) implies is_term(
                    r.formal(),
                    part_term(Grid::Length(s), t),
                ) by {
                    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies x
                        == part_term(Grid::Length(s), t) by {
                        let y = lemma_bin_form(s, time_j, x);
                        assert(y == t);
                    }
                }
            }
        }
        r
    }
}

/// The part of the date of a time.
#[verus_spec(r =>
    ensures
        forall|t: means::Term| #[trigger]
            is_term(time.formal(), t) ==> is_term(r.formal(), dated(part, t)),
)]
fn part_of_date(time: Term, part: DatePart) -> Term {
    proof_decl! { let ghost time_j = time.formal(); }
    let word = part.json();
    proof_decl! { let ghost word_j = word; }
    let options = vec![("part", word)];
    proof! { assert(options@ =~= seq![("part", word_j)]); }
    let of = vec![time];
    proof_decl! { let ghost arguments = of@; }
    let r = Term::call_with("date_part", of, options);
    proof! {
        assert(arguments.map_values(|t: Term| t.formal()) =~= seq![time_j]);
        assert(r.formal()->Object_0 =~= dated_json(part, time_j)->Object_0);
        assert forall|t: means::Term| #[trigger] is_term(time_j, t) implies is_term(
            r.formal(),
            dated(part, t),
        ) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies x == dated(
                part,
                t,
            ) by {
                let y = lemma_dated_form(part, time_j, x);
                assert(y == t);
            }
        }
    }
    r
}

/// The number of a time's month: twelve times its year, and its month.
#[verus_spec(r =>
    ensures
        forall|t: means::Term| #[trigger]
            is_term(time.formal(), t) ==> is_term(r.formal(), month_term(t)),
)]
fn number_of_month(time: Term) -> Term {
    proof_decl! { let ghost time_j = time.formal(); }
    let again = time.again();
    let year = part_of_date(time, DatePart::Year);
    let month = part_of_date(again, DatePart::Month);
    let twelve = Term::constant(Constant::Int(12));
    proof_decl! {
        let ghost year_j = year.formal();
        let ghost month_j = month.formal();
        let ghost twelve_j = twelve.formal();
    }
    let of_years = vec![year, twelve];
    proof_decl! { let ghost first = of_years@; }
    let years = Term::call("multiply", of_years);
    proof_decl! { let ghost years_j = years.formal(); }
    let of_count = vec![years, month];
    proof_decl! { let ghost then = of_count@; }
    let count = Term::call("add", of_count);
    proof! {
        assert forall|t: means::Term| #[trigger] is_term(time_j, t) implies is_term(
            count.formal(),
            month_term(t),
        ) by {
            assert forall|c: means::Term| #[trigger] says_term(count.formal(), c) implies c
                == month_term(t) by {
                // The sum.
                lemma_plain_call("add"@, crate::made::each(then), c->Call_0);
                assert(crate::made::each(then)->List_0 =~= seq![years_j, month_j]);
                let sum = c->Call_1;
                assert(says_term(years_j, sum[0]) && says_term(month_j, sum[1])) by {
                    assert(crate::made::each(then)->List_0[0] == years_j);
                    assert(crate::made::each(then)->List_0[1] == month_j);
                }
                // The product.
                let p = sum[0];
                lemma_plain_call("multiply"@, crate::made::each(first), p->Call_0);
                assert(crate::made::each(first)->List_0 =~= seq![year_j, twelve_j]);
                let product = p->Call_1;
                assert(says_term(year_j, product[0]) && says_term(twelve_j, product[1])) by {
                    assert(crate::made::each(first)->List_0[0] == year_j);
                    assert(crate::made::each(first)->List_0[1] == twelve_j);
                }
                assert(product[1] == number(12)) by {
                    crate::told::lemma_constant_is(Constant::Int(12), product[1]->Const_0);
                }
                assert(is_term(year_j, dated(DatePart::Year, t)));
                assert(is_term(month_j, dated(DatePart::Month, t)));
                assert(product =~= seq![dated(DatePart::Year, t), number(12)]);
                assert(sum =~= seq![p, dated(DatePart::Month, t)]);
            }
        }
    }
    count
}

/// The `bin` of the number of a time's month by so many months, from January of the year 1.
#[verus_spec(r =>
    ensures
        0 < months <= 3507 ==> forall|t: means::Term| #[trigger]
            is_term(time.formal(), t) ==> is_term(
            r.formal(),
            part_term(Grid::Months(months as int), t),
        ),
)]
fn number_of_months(time: Term, months: i64) -> Term {
    proof_decl! { let ghost time_j = time.formal(); }
    let count = number_of_month(time);
    proof_decl! { let ghost count_j = count.formal(); }
    let origin = Term::constant(Constant::Int(13));
    proof_decl! { let ghost origin_term = origin; }
    let from = origin.json();
    let width = int(months);
    proof_decl! { let ghost (width_j, from_j) = (width, from); }
    let options = vec![("width", width), ("origin", from)];
    proof! { assert(options@ =~= seq![("width", width_j), ("origin", from_j)]); }
    let of = vec![count];
    proof_decl! { let ghost arguments = of@; }
    let r = Term::call_with("bin", of, options);
    proof! {
        let n = months as int;
        let from = origin_term.formal();
        assert(arguments.map_values(|t: Term| t.formal()) =~= seq![count_j]);
        assert(r.formal()->Object_0 =~= months_json(n, count_j, from)->Object_0);
        assert forall|t: means::Term| 0 < n <= 3507 && #[trigger] is_term(time_j, t) implies is_term(
            r.formal(),
            part_term(Grid::Months(n), t),
        ) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies x == part_term(
                Grid::Months(n),
                t,
            ) by {
                let (c, o) = lemma_months_form(n, count_j, from, x);
                // The origin.
                assert(o == number(13)) by {
                    crate::told::lemma_constant_is(Constant::Int(13), o->Const_0);
                }
                assert(is_term(count_j, month_term(t)));
                assert(c == month_term(t));
            }
        }
    }
    r
}

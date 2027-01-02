//! What the commands that compute over groups of rows give: `stats`, `chart`,
//! `eventstats`, `streamstats`, `top`, `rare`, `tstats` and `bin` (`bucket`,
//! `discretize`), and what each aggregate of `aggregates.toml` gives.
//!
//! Each command is a relation between the table before it and the table after it
//! ([`super::command`]). A form of a command that this file does not say is a box:
//! [`boxed`](super::boxed), and [`stops`] holds of it. "Splunk:" quotes what Splunk
//! Enterprise 10.6.1 answered (#5244, T5b of the SPL plan; the cases are in
//! [`checks::statistics`](super::checks::statistics)).
//!
//! # Aggregates
//!
//! An aggregate reads each value of a field that has several, and passes over a row
//! without the field ([`held_in`]). [`gives`] is what it may give of some rows: `Missing`
//! where it gives no field. A value that it copies is the same text ([`like`]), and a
//! number that it computes is the double nearest to the exact one, or the whole number
//! ([`is_number`]).
//!
//! The boxes are `mode`, `upperperc`, `percentile`, `estdc_error`, the rates, a
//! function the profile does not have, a field with a `*`, an `eval` without `as`, two
//! aggregates of one name, and one with the name of a field after `by`: Splunk refuses
//! the last four, or makes columns nobody can name.
//!
//! # Columns
//!
//! A table of groups has the fields after `by` and the aggregates, and no other. What is
//! known of a column that an aggregate wrote is any [`Column`] that all its values keep
//! to ([`honest`]), so a lowering may know less than there is to know; that it is a text
//! which something made is only known where what it was made of was one. `_time` as a
//! key may stay the event's own, or be a column from then on.
//!
//! # What this leaves out
//!
//! - Splunk gives a sum to the digits its numbers are written with (0.1 and 0.2 are 0.3),
//!   and shows `percent` and the time of `earliest_time` with six digits (`25.000000`): a
//!   module has the double, which Splunk compares too. Splunk adds doubles one after
//!   another (ten times 0.1 is not 1), and here a sum is the double nearest to the exact
//!   one.
//! - `count()` is `count(*)`, the values of each field in a column of its own, and with
//!   `as` Splunk refuses it: a box, as every aggregate of nothing in parentheses.
//! - `top` and `rare` also give a column `_tc`, the rows of the group, which `table`
//!   can name.
//! - A percentile of more than [`exact_until`] values is an estimate: any number.
//!   So is `estdc`, any count.
//! - A number that `eval` computed and that is whole may or may not count as a whole
//!   number to `median` (Splunk: of 1 and 2 as `i*1.0` it is 1.5, of 1 and 2 it is 2).
//! - `earliest` and `latest` say nothing where a row with the field has no time.
//! - `chart` orders its keys as `sort` does: where a number stands beside a text that
//!   begins with one or with a sign, the order is not said.
//! - `bin` of a number past 10^15 is not said, and a span such as 0.1, which no double
//!   is, is a box.
//!
//! Only ghost code: a normal build has none of it.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]
#[cfg(verus_keep_ghost)]
use super::super::super::plain;
#[cfg(verus_keep_ghost)]
use super::super::super::table::{Clock, Column, Kind};
#[cfg(verus_keep_ghost)]
use super::super::calls::numbers::double_of;
#[cfg(verus_keep_ghost)]
use super::super::terms::{
    Unit, between_ends, holds, in_window, instant, midnight, nanos, text_of, unit, written_number,
};
#[cfg(verus_keep_ghost)]
use super::super::values::typing::{checked, known, refused};
#[cfg(verus_keep_ghost)]
use super::super::values::{truth, value};
#[cfg(verus_keep_ghost)]
use super::super::{
    Layout, can_hold, column_of, field, is_arrival, known_of, may_have, place_of,
    plain as as_seconds, zone_of,
};
#[cfg(verus_keep_ghost)]
use super::rows::{
    alike_but, at, boxes, field_of, number_start, option, option_flag, option_says, options_in,
    picks, row_key, same_row, shown, starred, texts_held, texts_of, whole, window_refused,
};
#[cfg(verus_keep_ghost)]
use super::{Flow, Searched, boxed, of_events, on_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{deviation, mean, percentile_at, squares, sum, variance};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::time_or_missing;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{down, fraction, number, real_value, rounded, ten_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    civil, day_number, decimal, digits_value, fold, last_digits, leading, starts,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Order, Record, Text, Value, key, keys, listed, one, texts, then, turned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Half, Method, OfOne, Over};
use vstd::prelude::*;

verus! {

// ---- What is read
/// The aggregates that are said, each under its one name.
pub ghost enum Function {
    /// `count`, `c`.
    Count,
    /// `dc`, `distinct_count`.
    Distinct,
    /// `estdc`.
    Estimated,
    /// `sum`.
    Sum,
    /// `avg`, `mean`.
    Mean,
    /// `sumsq`.
    Squares,
    /// `min`.
    Least,
    /// `max`.
    Greatest,
    /// `range`.
    Range,
    /// `stdev` and `stdevp`.
    Deviation(Over),
    /// `var` and `varp`.
    Variance(Over),
    /// `perc95`, `p95`: the share, as a double.
    Percentile(Value),
    /// `exactperc95`.
    Exact(Value),
    /// `median`.
    Median,
    /// `values`.
    Values,
    /// `list`.
    List,
    /// `first`.
    First,
    /// `last`.
    Last,
    /// `earliest`.
    Earliest,
    /// `latest`.
    Latest,
    /// `earliest_time`.
    EarliestTime,
    /// `latest_time`.
    LatestTime,
}

/// The share of a percentile, as it stands after the function's name. Splunk:
/// `perc99.9`, `perc050`, `perc.5` and `perc1e1` are read, and of `perc-1` and
/// `perc100`: "Percentile must be a floating point number that is >= 0 and < 100."
pub open spec fn share(t: Text) -> Option<Value> {
    match written_number(t) {
        Some(n) if t[0] != '+' && t[0] != '-' && fraction(n).0 < 100 * fraction(n).1 => Some(
            real_value(fraction(n).0, fraction(n).1),
        ),
        _ => None,
    }
}

/// The aggregate of a function's name, in any case: Splunk: `sum(id) as a, SUM(id) as
/// b` are one.
pub open spec fn function(word: Text) -> Option<Function> {
    let w = fold(Case::Ascii, word);
    if w == "count"@ || w == "c"@ {
        Some(Function::Count)
    } else if w == "dc"@ || w == "distinct_count"@ {
        Some(Function::Distinct)
    } else if w == "estdc"@ {
        Some(Function::Estimated)
    } else if w == "sum"@ {
        Some(Function::Sum)
    } else if w == "avg"@ || w == "mean"@ {
        Some(Function::Mean)
    } else if w == "sumsq"@ {
        Some(Function::Squares)
    } else if w == "min"@ {
        Some(Function::Least)
    } else if w == "max"@ {
        Some(Function::Greatest)
    } else if w == "range"@ {
        Some(Function::Range)
    } else if w == "stdev"@ {
        Some(Function::Deviation(Over::Sample))
    } else if w == "stdevp"@ {
        Some(Function::Deviation(Over::Population))
    } else if w == "var"@ {
        Some(Function::Variance(Over::Sample))
    } else if w == "varp"@ {
        Some(Function::Variance(Over::Population))
    } else if w == "median"@ {
        Some(Function::Median)
    } else if w == "values"@ {
        Some(Function::Values)
    } else if w == "list"@ {
        Some(Function::List)
    } else if w == "first"@ {
        Some(Function::First)
    } else if w == "last"@ {
        Some(Function::Last)
    } else if w == "earliest"@ {
        Some(Function::Earliest)
    } else if w == "latest"@ {
        Some(Function::Latest)
    } else if w == "earliest_time"@ {
        Some(Function::EarliestTime)
    } else if w == "latest_time"@ {
        Some(Function::LatestTime)
    } else if starts(w, "exactperc"@) {
        match share(w.skip(9)) {
            Some(p) => Some(Function::Exact(p)),
            None => None,
        }
    } else if starts(w, "perc"@) {
        match share(w.skip(4)) {
            Some(p) => Some(Function::Percentile(p)),
            None => None,
        }
    } else if starts(w, "p"@) {
        match share(w.skip(1)) {
            Some(p) => Some(Function::Percentile(p)),
            None => None,
        }
    } else {
        None
    }
}

/// What an aggregate reads of a row.
pub(in crate::spl) ghost enum Of {
    /// Nothing: `count` alone counts the rows.
    Rows,
    /// A field.
    Field(Text),
    /// What `eval(…)` gives.
    Says(plain::Expr),
}

/// An aggregate that is said.
pub(in crate::spl) ghost struct Asked {
    /// The column it makes.
    pub name: Text,
    /// Its function.
    pub function: Function,
    /// What it reads.
    pub of: Of,
    /// What it reads, as it is written.
    pub text: Text,
}

/// What an aggregate reads, where that is said. A call other than `eval` is the name of
/// a field: Splunk: `stats sum(id) by h | stats max(sum(id))` is the greatest of the
/// column `sum(id)`, and `count(lower(u))` is 0.
pub(in crate::spl) open spec fn reads(of: Option<plain::Reads>, function: Function) -> Option<Of> {
    match of {
        None => if function is Count {
            Some(Of::Rows)
        } else {
            None
        },
        Some(plain::Reads::Name(_, name)) => if starred(name@) || name@.len() == 0 {
            None
        } else {
            Some(Of::Field(name@))
        },
        Some(plain::Reads::Call { text, word, inner }) => if word@ == "eval"@ {
            match inner {
                Some(e) => Some(Of::Says(e)),
                None => None,
            }
        } else if starred(text@) {
            None
        } else {
            Some(Of::Field(text@))
        },
        Some(plain::Reads::Other) => None,
    }
}

/// The column an aggregate makes without `as`: "the function as it is written", with
/// what it reads. Splunk: "You must specify a rename for the aggregation specifier on
/// the dynamically evaluated field".
pub(in crate::spl) open spec fn own_name(a: plain::Aggregation, of: Of) -> Option<Text> {
    match of {
        Of::Rows => Some(a.function@),
        Of::Field(name) => Some(a.function@ + "("@ + name + ")"@),
        Of::Says(_) => None,
    }
}

/// An aggregate of the search, where it is said.
pub(in crate::spl) open spec fn asked(item: plain::Item) -> Option<Asked> {
    match (item.asks, item.same) {
        (Some(a), Some((_, text))) => match function(a.function@) {
            Some(f) => match reads(a.of, f) {
                Some(of) => {
                    let name = match a.alias {
                        Some(alias) => Some(alias@),
                        None => own_name(a, of),
                    };
                    match name {
                        Some(name) => Some(Asked { name, function: f, of, text: text@ }),
                        None => None,
                    }
                },
                None => None,
            },
            None => None,
        },
        _ => None,
    }
}

/// The aggregates of a stage, all of which are said.
pub(in crate::spl) open spec fn all_asked(items: Seq<plain::Item>) -> Seq<Asked> {
    items.map_values(|i: plain::Item| asked(i)->0)
}

/// The names of the columns that some aggregates make.
pub(in crate::spl) open spec fn names_of(asks: Seq<Asked>) -> Seq<Text> {
    asks.map_values(|a: Asked| a.name)
}

/// Whether an aggregate has no column: "The same function of the same text written
/// twice, under whatever names, has only the last column" (`aggregates.toml`). Splunk:
/// so are `perc50(id)` and `p50.0(id)` one, and `dc(u)` and `estdc(u)`, `median(id)` and
/// `perc50(id)`, `count(eval(id>3))` and `count(eval(id > 3))` two.
pub(in crate::spl) open spec fn said_again(asks: Seq<Asked>, i: int) -> bool {
    exists|j: int|
        i < j < asks.len() && (#[trigger] asks[j]).function == asks[i].function && asks[j].text
            == asks[i].text
}

/// The aggregates that have a column.
pub(in crate::spl) open spec fn lasting(asks: Seq<Asked>) -> Seq<Asked> {
    Seq::new(asks.len(), |i: int| (i, asks[i])).filter(
        |p: (int, Asked)| !said_again(asks, p.0),
    ).map_values(|p: (int, Asked)| p.1)
}

/// Whether the names after `by` are said: each a field, once. Splunk: "Repeated
/// group-by field 'h'."
pub open spec fn keys_said(by: Seq<Text>) -> bool {
    by.no_duplicates() && forall|i: int|
        0 <= i < by.len() ==> !starred(#[trigger] by[i]) && by[i].len() > 0
}

/// Whether some aggregates are said beside the keys `by`. Splunk: "The output field 'h'
/// cannot have the same name as a group-by field", "1 duplicate rename field(s)", and
/// what the type check refuses of an expression.
pub(in crate::spl) open spec fn items_said(
    cols: Layout,
    items: Seq<plain::Item>,
    by: Seq<Text>,
) -> bool {
    let asks = all_asked(items);
    &&& items.len() > 0
    &&& forall|i: int| 0 <= i < items.len() ==> asked(#[trigger] items[i]) is Some
    &&& names_of(asks).no_duplicates()
    &&& forall|i: int|
        0 <= i < asks.len() ==> {
            let a = #[trigger] asks[i];
            &&& !starred(a.name) && a.name.len() > 0
            &&& !by.contains(a.name)
            &&& a.of matches Of::Says(e) ==> !refused(cols, e)
        }
}

// ---- The values of some rows
/// The values of a field, one by one: none where the row lacks it, and none of an empty
/// list.
pub open spec fn values_of(v: Value) -> Seq<Value> {
    if v is Missing {
        Seq::empty()
    } else {
        listed(one(v))
    }
}

/// What an aggregate reads of a row. A condition in `eval` gives 1 where it is true and
/// nothing else: Splunk: `count(eval(id>3))` counts the rows it is true of, and
/// `sum(eval(id>3))` is as much, `values(eval(id>3))` is 1.
pub(in crate::spl) open spec fn read_of(s: Searched, cols: Layout, row: Record, of: Of) -> Value {
    match of {
        Of::Rows => Value::Missing,
        Of::Field(name) => field_of(s, cols, row, name),
        Of::Says(e) => {
            let on = on_row(s, cols, row);
            if checked(e).0 is Bool {
                if truth(on, e) {
                    Value::Int(1)
                } else {
                    Value::Missing
                }
            } else {
                match value(on, e) {
                    Value::Bool(b) => if b {
                        Value::Int(1)
                    } else {
                        Value::Missing
                    },
                    v => v,
                }
            }
        },
    }
}

/// The values an aggregate reads of some rows, row by row.
pub(in crate::spl) open spec fn held_in(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    of: Of,
) -> Seq<Value>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else {
        held_in(s, cols, rows.drop_last(), of) + values_of(read_of(s, cols, rows.last(), of))
    }
}

/// Whether a character is a blank to an aggregate. Splunk 10.6.1: `sum` counts a 5 with a
/// vertical tab or a form feed on either side, and none with a 0x1C, a 0x85 or a no-break
/// space.
pub open spec fn is_blank(c: char) -> bool {
    c == ' ' || '\t' <= c <= '\r'
}

/// A text without the blanks around it.
pub open spec fn tidy(t: Text) -> Text
    decreases t.len(),
{
    if t.len() > 0 && is_blank(t[0]) {
        tidy(t.skip(1))
    } else if t.len() > 0 && is_blank(t.last()) {
        tidy(t.drop_last())
    } else {
        t
    }
}

/// The number a value is to an aggregate. Splunk: `sum` reads ` 7`, `7 `, a tab and 7,
/// `+4`, `5.`, `.5`, `1e1` and `010` as numbers, and `0x1A`, `1e400`, `Infinity`,
/// `1,000`, `5 a` and `""` as none.
pub open spec fn amount(x: Value) -> Option<Value> {
    match x {
        Value::Str(t) => written_number(tidy(t)),
        _ => number(as_seconds(x)),
    }
}

/// The numbers among some values. With `allnum=t` there are none where one of the values
/// is no number: Splunk: `stats allnum=t sum(n)` of 3, x is nothing, and `max(n)` is x.
pub open spec fn numbers_in(items: Seq<Value>, all: bool) -> Seq<Value> {
    if all && exists|i: int| 0 <= i < items.len() && amount(#[trigger] items[i]) is None {
        Seq::empty()
    } else {
        items.filter(|x: Value| amount(x) is Some).map_values(|x: Value| amount(x)->0)
    }
}

/// Whether a value is no text with a blank before or after it, which a percentile and the
/// median leave out, though `avg` counts it (#6137). Measured, Splunk 10.6.1,
/// tests/cases/spl.json: "stats: percentiles leave out a number with a blank beside it" (of
/// `1`, `4`, `x`, ` 9` and `8 `, `perc50` and `median` are of 1 and 4) and "stats: a
/// percentile is exact of few numbers among many texts".
pub open spec fn unblanked() -> spec_fn(Value) -> bool {
    |x: Value| x matches Value::Str(t) ==> tidy(t) == t
}

/// The texts of some values.
pub open spec fn texts_in(items: Seq<Value>) -> Seq<Text> {
    items.filter(|x: Value| text_of(x) is Some).map_values(|x: Value| text_of(x)->0)
}

// ---- What an aggregate gives
/// Whether a value is another one as Splunk has it: the same, or of the same text, a
/// time being its seconds.
pub open spec fn like(v: Value, x: Value) -> bool {
    v == x || text_of(v) is Some && text_of(v) == text_of(x)
}

/// Whether a value is a number that was computed: the whole number, or the double
/// nearest to it.
pub open spec fn is_number(v: Value, exact: (int, int)) -> bool {
    match v {
        Value::Int(n) => n * exact.1 == exact.0,
        Value::Real(_) => v == real_value(exact.0, exact.1),
        _ => false,
    }
}

/// Whether a value is this number, or nothing where there is none.
pub open spec fn same_number(v: Value, n: Value) -> bool {
    if n is Missing {
        v is Missing
    } else {
        (v is Int || v is Real) && key(v) == key(n)
    }
}

/// How two numbers stand.
pub open spec fn number_order(a: Value, b: Value) -> Order {
    keys(key(a), key(b))
}

/// Whether some numbers are others in order, the least first.
pub open spec fn in_size(items: Seq<Value>, sorted: Seq<Value>) -> bool {
    &&& sorted.to_multiset() == items.to_multiset()
    &&& forall|i: int, j: int|
        0 <= i < j < sorted.len() ==> !(number_order(
            #[trigger] sorted[i],
            #[trigger] sorted[j],
        ) is After)
}

/// How many values a percentile is exact of. Splunk: of the squares of 1 to n, `perc50`
/// is the value between the two in the middle up to n = 100, and for 101 it is 2602
/// where that is 2601; of 2000 values, 20 of them different, it is no more exact. (The
/// profile has 1000 different values.)
pub open spec fn exact_until() -> nat {
    100
}

/// The place of `exactperc` in `n` sorted values, from 0: the whole part of `n * p / 100`,
/// where the product and the quotient are each the double nearest. Splunk: `exactperc29`,
/// 57 and 58 of 1 to 100 are 30, 58 and 59, where `n * (p / 100)` gives one less; of 220
/// shares and counts where this, `n * (p / 100)` and the exact quotient part, each is by this.
pub open spec fn place_of_share(p: Value, n: nat) -> int {
    match double_of(fraction(p).0 * n, fraction(p).1) {
        Some((product, unit)) => match double_of(product, 100 * unit) {
            Some((top, under)) => down(top, under),
            None => 0,
        },
        None => 0,
    }
}

/// Where a character stands first in a text; its length where it is not there.
pub open spec fn first_of(t: Text, of: spec_fn(char) -> bool) -> nat
    decreases t.len(),
{
    if t.len() == 0 || of(t[0]) {
        0
    } else {
        1 + first_of(t.skip(1), of)
    }
}

/// How many places a written number has after its point, as `median` counts them: to its power
/// or its end, with the blanks behind it. Splunk: with `1. ` among them, 1 and 2 are not whole,
/// with `1 ` and `1.` they are.
pub open spec fn decimals(t: Text) -> nat {
    let point = first_of(t, |c: char| c == '.');
    if point < t.len() {
        first_of(t.skip(point as int + 1), |c: char| c == 'e' || c == 'E')
    } else {
        0
    }
}

/// The power of ten of a written number, as `median` reads it: none where it has a plus.
pub open spec fn power_read(t: Text) -> int {
    let from = first_of(t, |c: char| c == 'e' || c == 'E') + 1;
    if from >= t.len() || t[from as int] == '+' {
        0
    } else if t[from as int] == '-' {
        -(digits_value(t.skip(from as int + 1)) as int)
    } else {
        digits_value(t.skip(from as int)) as int
    }
}

/// Whether a blank that is no space and no tab stands behind the power of a written number: `median`
/// then reads no power. Splunk: of 1, 2, `1e-1` and a line feed it is 2, and of 1, 2, `1.5e1` and a
/// carriage return 1.5.
pub open spec fn power_ends(t: Text) -> bool {
    let from = first_of(t, |c: char| c == 'e' || c == 'E');
    exists|i: int| from < i < t.len() && '\n' <= #[trigger] t[i] <= '\r'
}

/// How sure it is that a value is a whole number to `median`: a whole number, or a text
/// with no more digits after the point than its power moves it by; not one with more, or
/// with a fraction; and nobody says of a double that is whole. Splunk, of 127 texts: `1e1`,
/// `2.`, `1.0e1`, `.5e1` and `1.00e2` are whole, and `2.0`, `20e-1`, `1.00e1` and `1.0e+1`
/// are not. Where no power is read ([`power_ends`]) the digits after the point alone decide.
pub open spec fn counts_whole(x: Value) -> Option<bool> {
    match (amount(x), x) {
        (Some(n), Value::Str(t)) => {
            let (top, under) = fraction(n);
            Some(
                if power_ends(t) {
                    decimals(t) == 0
                } else {
                    top % under == 0 && decimals(t) <= power_read(tidy(t))
                },
            )
        },
        (Some(n), _) => {
            let (top, under) = fraction(n);
            if top % under != 0 {
                Some(false)
            } else if x is Int {
                Some(true)
            } else {
                None
            }
        },
        (None, _) => None,
    }
}

/// `median`: "as `perc50`; of whole numbers it is a whole number, a half upwards"
/// (`aggregates.toml`). Splunk: of 1, 2 it is 2, of -1, -2 it is -1, of 1, `1e1` it is 6,
/// of 1, 4, 5, `100.0` it is 4.5. A number with a blank beside it has no place among them
/// ([`unblanked`]), and is asked all the same whether it is whole: of 1, 2, ` 1.5` it is 1.5,
/// of 1, 2, ` 1` it is 2. One that no double holds is none: of 1, 2, `1.5e+400` it is 2.
pub open spec fn middle(items: Seq<Value>, all: bool, sorted: Seq<Value>, v: Value) -> bool {
    let among = items.filter(|x: Value| amount(x) is Some);
    let half = percentile_at(sorted, (50, 1), Method::Linear);
    let up = Value::Int(rounded(fraction(half).0, fraction(half).1, Half::Up));
    let whole_ones = forall|i: int|
        0 <= i < among.len() ==> counts_whole(#[trigger] among[i]) == Some(true);
    let broken = exists|i: int|
        0 <= i < among.len() && counts_whole(#[trigger] among[i]) == Some(false);
    ||| !broken && same_number(v, up)
    ||| !whole_ones && same_number(v, half)
}

/// The least of some texts, or the greatest.
pub open spec fn outer_text(items: Seq<Text>, greatest: bool, v: Value) -> bool {
    if items.len() == 0 {
        v is Missing
    } else {
        exists|i: int|
            0 <= i < items.len() && like(v, Value::Str(#[trigger] items[i])) && forall|j: int|
                0 <= j < items.len() ==> !(texts(items[i], #[trigger] items[j]) is After
                    && !greatest) && !(texts(items[i], items[j]) is Before && greatest)
    }
}

/// `min` and `max`: "of the numbers where there is one, else of the texts. A number that
/// only looks otherwise (`010`) comes back as its value" (`aggregates.toml`). Splunk:
/// `min` of `""`, a is `""`.
pub open spec fn outer(items: Seq<Value>, all: bool, greatest: bool, v: Value) -> bool {
    let numbers = numbers_in(items, all);
    if numbers.len() == 0 {
        outer_text(texts_in(items), greatest, v)
    } else {
        exists|i: int|
            0 <= i < numbers.len() && #[trigger] is_outer(numbers, i, greatest) && (same_number(
                v,
                numbers[i],
            ) || like(v, numbers[i]))
    }
}

/// Whether the number at a place is the least of some numbers, or the greatest.
pub open spec fn is_outer(numbers: Seq<Value>, i: int, greatest: bool) -> bool {
    forall|j: int|
        0 <= j < numbers.len() ==> if greatest {
            !(number_order(numbers[i], #[trigger] numbers[j]) is Before)
        } else {
            !(number_order(numbers[i], #[trigger] numbers[j]) is After)
        }
}

/// `range`: "the greatest number less the least".
pub open spec fn spread_over(numbers: Seq<Value>, v: Value) -> bool {
    if numbers.len() == 0 {
        v is Missing
    } else {
        exists|i: int, j: int|
            0 <= i < numbers.len() && 0 <= j < numbers.len() && #[trigger] is_outer(
                numbers,
                i,
                true,
            ) && #[trigger] is_outer(numbers, j, false) && {
                let ((a, b), (c, d)) = (fraction(numbers[i]), fraction(numbers[j]));
                is_number(v, (a * d - c * b, b * d))
            }
    }
}

/// `values`: "`set`, sorted as texts" (`aggregates.toml`), each text once. Splunk: 10
/// and 010 are two, and of 120 values it gives 120.
pub open spec fn is_set(items: Seq<Value>, v: Value) -> bool {
    let (found, given) = (texts_in(items), texts_held(v));
    if found.len() == 0 {
        v is Missing
    } else {
        &&& !(v is Missing)
        &&& forall|i: int|
            0 <= i < given.len() ==> (#[trigger] given[i] matches Some(t) && found.contains(t))
        &&& forall|k: int| 0 <= k < found.len() ==> given.contains(Some(#[trigger] found[k]))
        &&& forall|i: int, j: int|
            0 <= i < j < given.len() ==> texts(
                (#[trigger] given[i])->0,
                (#[trigger] given[j])->0,
            ) is Before
    }
}

/// `list`: every value in the running order, the first 100 (`limits.conf`,
/// `list_maxsize`; Splunk: of 120 it gives 100, in `eventstats` and `streamstats` too).
pub open spec fn is_list(items: Seq<Value>, v: Value) -> bool {
    let n = if items.len() > 100 {
        100
    } else {
        items.len() as int
    };
    if n == 0 {
        v is Missing
    } else {
        !(v is Missing) && listed(one(v)).len() == n && forall|i: int|
            0 <= i < n ==> like(#[trigger] listed(one(v))[i], items[i])
    }
}

/// Whether a row has a value of what an aggregate reads.
pub(in crate::spl) open spec fn has_value(s: Searched, cols: Layout, row: Record, of: Of) -> bool {
    values_of(read_of(s, cols, row, of)).len() > 0
}

/// The row that `first` or `last` reads: of those that have the field, the first or the
/// last in the running order.
pub(in crate::spl) open spec fn end_row(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    of: Of,
    last: bool,
    i: int,
) -> bool {
    &&& has_value(s, cols, rows[i], of)
    &&& forall|j: int|
        0 <= j < rows.len() && has_value(s, cols, #[trigger] rows[j], of) ==> if last {
            j <= i
        } else {
            i <= j
        }
}

/// The instant of a row, by its `_time`.
pub open spec fn row_time(s: Searched, cols: Layout, row: Record) -> Option<int> {
    instant(field_of(s, cols, row, "_time"@))
}

/// The row that `earliest` or `latest` reads: "by `_time`, of the rows that have the
/// field"; among equal times the engine picks.
pub(in crate::spl) open spec fn timed_row(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    of: Of,
    last: bool,
    i: int,
) -> bool {
    &&& has_value(s, cols, rows[i], of)
    &&& forall|j: int|
        0 <= j < rows.len() && has_value(s, cols, #[trigger] rows[j], of) ==> if last {
            row_time(s, cols, rows[j])->0 <= row_time(s, cols, rows[i])->0
        } else {
            row_time(s, cols, rows[i])->0 <= row_time(s, cols, rows[j])->0
        }
}

/// Whether some row that has the field has no time. Splunk: `latest` takes such a row,
/// and `latest_time` is then 9223372036854775807.
pub(in crate::spl) open spec fn untimed(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    of: Of,
) -> bool {
    exists|j: int|
        0 <= j < rows.len() && has_value(s, cols, #[trigger] rows[j], of) && row_time(
            s,
            cols,
            rows[j],
        ) is None
}

/// Whether some row has a value of what an aggregate reads.
pub(in crate::spl) open spec fn some_has(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    of: Of,
) -> bool {
    exists|i: int| 0 <= i < rows.len() && has_value(s, cols, #[trigger] rows[i], of)
}

/// `count`: "the rows; of a field, its values; of a condition, the rows it is true of"
/// (`aggregates.toml`). Splunk: `count(u)` counts `""`, and each value of a list; without
/// any it is 0.
pub(in crate::spl) open spec fn counts_rows(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    of: Of,
    v: Value,
) -> bool {
    let n = if of is Rows {
        rows.len() as int
    } else {
        held_in(s, cols, rows, of).len() as int
    };
    is_number(v, (n, 1))
}

/// `first` and `last`: "the first or last row in the running order that has the field; of
/// a list, its last value".
pub(in crate::spl) open spec fn at_end(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    of: Of,
    last: bool,
    v: Value,
) -> bool {
    if some_has(s, cols, rows, of) {
        exists|i: int|
            0 <= i < rows.len() && #[trigger] end_row(s, cols, rows, of, last, i) && like(
                v,
                values_of(read_of(s, cols, rows[i], of)).last(),
            )
    } else {
        v is Missing
    }
}

/// `earliest` and `latest`: "by `_time`, of the rows that have the field; of a list, its
/// first value"; or, with `time`, `earliest_time` and `latest_time`: "the least and the
/// greatest `_time` of the rows that have the field".
pub(in crate::spl) open spec fn at_time(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    of: Of,
    last: bool,
    time: bool,
    v: Value,
) -> bool {
    if some_has(s, cols, rows, of) {
        untimed(s, cols, rows, of) || exists|i: int|
            0 <= i < rows.len() && #[trigger] timed_row(s, cols, rows, of, last, i) && like(
                v,
                if time {
                    field_of(s, cols, rows[i], "_time"@)
                } else {
                    values_of(read_of(s, cols, rows[i], of))[0]
                },
            )
    } else {
        v is Missing
    }
}

/// What an aggregate may give of some rows in the running order; `Missing` where it
/// gives nothing. `all` is `allnum=t`.
pub(in crate::spl) open spec fn gives(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    all: bool,
    a: Asked,
    v: Value,
) -> bool {
    let items = held_in(s, cols, rows, a.of);
    let numbers = numbers_in(items, all);
    match a.function {
        Function::Count => counts_rows(s, cols, rows, a.of, v),
        Function::Distinct => is_number(v, (texts_in(items).to_set().len() as int, 1)),
        Function::Estimated => v matches Value::Int(n) && n >= 0 && (n == 0 <==> texts_in(
            items,
        ).len() == 0),
        // Splunk: each of the numbers' functions gives no field where there is none.
        Function::Sum => if numbers.len() == 0 {
            v is Missing
        } else {
            is_number(v, sum(numbers))
        },
        Function::Mean => if numbers.len() == 0 {
            v is Missing
        } else {
            same_number(v, mean(numbers))
        },
        Function::Squares => if numbers.len() == 0 {
            v is Missing
        } else {
            is_number(v, squares(numbers))
        },
        Function::Least => outer(items, all, false, v),
        Function::Greatest => outer(items, all, true, v),
        Function::Range => spread_over(numbers, v),
        // "of a sample; 0 for one value".
        Function::Deviation(over) => if numbers.len() == 0 {
            v is Missing
        } else {
            same_number(v, deviation(numbers, over, OfOne::Zero))
        },
        Function::Variance(over) => if numbers.len() == 0 {
            v is Missing
        } else {
            same_number(v, variance(numbers, over, OfOne::Zero))
        },
        // "`percentile`, linear".
        Function::Percentile(p) => {
            let numbers = numbers_in(items.filter(unblanked()), all);
            if numbers.len() == 0 {
                v is Missing
            } else if numbers.len() > exact_until() {
                v is Int || v is Real
            } else {
                exists|sorted: Seq<Value>| #[trigger]
                    in_size(numbers, sorted) && same_number(
                        v,
                        percentile_at(sorted, fraction(p), Method::Linear),
                    )
            }
        },
        // "the value at the place floor(n·p), from 0, of the sorted ones" ([`place_of_share`]);
        // Splunk: of 3000 values it still is.
        Function::Exact(p) => {
            let numbers = numbers_in(items.filter(unblanked()), all);
            if numbers.len() == 0 {
                v is Missing
            } else {
                exists|sorted: Seq<Value>| #[trigger]
                    in_size(numbers, sorted) && same_number(
                        v,
                        sorted[place_of_share(p, numbers.len())],
                    )
            }
        },
        Function::Median => {
            let numbers = numbers_in(items.filter(unblanked()), all);
            if numbers.len() == 0 {
                v is Missing
            } else if numbers.len() > exact_until() {
                v is Int || v is Real
            } else {
                exists|sorted: Seq<Value>| #[trigger]
                    in_size(numbers, sorted) && middle(items, all, sorted, v)
            }
        },
        Function::Values => is_set(items, v),
        Function::List => is_list(items, v),
        Function::First => at_end(s, cols, rows, a.of, false, v),
        Function::Last => at_end(s, cols, rows, a.of, true, v),
        Function::Earliest => at_time(s, cols, rows, a.of, false, false, v),
        Function::Latest => at_time(s, cols, rows, a.of, true, false, v),
        Function::EarliestTime => at_time(s, cols, rows, a.of, false, true, v),
        Function::LatestTime => at_time(s, cols, rows, a.of, true, true, v),
    }
}

// ---- What is known of the columns
/// What is known of what an aggregate reads.
pub(in crate::spl) open spec fn known_read(cols: Layout, of: Of) -> Column {
    match of {
        Of::Rows => Column { kind: Kind::Num, list: false, evaluated: false },
        Of::Field(name) => known_of(cols, name),
        Of::Says(e) => known(cols, e),
    }
}

/// Whether an aggregate may give a text that something made.
pub(in crate::spl) open spec fn copies_made_text(cols: Layout, a: Asked) -> bool {
    &&& known_read(cols, a.of).kind is Str
    &&& a.function is Least || a.function is Greatest || a.function is Values || a.function is List
        || a.function is First || a.function is Last || a.function is Earliest
        || a.function is Latest
}

/// Whether what is said of a column is so: every row's value keeps to it. That it is a
/// text which something made, or a list that `eval` made, is said only where `text` and
/// `evaluated` allow it.
pub open spec fn honest(
    of: Column,
    text: bool,
    evaluated: bool,
    rows: Seq<Record>,
    place: Text,
) -> bool {
    &&& of.kind is Str ==> text
    &&& of.evaluated ==> evaluated
    &&& forall|i: int| 0 <= i < rows.len() ==> can_hold(of, at(#[trigger] rows[i], place))
}

/// What is known after a command that writes some columns and leaves the others: of
/// those it writes, `says` holds.
pub open spec fn written_over(
    before: Layout,
    after: Layout,
    names: Seq<Text>,
    says: spec_fn(Text, Column) -> bool,
) -> bool {
    &&& after == (Layout {
        known: after.known,
        clock: if names.contains("_time"@) {
            Clock::Column
        } else {
            before.clock
        },
        arrival: before.arrival && !names.contains("_indextime"@),
        ..before
    })
    &&& after.known.dom() == before.known.dom().union(names.to_set())
    &&& forall|name: Text| #[trigger]
        after.known.contains_key(name) ==> if names.contains(name) {
            says(name, after.known[name])
        } else {
            after.known[name] == before.known[name]
        }
}

// ---- Groups
/// How many of a row's keys are one key of a group: of each field the values with that
/// text, each with each of the next field. Splunk: `stats count by u` with u of x, y, x
/// gives x 2 and y 1; with `dedup_splitvals=t` each once.
pub open spec fn times_in(cells: Seq<Value>, k: Seq<Text>, once: bool) -> nat
    decreases k.len(),
{
    if k.len() == 0 || cells.len() != k.len() {
        1
    } else {
        let n = values_of(cells.last()).filter(|x: Value| text_of(x) == Some(k.last())).len();
        times_in(cells.drop_last(), k.drop_last(), once) * if once && n > 1 {
            1
        } else {
            n
        }
    }
}

/// The rows of a group, in their order, a row as often as it has the key. `cells` is
/// what a row has of the fields after `by`.
pub open spec fn members(
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
    once: bool,
) -> Seq<Record>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else {
        members(rows.drop_last(), cells, k, once) + Seq::new(
            times_in(cells(rows.last()), k, once),
            |i: int| rows.last(),
        )
    }
}

/// What a row has of some fields.
pub open spec fn cells_of(s: Searched, cols: Layout, by: Seq<Text>) -> spec_fn(Record) -> Seq<
    Value,
> {
    |row: Record| by.map_values(|name: Text| field_of(s, cols, row, name))
}

/// How two texts stand as keys of `chart`. Splunk: `chart count by v` gives `""`, -3, +4,
/// ` 7`, 9, 010, 10, 10.0, 1e1, 20, 100, B, a: numbers by size, before the texts that
/// begin with a letter. Where a text begins with a number or with a sign, its place
/// among numbers is not said (`Tied`).
pub open spec fn chart_order(a: Text, b: Text) -> Order {
    match (amount(Value::Str(a)), amount(Value::Str(b))) {
        (Some(x), Some(y)) => number_order(x, y),
        (None, None) => if number_start(a) is None && number_start(b) is None {
            texts(a, b)
        } else {
            Order::Tied
        },
        (Some(_), None) => if b.len() == 0 {
            Order::After
        } else if b[0] > '9' {
            Order::Before
        } else {
            Order::Tied
        },
        (None, Some(_)) => if a.len() == 0 {
            Order::Before
        } else if a[0] > '9' {
            Order::After
        } else {
            Order::Tied
        },
    }
}

/// How two groups stand: by their keys as texts, the first field first; or as `chart`
/// orders them. Splunk: `stats count by t` gives 10, 100, 20, 5.
pub open spec fn groups_order(a: Seq<Text>, b: Seq<Text>, chart: bool) -> Order
    decreases a.len(),
{
    if a.len() == 0 || a.len() != b.len() {
        Order::Tied
    } else {
        then(
            groups_order(a.drop_last(), b.drop_last(), chart),
            if chart {
                chart_order(a.last(), b.last())
            } else {
                texts(a.last(), b.last())
            },
        )
    }
}

/// Whether these are the keys of all groups that have a row, each once.
pub open spec fn all_groups(
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    n: nat,
    once: bool,
    ks: Seq<Seq<Text>>,
) -> bool {
    &&& ks.no_duplicates()
    &&& forall|k: Seq<Text>| #[trigger]
        ks.contains(k) <==> k.len() == n && members(rows, cells, k, once).len() > 0
}

/// Whether a row has these columns and no other, where it has them.
pub open spec fn only_has(cols: Layout, row: Record, names: Seq<Text>) -> bool {
    forall|i: int|
        0 <= i < shown(row).len() ==> exists|j: int|
            0 <= j < names.len() && (#[trigger] shown(row)[i]).0 == place_of(
                cols,
                #[trigger] names[j],
            )
}

/// Whether a row has what each aggregate gives of some rows.
pub(in crate::spl) open spec fn has_all(
    s: Searched,
    cols: Layout,
    of: Seq<Record>,
    all: bool,
    asks: Seq<Asked>,
    after: Layout,
    row: Record,
) -> bool {
    forall|j: int|
        0 <= j < asks.len() ==> gives(
            s,
            cols,
            of,
            all,
            #[trigger] asks[j],
            at(row, place_of(after, asks[j].name)),
        )
}

/// Whether a row has a group's keys, each a text.
pub open spec fn has_keys(after: Layout, by: Seq<Text>, k: Seq<Text>, row: Record) -> bool {
    forall|i: int|
        0 <= i < by.len() ==> text_of(at(row, place_of(after, #[trigger] by[i]))) == Some(k[i])
}

/// What is known of a table of groups: it has the fields after `by`, each with one value,
/// and some others.
pub open spec fn groups_layout(
    before: Layout,
    by: Seq<Text>,
    others: Seq<Text>,
    after: Flow,
) -> bool {
    let names = by + others;
    let cols = after.cols;
    &&& cols.closed && !cols.arrival && cols.elements == before.elements
    &&& cols.clock is Gone ==> !names.contains("_time"@) || before.clock is Gone
    &&& cols.clock is Column ==> names.contains("_time"@)
    &&& cols.clock is Own ==> by.contains("_time"@) && before.clock is Own
    &&& cols.known.dom() == names.to_set().filter(
        |name: Text| !(name == "_time"@ && cols.clock is Own),
    )
    &&& forall|i: int|
        0 <= i < by.len() ==> honest(
            known_of(cols, #[trigger] by[i]),
            known_of(before, by[i]).kind is Str,
            known_of(before, by[i]).evaluated,
            after.rows,
            place_of(cols, by[i]),
        ) && !known_of(cols, by[i]).list
}

/// Whether what is said of the columns of some aggregates is so.
pub(in crate::spl) open spec fn asks_honest(before: Layout, asks: Seq<Asked>, after: Flow) -> bool {
    forall|j: int|
        0 <= j < asks.len() ==> honest(
            known_of(after.cols, (#[trigger] asks[j]).name),
            copies_made_text(before, asks[j]),
            false,
            after.rows,
            place_of(after.cols, asks[j].name),
        )
}

/// The rows of a table of groups: a row for each, in the order of the keys. Without `by`
/// there is one row, where an aggregate has a value: Splunk: without rows, `stats count`
/// gives 0 and `stats sum(x)` no row. A group has its row though no aggregate has one.
pub(in crate::spl) open spec fn grouped(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    by: Seq<Text>,
    asks: Seq<Asked>,
    how: How,
    after: Flow,
) -> bool {
    let names = by + names_of(asks);
    &&& groups_layout(cols, by, names_of(asks), after) && asks_honest(cols, asks, after)
    &&& forall|i: int|
        0 <= i < after.rows.len() ==> only_has(after.cols, #[trigger] after.rows[i], names)
    &&& if by.len() == 0 {
        if after.rows.len() == 0 {
            has_all(s, cols, rows, how.all, asks, after.cols, Seq::empty())
        } else {
            after.rows.len() == 1 && shown(after.rows[0]).len() > 0 && has_all(
                s,
                cols,
                rows,
                how.all,
                asks,
                after.cols,
                after.rows[0],
            )
        }
    } else {
        exists|ks: Seq<Seq<Text>>| #[trigger]
            all_groups(rows, cells, by.len(), how.once, ks) && ks.len() == after.rows.len() && (
            forall|i: int, j: int|
                0 <= i < j < ks.len() ==> !(groups_order(
                    #[trigger] ks[i],
                    #[trigger] ks[j],
                    how.chart,
                ) is After)) && forall|i: int|
                0 <= i < ks.len() ==> {
                    &&& has_keys(after.cols, by, #[trigger] ks[i], after.rows[i])
                    &&& has_all(
                        s,
                        cols,
                        members(rows, cells, ks[i], how.once),
                        how.all,
                        asks,
                        after.cols,
                        after.rows[i],
                    )
                }
    }
}

/// How a table of groups is made.
pub ghost struct How {
    /// `allnum=t`.
    pub all: bool,
    /// `dedup_splitvals=t`.
    pub once: bool,
    /// In the order of `chart`.
    pub chart: bool,
}

// ---- stats and chart
/// `stats`: "a `group`: a row without a key is dropped, and a key of several values puts
/// the row under each, once more for each time a value is repeated" (`commands.toml`).
/// `partitions` says how it runs. `delim`, `where`, and what [`items_said`] and
/// [`keys_said`] do not say are boxes.
pub(in crate::spl) open spec fn stats_command(
    s: Searched,
    of: plain::Stage,
    counts: plain::Counts,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match counts.by {
        Some(by) if !counts.has_where && counts.over@.len() == 0 && options_in(
            of,
            seq!["allnum"@, "dedup_splitvals"@, "partitions"@],
        ) && option_flag(of, "allnum"@) && option_flag(of, "dedup_splitvals"@) && keys_said(
            texts_of(by@),
        ) && items_said(before.cols, counts.items@, texts_of(by@)) => {
            let by = texts_of(by@);
            grouped(
                s,
                before.cols,
                before.rows,
                cells_of(s, before.cols, by),
                by,
                lasting(all_asked(counts.items@)),
                How {
                    all: option_says(of, "allnum"@),
                    once: option_says(of, "dedup_splitvals"@),
                    chart: false,
                },
                after,
            )
        },
        _ => boxed(before, after),
    }
}

/// The fields a `chart` groups by: after `over`, then after `by`. None where one is no
/// name.
pub(in crate::spl) open spec fn chart_keys(counts: plain::Counts) -> Option<Seq<Text>> {
    match counts.by {
        Some(by) if forall|i: int|
            0 <= i < counts.over@.len() ==> (#[trigger] counts.over@[i]) is Some => Some(
            counts.over@.map_values(|n: Option<String>| n->0@) + texts_of(by@),
        ),
        _ => None,
    }
}

/// Whether an aggregate reads numbers: every one but the counts, those that copy values and
/// those that go by time.
pub open spec fn reads_numbers(f: Function) -> bool {
    match f {
        Function::Count
        | Function::Distinct
        | Function::Estimated
        | Function::Values
        | Function::List
        | Function::First
        | Function::Last
        | Function::Earliest
        | Function::Latest
        | Function::EarliestTime
        | Function::LatestTime => false,
        _ => true,
    }
}

/// Whether a field that an aggregate of numbers reads has a value that is none. Splunk's
/// `chart` then takes that value from the field for every aggregate and for the key:
/// `chart count max(h) by h` of texts gives no row, and `chart dc(h) max(h)` 0. An `eval`
/// is no field.
pub(in crate::spl) open spec fn chart_spoils(s: Searched, before: Flow, asks: Seq<Asked>) -> bool {
    exists|j: int|
        0 <= j < asks.len() && reads_numbers((#[trigger] asks[j]).function) && asks[j].of is Field
            && {
            let items = held_in(s, before.cols, before.rows, asks[j].of);
            exists|i: int| 0 <= i < items.len() && amount(#[trigger] items[i]) is None
        }
}

/// `chart`: "with one field, as `stats`; with two, whose second makes columns, a box"
/// (`commands.toml`), its rows in the order of [`chart_order`]. Splunk: at the start of a
/// search it has no row, also `chart count`; and one aggregate written twice is "specified
/// multiple times and renamed with conflicting field names". `agg`, `cont`, `format`,
/// `limit` and `sep` change nothing with one field. A table that it spoils
/// ([`chart_spoils`]) is a box.
pub(in crate::spl) open spec fn chart_command(
    s: Searched,
    of: plain::Stage,
    counts: plain::Counts,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    let asks = all_asked(counts.items@);
    match chart_keys(counts) {
        Some(by) if by.len() <= 1 && !counts.has_where && options_in(
            of,
            seq!["dedup_splitvals"@, "agg"@, "cont"@, "format"@, "limit"@, "sep"@],
        ) && option_flag(of, "dedup_splitvals"@) && keys_said(by) && items_said(
            before.cols,
            counts.items@,
            by,
        ) && lasting(asks) == asks && (first || !chart_spoils(s, before, asks)) => if first {
            after.rows.len() == 0 && groups_layout(before.cols, by, names_of(asks), after)
        } else {
            grouped(
                s,
                before.cols,
                before.rows,
                cells_of(s, before.cols, by),
                by,
                asks,
                How { all: false, once: option_says(of, "dedup_splitvals"@), chart: true },
                after,
            )
        },
        _ => boxed(before, after),
    }
}

// ---- eventstats and streamstats
/// Whether an aggregate may write its column: not one that holds a time, nor `_time` and
/// `_indextime` while they are the event's own.
pub open spec fn may_write(cols: Layout, name: Text) -> bool {
    super::rows::writable(cols, name)
}

/// Whether a row is another one with what each aggregate gives of some rows. Splunk: an
/// aggregate that has no value leaves the field as it was.
pub(in crate::spl) open spec fn row_with(
    s: Searched,
    cols: Layout,
    of: Seq<Record>,
    all: bool,
    asks: Seq<Asked>,
    after: Layout,
    was: Record,
    row: Record,
) -> bool {
    &&& alike_but(after, was, row, names_of(asks).map_values(|name: Text| column_of(name)))
    &&& forall|j: int|
        0 <= j < asks.len() ==> {
            let a = #[trigger] asks[j];
            let (old, new) = (at(was, column_of(a.name)), at(row, column_of(a.name)));
            ||| !(new is Missing) && gives(s, cols, of, all, a, new)
            ||| new == old && gives(s, cols, of, all, a, Value::Missing)
        }
}

/// The rows of a table with the aggregates beside them, each of the rows that `of` says
/// for its place. A row without a key stays as it was: Splunk: `eventstats count by u`:
/// "no count beside the row without u, and a list is one key" (`commands.toml`), whose
/// order counts; `""` and a list of no value are keys.
pub(in crate::spl) open spec fn beside(
    s: Searched,
    before: Flow,
    after: Flow,
    by: Seq<Text>,
    asks: Seq<Asked>,
    all: bool,
    of: spec_fn(int) -> Seq<Record>,
) -> bool {
    let cols = before.cols;
    &&& written_over(
        cols,
        after.cols,
        names_of(asks),
        |name: Text, c: Column|
            honest(
                c,
                (may_have(cols, name) ==> known_of(cols, name).kind is Str) && forall|j: int|
                    0 <= j < asks.len() && (#[trigger] asks[j]).name == name ==> copies_made_text(
                        cols,
                        asks[j],
                    ),
                may_have(cols, name) && known_of(cols, name).evaluated,
                after.rows,
                column_of(name),
            ),
    )
    &&& after.rows.len() == before.rows.len()
    &&& forall|i: int|
        0 <= i < before.rows.len() ==> if row_key(s, cols, by, #[trigger] before.rows[i]) is None {
            same_row(after.cols, after.rows[i], before.rows[i])
        } else {
            row_with(s, cols, of(i), all, asks, after.cols, before.rows[i], after.rows[i])
        }
}

/// The rows of some that have the same key as a row.
pub open spec fn of_key(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    rows: Seq<Record>,
    row: Record,
) -> Seq<Record> {
    rows.filter(|r: Record| row_key(s, cols, by, r) == row_key(s, cols, by, row))
}

/// Whether the aggregates of `eventstats` or `streamstats` are said, and may be written.
pub(in crate::spl) open spec fn beside_said(
    cols: Layout,
    counts: plain::Counts,
    by: Seq<Text>,
) -> bool {
    let asks = all_asked(counts.items@);
    &&& !counts.has_where && counts.over@.len() == 0
    &&& keys_said(by)
    &&& items_said(cols, counts.items@, by)
    &&& forall|i: int| 0 <= i < asks.len() ==> may_write(cols, (#[trigger] asks[i]).name)
}

/// `eventstats`: "a `window` over the whole partition; a row without a key keeps no
/// aggregate" (`commands.toml`). The rows and their order stay.
pub(in crate::spl) open spec fn eventstats_command(
    s: Searched,
    of: plain::Stage,
    counts: plain::Counts,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match counts.by {
        Some(by) if options_in(of, seq!["allnum"@]) && option_flag(of, "allnum"@) && beside_said(
            before.cols,
            counts,
            texts_of(by@),
        ) => {
            let by = texts_of(by@);
            beside(
                s,
                before,
                after,
                by,
                lasting(all_asked(counts.items@)),
                option_says(of, "allnum"@),
                |i: int| of_key(s, before.cols, by, before.rows, before.rows[i]),
            )
        },
        _ => boxed(before, after),
    }
}

/// The last `n` rows, all of them for 0.
pub open spec fn last_rows(rows: Seq<Record>, n: nat) -> Seq<Record> {
    if n == 0 || n >= rows.len() {
        rows
    } else {
        rows.skip(rows.len() - n)
    }
}

/// How many rows the window of a `streamstats` has; 0 is all. Splunk: "The streaming
/// window size 10001 is invalid (maximum size = 10000)."
pub(in crate::spl) open spec fn window_size(of: plain::Stage) -> Option<nat> {
    match option(of, "window"@) {
        None => Some(0),
        Some(t) => match whole(t) {
            Some(n) if n <= 10000 => Some(n),
            _ => None,
        },
    }
}

/// The rows that `streamstats` reads at a place: those before it and, but for
/// `current=f`, its own; of these the last `n`, and of these the ones with its key. With
/// `global=f` it is the last `n` of its key. Splunk: `streamstats window=2 list(id) by u`
/// gives a row its own id alone where the row before has another u, and with `global=f`
/// the id of the last row with that u too.
pub open spec fn up_to(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    rows: Seq<Record>,
    i: int,
    current: bool,
    n: nat,
    global: bool,
) -> Seq<Record> {
    let so_far = rows.take(
        if current {
            i + 1
        } else {
            i
        },
    );
    if global {
        of_key(s, cols, by, last_rows(so_far, n), rows[i])
    } else {
        last_rows(of_key(s, cols, by, so_far, rows[i]), n)
    }
}

/// An aggregate as `streamstats` gives it over a window: `perc50` is the value at a place,
/// as `exactperc50`. Splunk: `streamstats window=2 perc50(n)` of 1, 4, 9, 16 gives 1, 4, 9,
/// 16, where `median` gives 1, 2.5, 6.5, 12.5.
pub(in crate::spl) open spec fn windowed(a: Asked, n: nat) -> Asked {
    match a.function {
        Function::Percentile(p) if n > 0 => Asked { function: Function::Exact(p), ..a },
        _ => a,
    }
}

/// Whether a window has a field of several values of which an aggregate copies one. Splunk:
/// `streamstats window=1 first(l)` of a, b in the first and the third row gives b, and then
/// a: which value it is changes once a row has left the window; so with `earliest` and
/// `latest`, and `last` gives the last of them.
pub(in crate::spl) open spec fn window_spoils(
    s: Searched,
    before: Flow,
    asks: Seq<Asked>,
    n: nat,
) -> bool {
    n > 0 && exists|j: int, i: int|
        0 <= j < asks.len() && 0 <= i < before.rows.len() && copies_first(
            (#[trigger] asks[j]).function,
        ) && values_of(read_of(s, before.cols, #[trigger] before.rows[i], asks[j].of)).len() > 1
}

/// Whether an aggregate is `first`, `earliest` or `latest`.
pub open spec fn copies_first(f: Function) -> bool {
    f is First || f is Earliest || f is Latest
}

/// Whether one of some aggregates reads a column that one of them writes, or may: of an `eval(…)`
/// nothing is said here.
pub(in crate::spl) open spec fn reads_back(asks: Seq<Asked>) -> bool {
    exists|j: int, k: int|
        0 <= j < asks.len() && 0 <= k < asks.len() && may_read(
            #[trigger] asks[j],
            (#[trigger] asks[k]).name,
        )
}

/// Whether an aggregate may read a column.
pub(in crate::spl) open spec fn may_read(a: Asked, name: Text) -> bool {
    ||| a.of matches Of::Field(n) && n == name
    ||| a.of is Says
    ||| (a.function is Earliest || a.function is Latest) && name == "_time"@
}

/// `streamstats`: "a `window` up to the row, in the running order. Resets, `time_window`
/// … are a box" (`commands.toml`). An aggregate reads the rows as they came: Splunk:
/// `streamstats sum(n) as n` adds the old values. A table with [`window_spoils`] is a box.
///
/// So is one with `current=f` that [`reads_back`]: a row is then read after it was written. Splunk:
/// `current=f sum(n) as n` of 1 to 5 gives 1, 1, 2, 4, 8, and `current=f count as n sum(n) as s` has
/// 0, 1, 3, 6 for `s`.
pub(in crate::spl) open spec fn streamstats_command(
    s: Searched,
    of: plain::Stage,
    counts: plain::Counts,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match (counts.by, window_size(of)) {
        (Some(by), Some(n)) if options_in(of, seq!["allnum"@, "current"@, "global"@, "window"@])
            && option_flag(of, "allnum"@) && option_flag(of, "current"@) && option_flag(
            of,
            "global"@,
        ) && beside_said(before.cols, counts, texts_of(by@)) && !window_spoils(
            s,
            before,
            all_asked(counts.items@),
            n,
        ) && !(option(of, "current"@) is Some && !option_says(of, "current"@) && reads_back(
            lasting(all_asked(counts.items@)),
        )) => {
            let by = texts_of(by@);
            let current = option(of, "current"@) is None || option_says(of, "current"@);
            let global = option(of, "global"@) is None || option_says(of, "global"@);
            beside(
                s,
                before,
                after,
                by,
                lasting(all_asked(counts.items@)).map_values(|a: Asked| windowed(a, n)),
                option_says(of, "allnum"@),
                |i: int| up_to(s, before.cols, by, before.rows, i, current, n, global),
            )
        },
        _ => boxed(before, after),
    }
}

// ---- top and rare
/// What a `top` or `rare` is asked.
pub ghost struct Ranked {
    /// How many values of each group; 0 is all.
    pub most: nat,
    /// The fields.
    pub fields: Seq<Text>,
    /// The fields after `by`.
    pub by: Seq<Text>,
    /// The column of the counts.
    pub count: Text,
    /// Whether the rows have the column of the counts: `showcount`, true unless given.
    pub has_count: bool,
    /// The column of the shares.
    pub percent: Text,
    /// Whether the rows have the column of the shares: `showperc`, true unless given.
    pub has_percent: bool,
}

/// Where `by` stands among some words, or their number.
pub(in crate::spl) open spec fn by_at(words: Seq<plain::Word>) -> nat
    decreases words.len(),
{
    if words.len() == 0 || words[0].kind is Name && fold(Case::Ascii, words[0].name@) == "by"@ {
        0
    } else {
        1 + by_at(words.skip(1))
    }
}

/// The names of some words.
pub(in crate::spl) open spec fn word_names(words: Seq<plain::Word>) -> Seq<Text> {
    words.map_values(|w: plain::Word| w.name@)
}

/// Whether each of some words is the name of a field.
pub(in crate::spl) open spec fn all_names(words: Seq<plain::Word>) -> bool {
    forall|i: int|
        0 <= i < words.len() ==> (#[trigger] words[i]).kind is Name || words[i].kind is Quoted
            || words[i].kind is Call
}

/// What a `top` or `rare` is asked, where that is said: `top 5 a b by c`. Splunk: a number
/// beside `limit=`, a field twice, one with a `*`, and a column of the counts or the
/// shares that is one of the fields ("The output count field conflicts with the input
/// field", also with `showcount=f`) are refused. `otherstr`, and `useother=t` with its
/// row of the rest, are boxes.
pub(in crate::spl) open spec fn ranked(of: plain::Stage, words: Seq<plain::Word>) -> Option<
    Ranked,
> {
    let numbered = words.len() > 0 && words[0].kind is Number;
    let rest = if numbered {
        words.skip(1)
    } else {
        words
    };
    let split_at = by_at(rest) as int;
    let fields = rest.take(split_at);
    let by = rest.skip(split_at + 1);
    let most = match option(of, "limit"@) {
        Some(t) => if numbered {
            None
        } else {
            whole(t)
        },
        None => if numbered {
            whole(words[0].text@)
        } else {
            Some(10)
        },
    };
    let count = match option(of, "countfield"@) {
        Some(t) => t,
        None => "count"@,
    };
    let percent = match option(of, "percentfield"@) {
        Some(t) => t,
        None => "percent"@,
    };
    let names = word_names(fields) + word_names(by);
    if most is Some && options_in(
        of,
        seq!["limit"@, "countfield"@, "percentfield"@, "showcount"@, "showperc"@, "useother"@],
    ) && option_flag(of, "showcount"@) && option_flag(of, "showperc"@) && option_flag(
        of,
        "useother"@,
    ) && !option_says(of, "useother"@) && fields.len() > 0 && (split_at < rest.len() ==> by.len()
        > 0) && all_names(fields) && all_names(by) && keys_said(names) && count.len() > 0
        && percent.len() > 0 && count != percent && !names.contains(count) && !names.contains(
        percent,
    ) {
        Some(
            Ranked {
                most: most->0,
                fields: word_names(fields),
                by: word_names(by),
                count,
                has_count: option(of, "showcount"@) is None || option_says(of, "showcount"@),
                percent,
                has_percent: option(of, "showperc"@) is None || option_says(of, "showperc"@),
            },
        )
    } else {
        None
    }
}

/// How two groups of values stand in `top` or `rare`: by how often they are, the most or
/// the least first, and then by the values as texts, "the greatest value first among
/// equal counts" in `top` (`commands.toml`), the least in `rare`.
pub open spec fn rank_order(a: (nat, Seq<Text>), b: (nat, Seq<Text>), rare: bool) -> Order {
    let order = then(numbers_order(a.0, b.0), groups_order(a.1, b.1, false));
    if rare {
        order
    } else {
        turned(order)
    }
}

/// How two counts stand.
pub open spec fn numbers_order(a: nat, b: nat) -> Order {
    if a < b {
        Order::Before
    } else if a == b {
        Order::Tied
    } else {
        Order::After
    }
}

/// The groups of `top` or `rare` that are in the same group of `by` as one.
pub open spec fn with_same(ks: Seq<Seq<Text>>, n: int, k: Seq<Text>) -> Seq<Seq<Text>> {
    ks.filter(|other: Seq<Text>| other.take(n) == k.take(n))
}

/// Whether these are the keys that `top` or `rare` gives, a key being the values after
/// `by` and then those of the fields: of each group of `by`, the first `most` of all that
/// have a row; the groups in the order of their keys as texts.
pub open spec fn ranks(
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    of: Ranked,
    rare: bool,
    ks: Seq<Seq<Text>>,
) -> bool {
    let n = of.by.len() as int;
    let live = |k: Seq<Text>|
        k.len() == n + of.fields.len() && members(rows, cells, k, false).len() > 0;
    let ranked = |k: Seq<Text>| (members(rows, cells, k, false).len(), k.skip(n));
    &&& ks.no_duplicates()
    &&& forall|i: int| 0 <= i < ks.len() ==> live(#[trigger] ks[i])
    &&& forall|i: int, j: int|
        0 <= i < j < ks.len() ==> then(
            groups_order((#[trigger] ks[i]).take(n), (#[trigger] ks[j]).take(n), false),
            rank_order(ranked(ks[i]), ranked(ks[j]), rare),
        ) is Before
    &&& of.most > 0 ==> forall|i: int|
        0 <= i < ks.len() ==> with_same(ks, n, #[trigger] ks[i]).len() <= of.most
    &&& forall|k: Seq<Text>|
        live(k) && !(#[trigger] ks.contains(k)) ==> {
            &&& of.most > 0 && with_same(ks, n, k).len() == of.most
            &&& forall|i: int|
                0 <= i < ks.len() && (#[trigger] ks[i]).take(n) == k.take(n) ==> rank_order(
                    ranked(ks[i]),
                    ranked(k),
                    rare,
                ) is Before
        }
}

/// How many rows a group of `by` has that have every field, a row as often as it has the
/// key: what a share is a share of. Splunk: over three rows with l of q, r and one more
/// value each, `top l` gives q 100.000000 and the others 33.333333; of one row with a of 1
/// and l of x, x, y, `top a by l` gives x 2, 100.000000.
pub open spec fn rows_with(
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    g: Seq<Text>,
) -> nat {
    members(
        rows.filter(
            |row: Record|
                forall|i: int|
                    0 <= i < cells(row).len() ==> values_of(#[trigger] cells(row)[i]).len() > 0,
        ),
        |row: Record| cells(row).take(g.len() as int),
        g,
        false,
    ).len()
}

/// A count as a share in a hundred. Splunk holds the double, and shows six digits of it
/// (`33.333333`): of 1 in 3, `where percent=33.333333` keeps nothing and `where
/// percent>33.333333` keeps the row.
pub open spec fn share_of(count: nat, total: nat) -> (int, int) {
    ((count * 100) as int, total as int)
}

/// The columns `top` or `rare` gives beside its fields.
pub open spec fn ranked_names(of: Ranked) -> Seq<Text> {
    (if of.has_count {
        seq![of.count]
    } else {
        Seq::empty()
    }) + (if of.has_percent {
        seq![of.percent]
    } else {
        Seq::empty()
    })
}

/// What `top` or `rare` gives: "counts, sorted, cut to 10 in each group"
/// (`commands.toml`), with each count and its share.
pub open spec fn ranking(s: Searched, before: Flow, of: Ranked, rare: bool, after: Flow) -> bool {
    let by = of.by + of.fields;
    let others = ranked_names(of);
    let cells = cells_of(s, before.cols, by);
    let cols = after.cols;
    &&& groups_layout(before.cols, by, others, after)
    &&& forall|i: int|
        0 <= i < others.len() ==> honest(
            known_of(cols, #[trigger] others[i]),
            false,
            false,
            after.rows,
            place_of(cols, others[i]),
        )
    &&& exists|ks: Seq<Seq<Text>>| #[trigger]
        ranks(before.rows, cells, of, rare, ks) && ks.len() == after.rows.len() && forall|i: int|
            0 <= i < ks.len() ==> {
                let (k, row) = (#[trigger] ks[i], after.rows[i]);
                let count = members(before.rows, cells, k, false).len();
                &&& only_has(cols, row, by + others)
                &&& has_keys(cols, by, k, row)
                &&& of.has_count ==> is_number(at(row, place_of(cols, of.count)), (count as int, 1))
                &&& of.has_percent ==> is_number(
                    at(row, place_of(cols, of.percent)),
                    share_of(count, rows_with(before.rows, cells, k.take(of.by.len() as int))),
                )
            }
}

/// `top`.
pub(in crate::spl) open spec fn top_command(
    s: Searched,
    of: plain::Stage,
    words: Vec<plain::Word>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match ranked(of, words@) {
        Some(asks) => ranking(s, before, asks, false, after),
        None => boxed(before, after),
    }
}

/// `rare`: "Displays the least common values" (page "rare").
pub(in crate::spl) open spec fn rare_command(
    s: Searched,
    of: plain::Stage,
    words: Vec<plain::Word>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match ranked(of, words@) {
        Some(asks) if option(of, "useother"@) is None => ranking(s, before, asks, true, after),
        _ => boxed(before, after),
    }
}

// ---- Spans
/// What a `span=` cuts by.
pub ghost enum Span {
    /// A number: its digits as a whole number, and how many of them stand after the point.
    Number(nat, nat),
    /// So many nanoseconds.
    Fixed(int),
    /// So many days of the user's.
    Days(int),
}

/// 5 to the power of n.
pub open spec fn fives(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        1
    } else {
        5 * fives((n - 1) as nat)
    }
}

/// A `span`, where it is said: a number above 0 that a double is (`5`, `0.5`, not `0.1`),
/// or an amount and a unit, 1 without an amount (Splunk: `span=h` is `1h`). `1w`, `1mon`,
/// `1d@d` and the units below a second are boxes. Splunk: "The numerical span '0' is
/// invalid. It must be > 0", and so are `0h`, `-1h` and `1.5h`.
pub open spec fn span_of(t: Text) -> Option<Span> {
    let n = leading(t) as int;
    let rest = t.skip(n);
    if rest.len() == 0 {
        if n > 0 && digits_value(t) > 0 {
            Some(Span::Number(digits_value(t), 0))
        } else {
            None
        }
    } else if rest[0] == '.' {
        let digits = rest.skip(1);
        let size = digits_value(t.take(n) + digits);
        if digits.len() > 0 && leading(digits) == digits.len() && size > 0 && size % fives(
            digits.len(),
        ) == 0 {
            Some(Span::Number(size, digits.len()))
        } else {
            None
        }
    } else {
        let many = if n == 0 {
            1
        } else {
            digits_value(t.take(n)) as int
        };
        match unit(rest) {
            Some(Unit::Fixed(size)) if many > 0 => Some(Span::Fixed(many * size)),
            Some(Unit::Days(size)) if many > 0 && size == 1 => Some(Span::Days(many)),
            _ => None,
        }
    }
}

/// The span of `_time`: a number is one of seconds, a whole one (Splunk: `bin _time
/// span=3600` is `span=1h`, and 0.5 is "invalid").
pub open spec fn time_span(t: Text) -> Option<Span> {
    match span_of(t) {
        Some(Span::Number(size, digits)) => if digits == 0 {
            Some(Span::Fixed(size * nanos()))
        } else {
            None
        },
        span => span,
    }
}

/// The start of the span that an instant is in: "`bin _time span=1h` is cut from the
/// epoch and `span=1d` from the user's midnight" (`commands.toml`), several days from the
/// first of 1970. Splunk: `span=3d` of a time on the 101st day of 1970 is the start of
/// the 100th; before 1970 `span=1h` cuts towards 1970 (-3700 is -3600). None where it is
/// not said: several days before 1970.
pub open spec fn cut(zone: Text, span: Span, t: int) -> Option<int> {
    match span {
        Span::Number(..) => None,
        Span::Fixed(size) => if t >= 0 {
            Some(t - t % size)
        } else {
            Some(-((-t) - (-t) % size))
        },
        Span::Days(size) => {
            let c = civil(zone, t);
            let day = day_number(c.year, c.month, c.day);
            if day < 0 && size > 1 {
                None
            } else {
                Some(midnight(zone, day - day % size))
            }
        },
    }
}

// ---- bin
/// What a `bin` is asked: the field, the field it writes, and the span.
pub(in crate::spl) open spec fn binned(of: plain::Stage, words: Seq<plain::Word>) -> Option<
    (Text, Text, Span),
> {
    let to = if words.len() == 1 {
        0int
    } else {
        2int
    };
    match option(of, "span"@) {
        Some(t) if options_in(of, seq!["span"@]) && (words.len() == 1 || words.len() == 3 && fold(
            Case::Ascii,
            words[1].name@,
        ) == "as"@ && words[1].kind is Name) && all_names(words) && keys_said(seq![words[0].name@])
            && keys_said(seq![words[to].name@]) => {
            let name = words[0].name@;
            let span = if name == "_time"@ {
                time_span(t)
            } else {
                span_of(t)
            };
            match span {
                Some(span) => Some((name, words[to].name@, span)),
                None => None,
            }
        },
        _ => None,
    }
}

/// A number of units of 10^-d as a text, with d digits after the point: -50 with one is
/// `-5.0`.
pub open spec fn fixed_text(n: int, d: nat) -> Text {
    let size = if n < 0 {
        -n
    } else {
        n
    };
    let digits = decimal((size / ten_to(d) as int) as nat) + if d == 0 {
        Seq::empty()
    } else {
        "."@ + last_digits(size % ten_to(d) as int, d)
    };
    if n < 0 {
        "-"@ + digits
    } else {
        digits
    }
}

/// The range that a number is in: "of a number, the text `10-20`". Splunk: with span 5, 7
/// is `5-10` and -4 is `-5-0`; with 5.0 7 is `5.0-10.0`, and with 0.5 -4 is `-4.0--3.5`.
pub open spec fn range_text(x: Value, size: nat, d: nat) -> Text {
    let (n, under) = fraction(x);
    let low = down(n * ten_to(d), under * size) * size;
    fixed_text(low, d) + "-"@ + fixed_text(low + size, d)
}

/// Whether a text is a number of seconds to `bin` with a span of time: digits, with a
/// point after them and more digits perhaps, and a `-` before. Splunk: `+5`, `.5`, `1e3`
/// and ` 7` stay as they are.
pub open spec fn plain_number(t: Text) -> bool {
    let body = if t.len() > 0 && t[0] == '-' {
        t.skip(1)
    } else {
        t
    };
    let n = leading(body) as int;
    n > 0 && (n == body.len() || body[n] == '.' && leading(body.skip(n + 1)) == body.len() - n - 1)
}

/// What `bin` makes of one value; none where it is not said. What is no number, and a
/// list, stay as they are.
pub open spec fn bin_value(zone: Text, span: Span, v: Value) -> Option<Value> {
    if v is Missing || v is List {
        Some(v)
    } else {
        let x = match v {
            Value::Str(t) => written_number(t),
            _ => number(as_seconds(v)),
        };
        match (span, x) {
            (_, None) => Some(v),
            (Span::Number(size, d), Some(x)) => {
                let (n, under) = fraction(x);
                if -ten_to(15) * under <= n <= ten_to(15) * under {
                    Some(Value::Str(range_text(x, size, d)))
                } else {
                    None
                }
            },
            (_, Some(_)) => if v matches Value::Str(t) && !plain_number(t) {
                Some(v)
            } else {
                match instant(v) {
                    Some(t) if -ten_to(18) <= t <= ten_to(18) => match cut(zone, span, t) {
                        Some(start) => Some(Value::Time(start)),
                        None => None,
                    },
                    _ => None,
                }
            },
        }
    }
}

/// Whether `bin` cuts a value: one number that the span is for.
pub open spec fn cuts(span: Span, v: Value) -> bool {
    match v {
        Value::Missing | Value::List(_) => false,
        Value::Str(t) => written_number(t) is Some && (span is Number || plain_number(t)),
        _ => number(as_seconds(v)) is Some,
    }
}

/// What is known after `bin`: the field it writes. `_time` may stay the event's own, or
/// be a column from then on.
pub open spec fn bin_layout(before: Layout, name: Text, to: Text, after: Flow) -> bool {
    ||| to == "_time"@ && before.clock is Own && after.cols == before
    ||| written_over(
        before,
        after.cols,
        seq![to],
        |n: Text, c: Column|
            honest(
                c,
                known_of(before, name).kind is Str,
                known_of(before, name).evaluated,
                after.rows,
                column_of(to),
            ),
    )
}

/// Whether some row has a value of a field that `bin` cuts.
pub(in crate::spl) open spec fn some_cut(
    s: Searched,
    before: Flow,
    name: Text,
    span: Span,
) -> bool {
    exists|i: int|
        0 <= i < before.rows.len() && cuts(
            span,
            field_of(s, before.cols, #[trigger] before.rows[i], name),
        )
}

/// `bin`, `bucket` and `discretize`: "of `_time`, the start of the span; of a number, the
/// text `10-20`" (`commands.toml`). With `as`, the field stays and the other is written:
/// where the row has the field, and some row has a number that is cut; else it is taken
/// away. Splunk: `bin n span=5 as b` takes an old b from a row without n, copies a text of n
/// into b beside a row where n is 7, and takes b from every row where each n is a text. A
/// span of time cuts any field of seconds.
pub(in crate::spl) open spec fn bin_command(
    s: Searched,
    of: plain::Stage,
    words: Vec<plain::Word>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match binned(of, words@) {
        Some((name, to, span)) => {
            &&& bin_layout(before.cols, name, to, after)
            &&& after.rows.len() == before.rows.len()
            &&& forall|i: int|
                0 <= i < before.rows.len() ==> {
                    let (was, row) = (#[trigger] before.rows[i], after.rows[i]);
                    let v = field_of(s, before.cols, was, name);
                    let new = at(row, place_of(after.cols, to));
                    if v is Missing && to == name {
                        same_row(after.cols, row, moved_clock(before.cols, after.cols, was))
                    } else {
                        &&& shown(row).filter(|c: (Text, Value)| c.0 != column_of(to)) == shown(
                            was,
                        ).filter(|c: (Text, Value)| c.0 != column_of(to))
                        &&& after.cols.clock is Own && to != "_time"@ ==> at(row, "$time"@) == at(
                            was,
                            "$time"@,
                        )
                        &&& is_arrival(after.cols, "_indextime"@) ==> at(row, "$arrived"@) == at(
                            was,
                            "$arrived"@,
                        )
                        &&& if to != name && !some_cut(s, before, name, span) {
                            new is Missing
                        } else {
                            bin_value(zone_of(on_row(s, before.cols, was)), span, v) matches Some(x)
                                ==> like(new, x)
                        }
                    }
                }
        },
        None => boxed(before, after),
    }
}

/// A row whose event's own time and arrival are columns where the layout after says so:
/// the row is the same to a search.
pub open spec fn moved_clock(before: Layout, after: Layout, row: Record) -> Record {
    let timed = if before.clock is Own && after.clock is Column {
        super::rows::put(row, "_time"@, at(row, "$time"@))
    } else {
        row
    };
    if is_arrival(before, "_indextime"@) && !is_arrival(after, "_indextime"@) {
        super::rows::put(timed, "_indextime"@, at(row, "$arrived"@))
    } else {
        timed
    }
}

// ---- tstats
/// Whether a `tstats` counts an event: one of its source, in its window, that its terms
/// hold of. The last `earliest` and the last `latest` count (cases "tstats: the last of
/// two starts counts"); where it sets no window, the run's holds, with its edges.
pub(in crate::spl) open spec fn tstats_counts(s: Searched, of: plain::Tstats, row: Record) -> bool {
    let on = on_row(s, of_events(), row);
    &&& at(row, "$source"@) == Value::Str(
        match of.source {
            plain::Source::Model(name) => name@,
            _ => "events"@,
        },
    )
    &&& match of.terms {
        Some(search) => {
            &&& in_window(on, s.run, search, true)
            &&& search.terms matches Some(terms) ==> holds(on, terms)
        },
        None => between_ends(
            instant(field(on, "_time"@)),
            time_or_missing(s.run.start),
            time_or_missing(s.run.end),
            s.run.edges,
        ),
    }
}

/// Whether these are the events a `tstats` counts, each once, in any order: all of them,
/// or some with `summariesonly=t`: "which events are summarised, nobody can say"
/// (`commands.toml`).
pub(in crate::spl) open spec fn tstats_reads(
    s: Searched,
    of: plain::Tstats,
    some: bool,
    rows: Seq<Record>,
    places: Seq<int>,
) -> bool {
    &&& picks(of_events(), s.events, rows, places)
    &&& forall|i: int|
        0 <= i < places.len() ==> tstats_counts(s, of, s.events[#[trigger] places[i]])
    &&& !some ==> forall|k: int|
        0 <= k < s.events.len() && tstats_counts(s, of, #[trigger] s.events[k]) ==> places.contains(
            k,
        )
}

/// Whether `tstats` has an aggregate. Splunk: "The tstats / mstats command cannot apply
/// eval function to aggregation function", "Unknown function: list", and "_time
/// aggregations are not yet supported except for
/// count/min/max/range/earliest/latest".
pub(in crate::spl) open spec fn tstats_has(a: Asked) -> bool {
    &&& !(a.of is Says) && !(a.function is List)
    &&& a.of == Of::Field("_time"@) ==> a.function is Count || a.function is Least
        || a.function is Greatest || a.function is Range || a.function is Earliest
        || a.function is Latest
}

/// What an event has of the fields after the `by` of a `tstats`: `_time` cut to its span,
/// and `fillnull_value=` where it lacks a field.
pub(in crate::spl) open spec fn tstats_cells(
    s: Searched,
    by: Seq<Text>,
    span: Option<Span>,
    fill: Option<Text>,
) -> spec_fn(Record) -> Seq<Value> {
    |row: Record|
        by.map_values(
            |name: Text|
                {
                    let v = field_of(s, of_events(), row, name);
                    if name == "_time"@ {
                        match event_cut(s, span, row) {
                            Some(start) => Value::Time(start),
                            None => Value::Missing,
                        }
                    } else {
                        match fill {
                            Some(t) if v is Missing => Value::Str(t),
                            _ => v,
                        }
                    }
                },
        )
}

/// The start of the span that an event is in.
pub(in crate::spl) open spec fn event_cut(s: Searched, span: Option<Span>, row: Record) -> Option<
    int,
> {
    match (span, at(row, "$time"@)) {
        (Some(span), Value::Time(t)) => cut(zone_of(on_row(s, of_events(), row)), span, t),
        _ => None,
    }
}

/// `tstats`: "a source, its filter and a `group`" (`commands.toml`) of the events, at the
/// start of a search only ("This command must be the first command of a search"). The
/// options `allow_old_summaries`, `local`, `include_reduced_buckets` and `chunk_size` say
/// how it runs. `prestats=t`, `append=t`, `by _time` without a `span`, whose span Splunk
/// picks, and an empty `fillnull_value` ("It must be a non-empty string") are boxes, and
/// so is a `span` without `_time`.
pub(in crate::spl) open spec fn tstats_command(
    s: Searched,
    of: plain::Stage,
    tstats: plain::Tstats,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    let asks = all_asked(tstats.items@);
    let span = match option(of, "span"@) {
        Some(t) => time_span(t),
        None => None,
    };
    let fill = option(of, "fillnull_value"@);
    match tstats.by {
        Some(by) if first && !tstats.has_macro && !(tstats.source is Other) && options_in(
            of,
            seq![
                "summariesonly"@,
                "prestats"@,
                "append"@,
                "fillnull_value"@,
                "span"@,
                "datamodel"@,
                "allow_old_summaries"@,
                "local"@,
                "include_reduced_buckets"@,
                "chunk_size"@,
            ],
        ) && option_flag(of, "summariesonly"@) && option_flag(of, "prestats"@) && !option_says(
            of,
            "prestats"@,
        ) && option_flag(of, "append"@) && !option_says(of, "append"@) && fill != Some(
            Seq::<char>::empty(),
        ) && keys_said(texts_of(by@)) && items_said(of_events(), tstats.items@, texts_of(by@)) && (
        forall|i: int| 0 <= i < asks.len() ==> tstats_has(#[trigger] asks[i])) && (texts_of(
            by@,
        ).contains("_time"@) <==> span is Some) && (option(of, "span"@) is Some ==> span is Some)
            && (span is Some ==> forall|k: int|
            0 <= k < s.events.len() ==> event_cut(s, span, #[trigger] s.events[k]) is Some) => {
            let by = texts_of(by@);
            exists|rows: Seq<Record>, places: Seq<int>| #[trigger]
                tstats_reads(s, tstats, option_says(of, "summariesonly"@), rows, places) && grouped(
                    s,
                    of_events(),
                    rows,
                    tstats_cells(s, by, span, fill),
                    by,
                    lasting(asks),
                    How { all: false, once: false, chart: false },
                    after,
                )
        },
        _ => boxed(before, after),
    }
}

// ---- Where Splunk fails the search
/// Whether Splunk may fail the search at one of these commands, where the table before
/// it is `before`: at a form that is a box, among them all that it refuses; at a `tstats`
/// of a data model that it does not have ("Data model 'Endpoint' was not found"); and at
/// one with a window that Splunk refuses ([`window_refused`]).
pub(in crate::spl) open spec fn stops(
    s: Searched,
    of: plain::Stage,
    first: bool,
    before: Flow,
) -> bool {
    ||| boxes(s, of, first, before)
    ||| of.does matches plain::Does::Tstats(tstats) && tstats.source is Model
    ||| of.does matches plain::Does::Tstats(tstats) && (tstats.terms matches Some(search)
        && window_refused(s, search, true))
}

} // verus!

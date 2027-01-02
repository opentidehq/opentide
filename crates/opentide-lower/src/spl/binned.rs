//! `bin _time span=…`: the start of the span that a row's time is in.
//!
//! What is proved: each row has the time that the meaning's [`cut`](stages::cut) gives, in `_time`
//! or in the field after `as`, and what is known of the columns is that. The meaning says it for
//! the times up to September 2001 (10^18 nanoseconds); [`cut_value`] is the same of every time.
//!
//! Left out of what is said, by name ([`told_bin`]):
//! - a field that is not `_time`: a number becomes a text like `10-20`;
//! - a span of several days, and one that 64 bits do not hold in nanoseconds;
//! - a field after `as` that has the event's own time or arrival, or a time;
//! - every other option, and `bin` without `span`.
//!
//! Out of reach ([`bin_in_reach`]) is a row whose time is before 1970, which Splunk cuts towards
//! 1970 and `bin` of a module away from it; and with a span of a day, one whose midnight 64 bits
//! do not hold, a zone that is a day or more off, and a user's zone that is not known. So is a
//! `_time` that a list of one null stands in.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, as_map};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fits, fold};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one, own as is_own};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
#[cfg(verus_keep_ghost)]
use opentide_semantics::zone::{ahead, within_a_day};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::{
    cell, is_plain_row, lemma_column_of, lemma_left_row, lemma_one_twice, lemma_put,
    lemma_reads_itself, lemma_same_row, lemma_seen, lemma_shown, lemma_time_names,
};
#[cfg(verus_keep_ghost)]
use super::extracted::holds_or_not;
#[cfg(verus_keep_ghost)]
use super::extracted_said::lemma_field_cell;
#[cfg(verus_keep_ghost)]
use super::flows::{
    asks_of, cols_of, flows, is_among, is_given, is_row, lemma_asked, lemma_goes_on_itself,
    lemma_wider_flow, names, rows_in,
};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    at, field_of, option, options_in, put as put_in_row, same_row, shown, writable,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    self as stages, Span, bin_command, bin_layout, bin_value, binned as binned_as, cuts,
    moved_clock, some_cut, time_span,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, command, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::terms::ahead_at;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Layout, On, can_hold, column_of, field, is_arrival, known_of, place_of, zone_of,
};
use super::pins::put;
#[cfg(verus_keep_ghost)]
use super::pins::{
    flow_alike, is_held, is_read, lemma_places_read, lemma_put_flow, loosely, put_from, row_alike,
    set_layout, written,
};
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::{Stage, Word};
#[cfg(verus_keep_ghost)]
use super::renamed::lemma_known_held;
#[cfg(verus_keep_ghost)]
use super::staged::{given, in_reach, reached, stage_said, told_stage};
#[cfg(verus_keep_ghost)]
use super::stopped::carries;
#[cfg(verus_keep_ghost)]
use super::table::one_of;
use super::table::{Column, Kind, Table};
use super::time::{characters, lowered, span};
#[cfg(verus_keep_ghost)]
use super::times::{lemma_bin_none, lemma_bin_worth, small, start_in};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::put_in;
#[cfg(verus_keep_ghost)]
use crate::told::applied::lemma_same_columns;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::worth;

verus! {

// ---- What is said
/// Whether a span is one that a module cuts by.
pub(in crate::spl) open spec fn told_span(of: Option<Span>) -> bool {
    match of {
        Some(Span::Fixed(width)) => 0 < width <= i64::MAX,
        Some(Span::Days(many)) => many == 1,
        _ => false,
    }
}

/// Whether something is said of a `bin` of these words.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_bin(cols: Layout, of: Stage, words: Seq<Word>) -> bool {
    binned_as(of, words) matches Some((name, to, span)) && {
        &&& name == "_time"@
        &&& cols.elements == Map::<Text, Text>::empty()
        &&& known_of(cols, name).kind is Time
        &&& to == name || writable(cols, to)
        &&& told_span(Some(span))
    }
}

/// The field that a `bin` writes.
pub(in crate::spl) open spec fn into_of(of: Stage, words: Seq<Word>) -> Text {
    let (_, to, _) = binned_as(of, words)->0;
    to
}

/// The span that it cuts by.
spec fn span_in(of: Stage, words: Seq<Word>) -> Span {
    let (_, _, span) = binned_as(of, words)->0;
    span
}

/// The start of the span that a value's instant is in; nothing is in none.
pub(in crate::spl) open spec fn cut_value(zone: Text, span: Span, v: Value) -> Value {
    match (v, stages::cut(zone, span, v->Time_0)) {
        (Value::Time(_), Some(start)) => Value::Time(start),
        _ => v,
    }
}

/// Whether a module cuts a value as Splunk does.
pub(in crate::spl) open spec fn cut_in_reach(on: On, span: Span, v: Value) -> bool {
    v matches Value::Time(t) ==> fits(t) && match span {
        Span::Fixed(_) => t >= 0,
        _ => within_a_day(ahead_at(on, t)) && fits(cut_value(zone_of(on), span, v)->Time_0),
    }
}

/// Whether a row is one that `bin` is proved for.
pub(in crate::spl) open spec fn bin_in_reach(
    s: Searched,
    cols: Layout,
    of: Stage,
    words: Seq<Word>,
    row: Record,
) -> bool {
    binned_as(of, words) matches Some((name, _, span)) ==> {
        &&& span is Days ==> s.zone is Some
        &&& holds_or_not(cols, row, seq![name])
        &&& cut_in_reach(on_row(s, cols, row), span, field_of(s, cols, row, name))
    }
}

// ---- The term
/// Whether a term is the start of the span that another is in, for whom the module is asked.
spec fn cuts_at(
    me: Lowering,
    of: Term,
    span: Span,
    r: Term,
    on: On,
    w: World,
    sc: Scope,
    v: Value,
) -> bool {
    (span is Fixed || me.timely(on, w)) && worth(w, of, sc, v) && (v is Time || v is Missing)
        && cut_in_reach(on, span, v) ==> worth(w, r, sc, cut_value(zone_of(on), span, v))
}

/// The same for whoever asks.
pub(in crate::spl) closed spec fn cuts_by(me: Lowering, of: Term, span: Span, r: Term) -> bool {
    forall|on: On, w: World, sc: Scope, v: Value| #[trigger] cuts_at(me, of, span, r, on, w, sc, v)
}

/// The start of a day is the midnight before.
proof fn lemma_one_day(zone: Text, t: int)
    ensures
        stages::cut(zone, Span::Days(1), t) == Some(start_in(zone, "%Y-%m-%d"@, t)),
{
}

/// What [`Lowering::day`] gives cuts by a day.
proof fn lemma_day_cuts(me: Lowering, of: Term, r: Term)
    requires
        forall|on: On, w: World, sc: Scope, t: int|
            #![trigger me.timely(on, w), worth(w, of, sc, Value::Time(t))]
            me.timely(on, w) && worth(w, of, sc, Value::Time(t)) && fits(t) && within_a_day(
                ahead_at(on, t),
            ) && fits(start_in(zone_of(on), "%Y-%m-%d"@, t)) ==> worth(
                w,
                r,
                sc,
                Value::Time(start_in(zone_of(on), "%Y-%m-%d"@, t)),
            ),
        forall|on: On, w: World, sc: Scope|
            #![trigger me.timely(on, w), worth(w, of, sc, Value::Missing)]
            me.timely(on, w) && worth(w, of, sc, Value::Missing) ==> worth(
                w,
                r,
                sc,
                Value::Missing,
            ),
    ensures
        cuts_by(me, of, Span::Days(1), r),
{
    let span = Span::Days(1);
    assert forall|on: On, w: World, sc: Scope, v: Value| #[trigger]
        cuts_at(me, of, span, r, on, w, sc, v) by {
        if !(me.timely(on, w) && worth(w, of, sc, v) && cut_in_reach(on, span, v)) {
        } else if let Value::Time(t) = v {
            lemma_one_day(zone_of(on), t);
        }
    }
}

/// `bin` with a width cuts by it.
proof fn lemma_fixed_cuts(
    me: Lowering,
    of: Term,
    call: opentide_semantics::json::Json,
    r: Term,
    width: crate::form::Duration,
)
    requires
        width.0 > 0,
        call == crate::made::call_json("bin"@, crate::made::each(seq![of])),
        put_in(call, "width"@, width.formal(), r.formal()),
    ensures
        cuts_by(me, of, Span::Fixed(width.0 as int), r),
{
    let span = Span::Fixed(width.0 as int);
    assert forall|on: On, w: World, sc: Scope, v: Value| #[trigger]
        cuts_at(me, of, span, r, on, w, sc, v) by {
        if !(worth(w, of, sc, v) && cut_in_reach(on, span, v)) {
        } else if let Value::Time(t) = v {
            let size = width.0 as int;
            vstd::arithmetic::div_mod::lemma_mod_bound(t, size);
            vstd::arithmetic::div_mod::lemma_mod_decreases(t as nat, size as nat);
            lemma_bin_worth(w, sc, of, call, r, t, width, t - t % size);
        } else if v is Missing {
            lemma_bin_none(w, sc, of, call, r, width);
        }
    }
}

/// A length that is some days is one day where it is as long.
proof fn lemma_a_day(many: int)
    ensures
        many * 86_400 * 1_000_000_000 == 86_400_000_000_000 <==> many == 1,
{
}

} // verus!
#[verus_verify]
impl Lowering<'_> {
    /// The start of the span a time is in.
    #[verus_spec(r =>
        ensures
            match r {
                Some(term) => time_span(by@) matches Some(span) && told_span(Some(span))
                    && cuts_by(*self, of, span, term),
                None => !told_span(time_span(by@)),
            },
    )]
    #[expect(
        clippy::question_mark,
        reason = "a proof stands between the test and the return"
    )]
    pub(super) fn cut(&self, of: Term, by: &str) -> Option<Term> {
        proof_decl! { let ghost time = of; }
        let Some((width, days)) = span(by) else {
            return None;
        };
        if days {
            proof! { if let Some(Span::Days(many)) = time_span(by@) { lemma_a_day(many); } }
            // Days begin where the user is.
            if width.0 != 86_400 * 1_000_000_000 {
                return None;
            }
            let r = self.day(of, "%Y-%m-%d");
            proof! { lemma_day_cuts(*self, time, r); }
            return Some(r);
        }
        if width.0 <= 0 {
            return None;
        }
        let args = vec![of];
        proof! { assert(args@ =~= seq![time]); }
        let call = Term::call("bin", args);
        proof_decl! { let ghost made = call.formal(); }
        let r = call.with("width", width);
        proof! { lemma_fixed_cuts(*self, time, made, r, width); }
        Some(r)
    }
}

/// Whether a word is `as`, in any letter case.
#[verus_spec(r =>
    ensures
        r == (fold(Case::Ascii, of.name@) == "as"@),
)]
fn is_as(of: &Word) -> bool {
    let all = characters(of.name.as_str());
    let small_ones = lowered(&all, 0, all.len());
    proof! {
        assert(all@.subrange(0, all@.len() as int) =~= all@);
        assert(fold(Case::Ascii, of.name@) =~= small(of.name@));
    }
    small_ones.as_str() == "as"
}

/// `bin` of `_time` by a fixed span or a day. The table as it was where nothing is said of it.
#[verus_spec(r =>
    requires
        of.does matches Does::Bin(all) && all@ == words@,
    ensures
        match r {
            Ok(to) => carries(*me, table, *me, to) && forall|first: bool| #[trigger] stage_said(*me, table, *me, to, *of, first),
            Err(from) => from == table && !told_bin(cols_of(table), *of, words@),
        },
)]
pub(super) fn binned(
    me: &Lowering<'_>,
    of: &Stage,
    words: &[Word],
    table: Table,
) -> Result<Table, Table> {
    proof! { reveal(told_bin); }
    if of.options.len() != 1 || of.options[0].name.as_str() != "span" {
        proof! { lemma_one_option(*of); }
        return Err(table);
    }
    proof! { lemma_one_option(*of); }
    if words.len() != 1 && (words.len() != 3 || !is_as(&words[1])) {
        return Err(table);
    }
    if words[0].name.as_str() != "_time" {
        return Err(table);
    }
    let into = if words.len() == 1 {
        "_time"
    } else {
        words[2].name.as_str()
    };
    let read = me.field("_time", &table);
    if !matches!(table.column("_time").kind, Kind::Time) {
        return Err(table);
    }
    proof_decl! { let ghost time = read.term; }
    let Some(term) = me.cut(read.term, of.options[0].value.as_str()) else {
        return Err(table);
    };
    let column = Column::one(Kind::Time);
    proof_decl! { let ghost time_column = column; }
    let r = put(table, into, term, column);
    proof! {
        lemma_goes_on_itself(*me);
        super::stopped::lemma_carries_put(*me, table, *me, r, into@, term, time_column);
        assert forall|first: bool| #[trigger] stage_said(*me, table, *me, r, *of, first) by {
            lemma_goes_on_itself(*me);
            if told_stage(cols_of(table), *of) {
                assert(into_of(*of, words@) == into@);
                assert(span_in(*of, words@) == time_span(of.options@[0].value@)->0);
                assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
                    flows(*me, table, may) && reached(
                        me.whole(),
                        cols_of(table),
                        *of,
                        may,
                    ) implies flows(*me, r, given(me.whole(), *of, first, may)) by {
                    lemma_binned(*me, table, r, *of, first, words@, time, term, may);
                }
            }
        }
    }
    Ok(r)
}

verus! {

/// The options of a `bin` are its `span` alone.
pub(in crate::spl) proof fn lemma_one_option(of: Stage)
    ensures
        options_in(of, seq!["span"@]) && option(of, "span"@) is Some ==> of.options@.len() == 1
            && of.options@[0].name@ == "span"@,
        of.options@.len() == 1 && of.options@[0].name@ == "span"@ ==> option(of, "span"@) == Some(
            of.options@[0].value@,
        ),
{
    if options_in(of, seq!["span"@]) && option(of, "span"@) is Some {
        assert forall|i: int| 0 <= i < of.options@.len() implies (#[trigger] of.options@[i]).name@
            == "span"@ by {
            assert(seq!["span"@].contains(of.options@[i].name@));
        }
        if of.options@.len() > 1 {
            assert(of.options@[0].name@ != of.options@[1].name@);
        }
    }
    if of.options@.len() == 1 && of.options@[0].name@ == "span"@ {
        let i = choose|i: int|
            0 <= i < of.options@.len() && (#[trigger] of.options@[i]).name@ == "span"@;
        assert(of.options@[0].name@ == "span"@);
        assert(i == 0);
    }
}

// ---- The table
/// What a row gets.
pub(in crate::spl) open spec fn value_at(whole: Whole, cols: Layout, span: Span) -> spec_fn(
    Ground,
    Record,
) -> Value {
    |g: Ground, row: Record|
        cut_value(
            zone_of(on_row(asks_of(g, whole), cols, row)),
            span,
            field_of(asks_of(g, whole), cols, row, "_time"@),
        )
}

/// Whether a module has the start of the span that the time of a row is in.
pub(in crate::spl) open spec fn cut_reached(
    s: Searched,
    cols: Layout,
    span: Span,
    row: Record,
) -> bool {
    &&& span is Days ==> s.zone is Some
    &&& cut_in_reach(on_row(s, cols, row), span, field_of(s, cols, row, "_time"@))
}

/// Rows alike have the same time.
pub(in crate::spl) proof fn lemma_same_time(s: Searched, cols: Layout, a: Record, b: Record)
    requires
        row_alike(a, b),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        field_of(s, cols, a, "_time"@) == field_of(s, cols, b, "_time"@),
{
    lemma_places_read(cols);
    lemma_field_cell(s, cols, a, "_time"@);
    lemma_field_cell(s, cols, b, "_time"@);
    assert(is_read(place_of(cols, "_time"@)));
}

/// What `_time` holds is a time or nothing.
proof fn lemma_a_time(g: Ground, whole: Whole, cols: Layout, row: Record)
    requires
        is_row(g, whole, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        known_of(cols, "_time"@).kind is Time,
    ensures
        ({
            let v = field_of(asks_of(g, whole), cols, row, "_time"@);
            super::meaning::is_time(v) || v is Missing
        }),
{
    let s = asks_of(g, whole);
    lemma_field_cell(s, cols, row, "_time"@);
    lemma_known_held(g, whole, cols, row, "_time"@);
    let v = field_of(s, cols, row, "_time"@);
    if !(v is Missing) {
        assert(!(v is List));
        assert(listed(v)[0] == v);
    }
}

/// The tables that are allowed, with these columns and rows that a search may be asked of.
pub(in crate::spl) open spec fn real_of(
    whole: Whole,
    cols: Layout,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow| may(g, f) && f.cols == cols && rows_in(g, whole, f)
}

// ---- The rows of the meaning
/// What a search sees of a row is a plain row.
proof fn lemma_shown_plain(row: Record)
    requires
        is_plain_row(row),
    ensures
        is_plain_row(shown(row)),
        forall|n: Text| #[trigger]
            cell(shown(row), n) == if is_own(n) {
                Value::Missing
            } else {
                one(cell(row, n))
            },
{
    lemma_shown(row);
    let seen = shown(row);
    assert forall|n: Text| #[trigger] as_map(seen).contains_key(n) implies is_flat(
        one(as_map(seen)[n]),
    ) by {
        lemma_reads_itself(row, n);
        lemma_one_twice(cell(row, n));
    }
}

/// Two rows that hold the same but for one column show the same but for it.
proof fn lemma_shown_beside(a: Record, b: Record, name: Text)
    requires
        is_plain_row(a),
        is_plain_row(b),
        forall|n: Text| is_read(n) && n != name ==> #[trigger] cell(a, n) == cell(b, n),
    ensures
        shown(a).filter(|c: (Text, Value)| c.0 != name) == shown(b).filter(
            |c: (Text, Value)| c.0 != name,
        ),
{
    let keep = |c: (Text, Value)| c.0 != name;
    let (x, y) = (shown(a), shown(b));
    lemma_shown(a);
    lemma_shown(b);
    lemma_shown_plain(a);
    lemma_shown_plain(b);
    lemma_left_row(x, keep);
    lemma_left_row(y, keep);
    let (p, q) = (x.filter(keep), y.filter(keep));
    assert forall|n: Text| #[trigger]
        as_map(p).contains_key(n) == as_map(q).contains_key(n) && (as_map(p).contains_key(n)
            ==> as_map(p)[n] == as_map(q)[n]) by {
        lemma_seen(x, keep, n);
        lemma_seen(y, keep, n);
        if n != name && !is_own(n) {
            assert(is_read(n));
            assert(cell(a, n) == cell(b, n));
        }
    }
    assert(as_map(p) =~= as_map(q));
    lemma_same_columns(p, q);
}

/// What `bin` makes of a time is its start.
proof fn lemma_bin_value(zone: Text, span: Span, v: Value)
    requires
        super::meaning::is_time(v) || v is Missing,
        told_span(Some(span)),
    ensures
        bin_value(zone, span, v) matches Some(x) ==> x == cut_value(zone, span, v),
        cuts(span, v) == (v is Time),
{
    hide(stages::cut);
    if let Value::Time(t) = v {
        super::compared::lemma_has_seconds(v);
        assert(super::meaning::terms::instant(v) == Some(t));
    }
}

/// A row with the start of its span is what `bin` gives.
#[verifier::spinoff_prover]
proof fn lemma_bin_row(cols: Layout, after: Layout, was: Record, row: Record, to: Text, v: Value)
    requires
        is_plain_row(was),
        after == set_layout(cols, to, one_of(Kind::Time)),
        to == "_time"@ || writable(cols, to),
        v is Time || v is Missing,
        row_alike(row, put_in_row(was, column_of(to), v)),
        cols.clock is Own ==> cell(was, "_time"@) is Missing,
        one(cell(was, column_of("_time"@))) is Missing ==> cell(
            was,
            column_of("_time"@),
        ) is Missing,
    ensures
        at(row, place_of(after, to)) == v,
        at(row, column_of(to)) == v,
        shown(row).filter(|c: (Text, Value)| c.0 != column_of(to)) == shown(was).filter(
            |c: (Text, Value)| c.0 != column_of(to),
        ),
        at(row, "$time"@) == at(was, "$time"@),
        at(row, "$arrived"@) == at(was, "$arrived"@),
        v is Missing && to == "_time"@ && at(was, place_of(cols, to)) is Missing ==> same_row(
            after,
            row,
            moved_clock(cols, after, was),
        ),
{
    let c = column_of(to);
    lemma_column_of(to, to);
    lemma_places_read(cols);
    assert(listed(v) =~= seq![v]);
    lemma_put(was, c, v);
    assert(is_read(c) && is_read("$time"@) && is_read("$arrived"@));
    lemma_reads_itself(row, c);
    lemma_reads_itself(row, "$time"@);
    lemma_reads_itself(was, "$time"@);
    lemma_reads_itself(row, "$arrived"@);
    lemma_reads_itself(was, "$arrived"@);
    lemma_one_twice(cell(row, c));
    lemma_shown_beside(row, was, c);
    assert(place_of(after, to) == c);
    if v is Missing && to == "_time"@ && at(was, place_of(cols, to)) is Missing {
        lemma_time_names();
        lemma_reads_itself(was, c);
        if cols.clock is Own {
            assert(at(was, "$time"@) is Missing);
            lemma_put(was, "_time"@, Value::Missing);
        }
        let moved = moved_clock(cols, after, was);
        assert forall|n: Text| !is_own(n) implies (#[trigger] cell(row, n) is Missing <==> cell(
            moved,
            n,
        ) is Missing) && one(cell(row, n)) == one(cell(moved, n)) by {
            assert(is_read(n));
        }
        lemma_same_row(after, row, moved);
    }
}

/// The rows with the starts of their spans are those that `bin` gives.
#[verifier::spinoff_prover]
proof fn lemma_bin_given(
    whole: Whole,
    cols: Layout,
    of: Stage,
    first: bool,
    words: Seq<Word>,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    f: Flow,
)
    requires
        of.does matches Does::Bin(all) && all@ == words,
        told_bin(cols, of, words),
        reached(whole, cols, of, may),
        ({
            let (_, to, span) = binned_as(of, words)->0;
            written(
                loosely(real_of(whole, cols, may)),
                to,
                one_of(Kind::Time),
                value_at(whole, cols, span),
            )(g, f)
        }),
    ensures
        given(whole, of, first, may)(g, f),
{
    hide(binned_as);
    hide(cut_value);
    hide(bin_value);
    hide(cuts);
    reveal(told_bin);
    let (name, to, span) = binned_as(of, words)->0;
    let (sound, value, s) = (
        real_of(whole, cols, may),
        value_at(whole, cols, span),
        asks_of(g, whole),
    );
    let column = one_of(Kind::Time);
    let near = choose|near: Flow| #[trigger]
        loosely(sound)(g, near) && f.cols == set_layout(near.cols, to, column) && f.rows.len()
            == near.rows.len() && forall|i: int|
            0 <= i < f.rows.len() ==> row_alike(
                #[trigger] f.rows[i],
                put_in_row(near.rows[i], column_of(to), value(g, near.rows[i])),
            );
    let was = choose|was: Flow| #[trigger] sound(g, was) && flow_alike(near, was);
    assert forall|i: int| 0 <= i < f.rows.len() implies {
        let v = field_of(s, cols, #[trigger] was.rows[i], name);
        let new = value(g, was.rows[i]);
        &&& v is Time || v is Missing
        &&& cuts(span, v) == (v is Time)
        &&& new is Missing <==> v is Missing
        &&& can_hold(column, new)
        &&& bin_value(zone_of(on_row(s, cols, was.rows[i])), span, v) matches Some(x) ==> x == new
        &&& at(f.rows[i], place_of(f.cols, to)) == new
        &&& at(f.rows[i], column_of(to)) == new
        &&& shown(f.rows[i]).filter(|c: (Text, Value)| c.0 != column_of(to)) == shown(
            was.rows[i],
        ).filter(|c: (Text, Value)| c.0 != column_of(to))
        &&& at(f.rows[i], "$time"@) == at(was.rows[i], "$time"@)
        &&& at(f.rows[i], "$arrived"@) == at(was.rows[i], "$arrived"@)
        &&& v is Missing && to == name ==> same_row(
            f.cols,
            f.rows[i],
            moved_clock(cols, f.cols, was.rows[i]),
        )
    } by {
        let (x, y) = (near.rows[i], was.rows[i]);
        assert(row_alike(x, y));
        assert(is_row(g, whole, cols, y));
        lemma_a_time(g, whole, cols, y);
        lemma_same_time(s, cols, x, y);
        lemma_field_cell(s, cols, y, name);
        lemma_reads_itself(y, place_of(cols, name));
        let v = field_of(s, cols, y, name);
        lemma_bin_value(zone_of(on_row(s, cols, y)), span, v);
        let new = value(g, y);
        assert(in_reach(s, cols, of, y));
        lemma_start_held(on_row(s, cols, y), span, v);
        assert(value(g, x) == new);
        lemma_same_put(f.rows[i], x, y, column_of(to), new);
        assert(seq![name][0] == name);
        lemma_bin_row(cols, f.cols, y, f.rows[i], to, new);
    }
    assert forall|i: int| 0 <= i < f.rows.len() implies can_hold(
        column,
        at(#[trigger] f.rows[i], column_of(to)),
    ) by {
        assert(at(f.rows[i], column_of(to)) == value(g, was.rows[i]));
    }
    assert(bin_layout(cols, name, to, f)) by {
        assert(seq![to].contains(to)) by {
            assert(seq![to][0] == to);
        }
        assert(f.cols.known.dom() =~= cols.known.dom().union(seq![to].to_set()));
    }
    if to != name && !some_cut(s, was, name, span) {
        assert forall|i: int| 0 <= i < f.rows.len() implies value(
            g,
            #[trigger] was.rows[i],
        ) is Missing by {
            assert(!cuts(span, field_of(s, was.cols, was.rows[i], name)));
        }
    }
    if let Does::Bin(all) = of.does {
        assert(bin_command(s, of, all, first, was, f));
    }
    assert(command(s, of, first, was, f));
    assert(may(g, was));
}

/// A row alike one with a column written is alike each like that one, written the same.
proof fn lemma_same_put(r: Record, x: Record, y: Record, name: Text, v: Value)
    requires
        row_alike(x, y),
        row_alike(r, put_in_row(x, name, v)),
        v is Time || v is Missing,
    ensures
        row_alike(r, put_in_row(y, name, v)),
{
    assert(listed(v) =~= seq![v]);
    lemma_put(x, name, v);
    lemma_put(y, name, v);
    assert forall|n: Text| #[trigger] is_read(n) implies cell(r, n) == cell(
        put_in_row(y, name, v),
        n,
    ) by {
        assert(cell(r, n) == cell(put_in_row(x, name, v), n));
        assert(cell(x, n) == cell(y, n));
    }
}

/// The start of a span is a time that a module holds.
proof fn lemma_start_held(on: On, span: Span, v: Value)
    requires
        told_span(Some(span)),
        v is Time || v is Missing,
        cut_in_reach(on, span, v),
    ensures
        ({
            let new = cut_value(zone_of(on), span, v);
            &&& can_hold(one_of(Kind::Time), new)
            &&& listed(new) == seq![new]
            &&& new is Time <==> v is Time
            &&& new is Time || new is Missing
        }),
{
    let new = cut_value(zone_of(on), span, v);
    assert(listed(new) =~= seq![new]);
    if let (Value::Time(t), Span::Fixed(size)) = (v, span) {
        vstd::arithmetic::div_mod::lemma_mod_bound(t, size);
        vstd::arithmetic::div_mod::lemma_mod_decreases(t as nat, size as nat);
    }
}

/// A table that has the cut in a column has of each row the start of the span that its time is in.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_cut_flow(
    me: Lowering,
    from: Table,
    to: Table,
    into: Text,
    span: Span,
    time: Term,
    term: Term,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        cols_of(from).elements == Map::<Text, Text>::empty(),
        known_of(cols_of(from), "_time"@).kind is Time,
        told_span(Some(span)),
        forall|g: Ground, f: Flow, i: int|
            #![trigger may(g, f), f.rows[i]]
            may(g, f) && f.cols == cols_of(from) && rows_in(g, me.whole(), f) && 0 <= i
                < f.rows.len() ==> cut_reached(
                asks_of(g, me.whole()),
                cols_of(from),
                span,
                f.rows[i],
            ),
        cuts_by(me, time, span, term),
        forall|on: On, w: World, at: Scope| #[trigger]
            me.fits(from, on, w, at) ==> worth(w, time, at, field(on, "_time"@)),
        exists|pin: Table| #[trigger] put_from(from, pin, into, term, one_of(Kind::Time), to),
    ensures
        flows(
            me,
            to,
            written(
                loosely(real_of(me.whole(), cols_of(from), may)),
                into,
                one_of(Kind::Time),
                value_at(me.whole(), cols_of(from), span),
            ),
        ),
{
    let (whole, cols) = (me.whole(), cols_of(from));
    let value = value_at(whole, cols, span);
    let column = one_of(Kind::Time);
    let sound = real_of(whole, cols, may);
    lemma_wider_flow(me, from, may, sound);
    assert(me.elements() == Map::<Text, Text>::empty()) by {
        reveal(flows);
    }
    assert forall|g: Ground, x: Record, y: Record| row_alike(x, y) implies #[trigger] value(g, x)
        == #[trigger] value(g, y) by {
        lemma_same_time(asks_of(g, whole), cols, x, y);
    }
    assert forall|g: Ground, row: Record| #[trigger]
        is_among(loosely(sound), g, cols, row) implies cut_reached(
        asks_of(g, whole),
        cols,
        span,
        row,
    ) by {
        let near = choose|near: Flow| #[trigger]
            loosely(sound)(g, near) && near.cols == cols && near.rows.contains(row);
        let f = choose|f: Flow| #[trigger] sound(g, f) && flow_alike(near, f);
        let i = choose|i: int| 0 <= i < near.rows.len() && near.rows[i] == row;
        assert(row_alike(near.rows[i], f.rows[i]));
        assert(may(g, f));
        assert(cut_reached(asks_of(g, whole), cols, span, f.rows[i]));
        lemma_same_time(asks_of(g, whole), cols, row, f.rows[i]);
    }
    assert forall|w: World, here: Scope|
        has_plans(w, names(me)) && is_row(ground(w), whole, cols, here.row) && is_among(
            loosely(sound),
            ground(w),
            cols,
            here.row,
        ) implies #[trigger] worth(w, term, here, value(ground(w), here.row)) by {
        let g = ground(w);
        let s = asks_of(g, whole);
        let on = on_row(s, cols, here.row);
        lemma_asked(me, from, w, here);
        assert(me.fits(from, on, w, here));
        lemma_a_time(g, whole, cols, here.row);
        assert(cut_reached(s, cols, span, here.row));
        assert(span is Fixed || span is Days);
        assert(span is Fixed || me.timely(on, w));
        assert(worth(w, time, here, field(on, "_time"@)));
        assert(cuts_at(me, time, span, term, on, w, here, field(on, "_time"@)));
    }
    assert forall|g: Ground, row: Record|
        is_given(me, from, loosely(sound), g, row) implies is_held(
        column,
        #[trigger] value(g, row),
    ) by {
        lemma_a_time(g, whole, cols, row);
        assert(cut_reached(asks_of(g, whole), cols, span, row));
        lemma_start_held(
            on_row(asks_of(g, whole), cols, row),
            span,
            field_of(asks_of(g, whole), cols, row, "_time"@),
        );
    }
    lemma_put_flow(me, from, to, into, term, column, value, sound);
}

/// The stage has done what it promises.
#[verifier::spinoff_prover]
proof fn lemma_binned(
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    first: bool,
    words: Seq<Word>,
    time: Term,
    term: Term,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        of.does matches Does::Bin(all) && all@ == words,
        told_bin(cols_of(from), of, words),
        reached(me.whole(), cols_of(from), of, may),
        cuts_by(me, time, span_in(of, words), term),
        forall|on: On, w: World, at: Scope| #[trigger]
            me.fits(from, on, w, at) ==> worth(w, time, at, field(on, "_time"@)),
        exists|pin: Table| #[trigger]
            put_from(from, pin, into_of(of, words), term, one_of(Kind::Time), to),
    ensures
        flows(me, to, given(me.whole(), of, first, may)),
{
    reveal(told_bin);
    let (whole, cols) = (me.whole(), cols_of(from));
    let (name, into, span) = binned_as(of, words)->0;
    let value = value_at(whole, cols, span);
    let column = one_of(Kind::Time);
    let sound = real_of(whole, cols, may);
    assert forall|g: Ground, f: Flow, i: int|
        #![trigger may(g, f), f.rows[i]]
        may(g, f) && f.cols == cols && rows_in(g, whole, f) && 0 <= i
            < f.rows.len() implies cut_reached(asks_of(g, whole), cols, span, f.rows[i]) by {
        assert(in_reach(asks_of(g, whole), cols, of, f.rows[i]));
        assert(bin_in_reach(asks_of(g, whole), cols, of, words, f.rows[i]));
    }
    lemma_cut_flow(me, from, to, into, span, time, term, may);
    let (got, more) = (written(loosely(sound), into, column, value), given(whole, of, first, may));
    assert forall|g: Ground, f: Flow| #[trigger] got(g, f) implies more(g, f) by {
        lemma_bin_given(whole, cols, of, first, words, may, g, f);
    }
    lemma_wider_flow(me, to, got, more);
}

} // verus!

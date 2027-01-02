//! `convert`: the times of some fields as texts.
//!
//! What is proved: the rows and columns that `convert_command` allows, of a command whose functions
//! are all `ctime` ([`told_convert`]): each writes the text of its field's time, in the format of
//! `timeformat=` and on the user's clocks.
//!
//! Left out, by name ([`told_convert`], [`reads_as_time`]):
//! - `num`, which takes the number that a text starts with, and more than 16 functions;
//! - a format with a letter that a module writes in another way (`%3N`, `%Q`) or not at all;
//! - a name to write that is empty or has a `*`, and `_time` and `_indextime`;
//! - a row whose field has several values, a time with a fraction of a second, which the meaning
//!   leaves open, or a text that is a time to a module and none to Splunk (`2020-01-01`, `1e5`).
#[cfg(verus_keep_ghost)]
use opentide_semantics::dated::{format_time, is_format, lettered, pieces};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::{cell, lemma_one_twice};
#[cfg(verus_keep_ghost)]
use super::expression::Val;
#[cfg(verus_keep_ghost)]
use super::expression::asked;
#[cfg(verus_keep_ghost)]
use super::extracted_said::lemma_field_cell;
#[cfg(verus_keep_ghost)]
use super::filled::is_filled;
#[cfg(verus_keep_ghost)]
use super::flows::{asks_of, cols_of, flows, lemma_goes_on_itself, lemma_wider_flow, rows_in};
use super::headed::only_option;
#[cfg(verus_keep_ghost)]
use super::meaning::calls::times::instant;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    Converted, conversions, convert_value, converted, converted_layout, field_of, option,
    options_in, put as put_in_row, read_once, said_up_to, same_row, starred, time_format, writable,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, command, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{Made, Ty};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, On, column_of, known_of, open_name, place_of, zone_of};
use super::pins::put;
#[cfg(verus_keep_ghost)]
use super::pins::{is_held, is_read, put_from, row_alike, set_layout};
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::{Stage, Word, WordKind};
use super::revalued::is_written;
#[cfg(verus_keep_ghost)]
use super::revalued::{lemma_field_alike, lemma_revalued, revalued, worth_of};
#[cfg(verus_keep_ghost)]
use super::staged::{given, in_reach, reached, stage_said};
#[cfg(verus_keep_ghost)]
use super::stopped::carries;
use super::table::{Column, Kind, Table, moment};
use super::time::characters;
#[cfg(verus_keep_ghost)]
use super::times::lemma_format_of;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::put_in;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground};
#[cfg(verus_keep_ghost)]
use crate::told::worth;

verus! {

// ---- The format
/// Whether a letter after a `%` is one that Splunk and a module write the same.
pub(in crate::spl) open spec fn is_shared(c: char) -> bool {
    c == 'Y' || c == 'm' || c == 'd' || c == 'H' || c == 'M' || c == 'S' || c == 'F' || c == 'T'
        || c == 'I' || c == 'p' || c == 'y' || c == 'j' || c == 'a' || c == 'A' || c == 'b' || c
        == 'B' || c == 'z' || c == '%'
}

/// Whether a format has no other letter after a `%`.
pub(in crate::spl) open spec fn shares_letters(f: Text) -> bool
    decreases f.len(),
{
    if f.len() == 0 {
        true
    } else if f[0] != '%' {
        shares_letters(f.skip(1))
    } else {
        f.len() >= 2 && is_shared(f[1]) && shares_letters(f.skip(2))
    }
}

/// Such a format is one of a module's.
proof fn lemma_shared_format(f: Text)
    requires
        shares_letters(f),
    ensures
        is_format(f),
        pieces(f) is Some,
    decreases f.len(),
{
    reveal(pieces);
    reveal(is_format);
    if f.len() > 0 {
        if f[0] != '%' {
            lemma_shared_format(f.skip(1));
        } else {
            lemma_shared_format(f.skip(2));
            let rest = f.skip(1);
            assert(rest[0] == f[1]);
            assert(lettered(rest) matches Some((_, many)) && many == 1);
        }
    }
}

} // verus!

/// Whether a format has no letter but those that Splunk and a module write the same.
#[verus_spec(r => ensures r == shares_letters(format@))]
fn is_as_written(format: &str) -> bool {
    let letters = characters(format);
    let mut at = 0;
    proof! { assert(format@.skip(0) =~= format@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            letters@ == format@,
            0 <= at <= letters@.len(),
            shares_letters(format@) == shares_letters(format@.skip(at as int)),
        decreases letters@.len() - at,
    ))]
    while at < letters.len() {
        let c = letters[at];
        proof! {
            let rest = format@.skip(at as int);
            assert(rest[0] == c);
            assert(rest.skip(1) =~= format@.skip(at as int + 1));
        }
        if c != '%' {
            at += 1;
            continue;
        }
        if at + 1 >= letters.len() {
            return false;
        }
        let c = letters[at + 1];
        proof! {
            let rest = format@.skip(at as int);
            assert(rest[1] == c);
            assert(rest.skip(2) =~= format@.skip(at as int + 2));
        }
        if !matches!(
            c,
            'Y' | 'm'
                | 'd'
                | 'H'
                | 'M'
                | 'S'
                | 'F'
                | 'T'
                | 'I'
                | 'p'
                | 'y'
                | 'j'
                | 'a'
                | 'A'
                | 'b'
                | 'B'
                | 'z'
                | '%'
        ) {
            return false;
        }
        at += 2;
    }
    true
}

verus! {

// ---- What is told
/// Whether every function is `ctime` and writes a field that a text may be written in.
pub(in crate::spl) open spec fn all_times(cols: Layout, cs: Seq<Converted>) -> bool {
    forall|i: int| 0 <= i < cs.len() ==> (#[trigger] cs[i]).ctime && is_filled(cols, cs[i].to)
}

/// Whether something is said of a `convert`. Each function is a stage of the plan, so there are no
/// more than a plan may nest.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_convert(cols: Layout, of: Stage, words: Seq<Word>) -> bool {
    &&& options_in(of, seq!["timeformat"@])
    &&& time_format(of).len() > 0 && shares_letters(time_format(of))
    &&& conversions(words) matches Some(cs) && 0 < cs.len() <= 16 && read_once(cs) && all_times(
        cols,
        cs,
    )
}

/// Whether Splunk and a module read the same whole second in a value, or both none.
pub(in crate::spl) open spec fn reads_as_time(v: Value) -> bool {
    v is Missing || !(v is List) && match instant(Made { v, ty: Ty::Field }) {
        Some(Some(at)) => at % 1_000_000_000 == 0 && in_seconds(v) == Value::Time(at),
        Some(None) => in_seconds(v) is Missing,
        None => false,
    }
}

/// The time that a module reads in a value.
pub(in crate::spl) open spec fn in_seconds(v: Value) -> Value {
    as_kind(v, opentide_semantics::words::Kind::Time, Some(1_000_000_000int))
}

/// Whether the zone of the user is known, or the environment says it.
pub(in crate::spl) open spec fn hears_zone(s: Searched) -> bool {
    s.zone is None ==> (s.env.opened)(open_name("zone"@)).value is Str
}

/// Whether each time of a row that a `convert` reads is one that it is told of.
#[verifier::opaque]
pub(in crate::spl) open spec fn dates_in_reach(
    s: Searched,
    cols: Layout,
    of: Stage,
    words: Seq<Word>,
    row: Record,
) -> bool {
    hears_zone(s) && (conversions(words) matches Some(cs) ==> each_time_read(
        s,
        cols,
        cs,
        time_format(of),
        row,
    ))
}

/// Whether each function reads a time that is told of, in the row that those before it leave.
pub(in crate::spl) open spec fn each_time_read(
    s: Searched,
    cols: Layout,
    cs: Seq<Converted>,
    format: Text,
    row: Record,
) -> bool {
    forall|k: nat| k < cs.len() ==> #[trigger] read_next(s, cols, cs, format, k, row)
}

/// Whether the next function reads a time that is told of, in the row that those before it leave.
pub(in crate::spl) open spec fn read_next(
    s: Searched,
    cols: Layout,
    cs: Seq<Converted>,
    format: Text,
    k: nat,
    row: Record,
) -> bool {
    converted(s, cols, cs, format, k, row) matches Some(x) ==> reads_as_time(
        field_of(s, cols, x, cs[k as int].from),
    )
}

/// Whether the zone is one that the lowering writes as SPL's, and what an `mvexpand` or a
/// `fillnull` leaves open one of SPL's profile.
pub(in crate::spl) open spec fn writes_the_zone(me: Lowering, of: Stage) -> bool {
    &&& of.does is Convert ==> says_zone(me)
    &&& of.does is Mvexpand || of.does is Fill ==> me.speaks_spl()
}

/// Whether it knows the zone, or opens it as SPL's profile says.
pub(in crate::spl) open spec fn says_zone(me: Lowering) -> bool {
    me.whole().zone is None ==> me.speaks_spl()
}

/// The zone of the user in a run.
pub(in crate::spl) open spec fn zone_in(g: Ground, whole: super::held::Whole) -> Text {
    match whole.zone {
        Some(zone) => zone,
        None => match (g.env.opened)(open_name("zone"@)).value {
            Value::Str(zone) => zone,
            _ => "UTC"@,
        },
    }
}

/// The text of the time that a value is.
pub(in crate::spl) open spec fn date_of(format: Text, whole: super::held::Whole) -> spec_fn(
    Ground,
    Value,
) -> Value {
    |g: Ground, v: Value|
        match in_seconds(v) {
            Value::Time(at) => Value::Str(format_time(format, zone_in(g, whole), at)),
            _ => Value::Missing,
        }
}

/// What a function is told of.
pub(in crate::spl) open spec fn is_told(whole: super::held::Whole) -> spec_fn(
    Ground,
    Value,
) -> bool {
    |g: Ground, v: Value| reads_as_time(v) && hears_zone(asks_of(g, whole))
}

/// The functions that some pairs of names are.
pub(in crate::spl) open spec fn times_of(pairs: Seq<(&str, &str)>) -> Seq<Converted> {
    pairs.map_values(|p: (&str, &str)| Converted { ctime: true, from: p.0@, to: p.1@ })
}

/// What `rest` is with some functions before it.
pub(in crate::spl) open spec fn after_these(
    done: Seq<Converted>,
    rest: Option<Seq<Converted>>,
) -> Option<Seq<Converted>> {
    match rest {
        Some(more) => Some(done + more),
        None => None,
    }
}

} // verus!

/// The fields that `ctime` reads and writes, in order; none where another word stands among them.
#[verus_spec(r =>
    ensures
        match r {
            Some(pairs) => conversions(words@) == Some(times_of(pairs@)),
            None => !(conversions(words@) matches Some(cs) && forall|i: int| 0 <= i < cs.len() ==> (#[trigger] cs[i]).ctime),
        },
)]
fn times(words: &[Word]) -> Option<Vec<(&str, &str)>> {
    let mut out: Vec<(&str, &str)> = Vec::new();
    let mut at = 0;
    proof! {
        assert(words@.skip(0) =~= words@);
        if let Some(cs) = conversions(words@) {
            assert(times_of(out@) + cs =~= cs);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= at <= words@.len(),
            conversions(words@) == after_these(times_of(out@), conversions(words@.skip(at as int))),
        decreases words@.len() - at,
    ))]
    while at < words.len() {
        proof_decl! {
            let ghost rest = words@.skip(at as int);
            let ghost before = out@;
        }
        proof! {
            assert(rest[0] == words@[at as int]);
            assert(conversions(rest) matches Some(m) ==> times_of(before) + m == conversions(words@)->0
                && (times_of(before) + m)[before.len() as int] == m[0]);
        }
        let WordKind::Call(Some((how, from))) = &words[at].kind else {
            return None;
        };
        if how.as_str() != "ctime" || super::assigned::has_char(from.as_str(), '*') {
            return None;
        }
        let named = words.len() - at >= 3
            && is_name(&words[at + 1])
            && words[at + 1].name.as_str() == "as"
            && is_name(&words[at + 2])
            && !super::assigned::has_char(words[at + 2].name.as_str(), '*');
        let (to, many) = if named {
            (words[at + 2].name.as_str(), 3)
        } else {
            (from.as_str(), 1)
        };
        out.push((from.as_str(), to));
        proof! {
            let next = words@.skip(at as int + many as int);
            if words@.len() - at >= 3 {
                assert(rest[1] == words@[at as int + 1]);
                assert(rest[2] == words@[at as int + 2]);
            }
            assert(rest.skip(many as int) =~= next);
            let one = Converted { ctime: true, from: from@, to: to@ };
            assert(times_of(out@) =~= times_of(before).push(one));
            if let Some(more) = conversions(next) {
                assert(times_of(before) + (seq![one] + more) =~= times_of(out@) + more);
            }
        }
        at += many;
    }
    proof! {
        assert(words@.skip(at as int).len() == 0);
        assert(times_of(out@) + Seq::<Converted>::empty() =~= times_of(out@));
    }
    Some(out)
}

/// Whether a word is a name.
#[verus_spec(r => ensures r == (of.kind is Name))]
fn is_name(of: &Word) -> bool {
    matches!(of.kind, WordKind::Name)
}

/// Whether no field is read twice, and each that is written is one that may be.
#[verus_spec(r =>
    ensures
        r == (read_once(times_of(pairs@)) && all_times(cols_of(*table), times_of(pairs@))),
)]
fn are_told(pairs: &[(&str, &str)], table: &Table) -> bool {
    let mut at = 0;
    proof_decl! { let ghost cs = times_of(pairs@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= at <= pairs@.len(),
            cs == times_of(pairs@),
            forall|i: int| 0 <= i < at ==> is_filled(cols_of(*table), #[trigger] cs[i].to),
            forall|i: int, j: int| 0 <= i < j < at ==> (#[trigger] cs[i]).from != (#[trigger] cs[j]).from,
        decreases pairs@.len() - at,
    ))]
    while at < pairs.len() {
        let (from, to) = pairs[at];
        proof! { assert(cs[at as int].to == to@ && cs[at as int].from == from@); }
        if !is_written(to, table) {
            return false;
        }
        let mut before = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= before <= at < pairs@.len(),
                cs == times_of(pairs@),
                cs[at as int].from == from@,
                forall|i: int| 0 <= i < before ==> (#[trigger] cs[i]).from != from@,
            decreases at - before,
        ))]
        while before < at {
            proof! { assert(cs[before as int].from == pairs@[before as int].0@); }
            if pairs[before].0 == from {
                proof! { assert(cs[before as int].from == cs[at as int].from); }
                return false;
            }
            before += 1;
        }
        at += 1;
    }
    true
}

/// The text of the time that a field holds.
#[verus_spec(r =>
    ensures
        forall|on: On, w: World, here: Scope, v: Value|
            #![trigger asked(*lower, *table, on, w, here), worth(w, read.term, here, v)]
            asked(*lower, *table, on, w, here) && says_zone(*lower) && worth(w, read.term, here, v) && one(v) == v
                && (read.kind is Time ==> v is Missing || v is Time)
                && is_told(lower.whole())(ground(w), v) ==> worth(w, r, here, date_of(format@, lower.whole())(ground(w), v)),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract names the table")
)]
fn date(lower: &Lowering<'_>, read: super::expression::Val, format: &str, table: &Table) -> Term {
    proof_decl! { let ghost held = read; }
    let at = if matches!(read.kind, Kind::Time) {
        read.term
    } else {
        moment(read.term)
    };
    proof_decl! { let ghost given = at; }
    let args = vec![at];
    proof! { assert(args@ =~= seq![given]); }
    let call = Term::call("format_time", args);
    proof_decl! { let ghost bare = call.formal(); }
    let dressed = call.with("format", format);
    proof_decl! { let ghost first = dressed.formal(); }
    let r = lower.zoned(dressed);
    proof! {
        let zj = choose|j: formal::Json|
            #[trigger] lower.writes_zone(j) && put_in(first, "zone"@, j, r.formal());
        assert forall|on: On, w: World, here: Scope, v: Value|
            #![trigger asked(*lower, *table, on, w, here), worth(w, held.term, here, v)]
            asked(*lower, *table, on, w, here) && says_zone(*lower) && worth(w, held.term, here, v) && one(v) == v
                && (held.kind is Time ==> v is Missing || v is Time)
                && is_told(lower.whole())(ground(w), v) implies worth(w, r, here, date_of(format@, lower.whole())(ground(w), v)) by {
            let u = in_seconds(v);
            assert(worth(w, given, here, u));
            assert(zone_of(on) == zone_in(ground(w), lower.whole()));
            lemma_format_of(*lower, on, w, here, given, bare, first, zj, r, format@, u);
        }
    }
    r
}

verus! {

// ---- One function
/// A run's rows with the first functions done.
pub(in crate::spl) open spec fn dated_rows(
    whole: super::held::Whole,
    cols: Layout,
    cs: Seq<Converted>,
    format: Text,
    k: nat,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        exists|b: Flow| #[trigger]
            may(g, b) && b.cols == cols && rows_dated(asks_of(g, whole), cols, cs, format, k, b, f)
}

/// Whether the rows are those with the first functions done.
pub(in crate::spl) open spec fn rows_dated(
    s: Searched,
    cols: Layout,
    cs: Seq<Converted>,
    format: Text,
    k: nat,
    b: Flow,
    f: Flow,
) -> bool {
    &&& f.cols == converted_layout(cols, cs, k)
    &&& f.rows.len() == b.rows.len()
    &&& b.rows.len() > 0 ==> hears_zone(s)
    &&& forall|i: int|
        0 <= i < f.rows.len() ==> row_dated(s, cols, cs, format, k, b.rows[i], #[trigger] f.rows[i])
}

/// The same of a row.
pub(in crate::spl) open spec fn row_dated(
    s: Searched,
    cols: Layout,
    cs: Seq<Converted>,
    format: Text,
    k: nat,
    was: Record,
    r: Record,
) -> bool {
    &&& each_time_read(s, cols, cs, format, was)
    &&& converted(s, cols, cs, format, k, was) matches Some(x) && row_alike(r, x)
}

/// The column that a function writes.
pub(in crate::spl) open spec fn dated_column(was: Column, c: Converted) -> Column {
    Column {
        kind: if c.from != c.to {
            Kind::Str
        } else {
            Kind::Text
        },
        list: c.from == c.to && was.list,
        evaluated: c.from == c.to && was.evaluated,
    }
}

/// The columns after some functions are as before them but for what is known.
proof fn lemma_layout(cols: Layout, cs: Seq<Converted>, k: nat)
    requires
        all_times(cols, cs),
        k <= cs.len(),
    ensures
        converted_layout(cols, cs, k) == (Layout {
            known: converted_layout(cols, cs, k).known,
            ..cols
        }),
        cols.arrival ==> converted_layout(cols, cs, k).known.contains_key("_indextime"@)
            == cols.known.contains_key("_indextime"@),
        forall|name: Text| #[trigger]
            place_of(converted_layout(cols, cs, k), name) == place_of(cols, name),
        k < cs.len() ==> converted_layout(cols, cs, k + 1) == set_layout(
            converted_layout(cols, cs, k),
            cs[k as int].to,
            dated_column(known_of(converted_layout(cols, cs, k), cs[k as int].to), cs[k as int]),
        ),
    decreases k,
{
    if k > 0 {
        lemma_layout(cols, cs, (k - 1) as nat);
        assert(is_filled(cols, cs[k - 1].to));
    }
    let now = converted_layout(cols, cs, k);
    if k < cs.len() {
        let c = cs[k as int];
        assert(c.ctime && is_filled(cols, c.to));
        let next = set_layout(now, c.to, dated_column(known_of(now, c.to), c));
        assert(converted_layout(cols, cs, k + 1).known =~= next.known);
    }
}

/// What a function gives of a value that it is told of is what the meaning has.
proof fn lemma_value(
    on: On,
    g: Ground,
    whole: super::held::Whole,
    c: Converted,
    format: Text,
    v: Value,
)
    requires
        c.ctime,
        shares_letters(format),
        reads_as_time(v),
        one(v) == v,
        zone_of(on) == zone_in(g, whole),
    ensures
        convert_value(on, c, format, v) == Some(date_of(format, whole)(g, v)),
{
    lemma_shared_format(format);
}

/// What the meaning has after one more function.
proof fn lemma_one_more(
    g: Ground,
    whole: super::held::Whole,
    cols: Layout,
    cs: Seq<Converted>,
    format: Text,
    k: nat,
    was: Record,
    x: Record,
)
    requires
        k < cs.len(),
        cs[k as int].ctime,
        shares_letters(format),
        converted(asks_of(g, whole), cols, cs, format, k, was) == Some(x),
        reads_as_time(field_of(asks_of(g, whole), cols, x, cs[k as int].from)),
        one(field_of(asks_of(g, whole), cols, x, cs[k as int].from)) == field_of(
            asks_of(g, whole),
            cols,
            x,
            cs[k as int].from,
        ),
    ensures
        converted(asks_of(g, whole), cols, cs, format, k + 1, was) == Some(
            put_in_row(
                x,
                place_of(cols, cs[k as int].to),
                date_of(format, whole)(g, field_of(asks_of(g, whole), cols, x, cs[k as int].from)),
            ),
        ),
{
    let on = on_row(asks_of(g, whole), cols, x);
    let c = cs[k as int];
    lemma_value(on, g, whole, c, format, super::meaning::field(on, c.from));
}

/// What the next function reads of a row is what it reads in the meaning, and is told of.
proof fn lemma_next_read(
    s: Searched,
    cols: Layout,
    cs: Seq<Converted>,
    format: Text,
    k: nat,
    was: Record,
    mid: Record,
    x: Record,
)
    requires
        all_times(cols, cs),
        cols.elements == Map::<Text, Text>::empty(),
        k < cs.len(),
        row_dated(s, cols, cs, format, k, was, mid),
        converted(s, cols, cs, format, k, was) == Some(x),
    ensures
        row_alike(mid, x),
        reads_as_time(field_of(s, cols, x, cs[k as int].from)),
        one(field_of(s, cols, x, cs[k as int].from)) == field_of(s, cols, x, cs[k as int].from),
        field_of(s, converted_layout(cols, cs, k), mid, cs[k as int].from) == field_of(
            s,
            cols,
            x,
            cs[k as int].from,
        ),
{
    let from = cs[k as int].from;
    lemma_same_field(s, cols, cs, k, mid, x, from);
    lemma_told_next(s, cols, cs, format, k, was, x);
    lemma_field_cell(s, cols, x, from);
    lemma_one_twice(cell(x, place_of(cols, from)));
}

/// The next function reads a time that is told of.
proof fn lemma_told_next(
    s: Searched,
    cols: Layout,
    cs: Seq<Converted>,
    format: Text,
    k: nat,
    was: Record,
    x: Record,
)
    requires
        k < cs.len(),
        each_time_read(s, cols, cs, format, was),
        converted(s, cols, cs, format, k, was) == Some(x),
    ensures
        reads_as_time(field_of(s, cols, x, cs[k as int].from)),
{
    assert(read_next(s, cols, cs, format, k, was));
}

/// A row with one more function done.
#[verifier::spinoff_prover]
proof fn lemma_row_step(
    g: Ground,
    whole: super::held::Whole,
    cols: Layout,
    cs: Seq<Converted>,
    format: Text,
    k: nat,
    was: Record,
    mid: Record,
    r: Record,
    u: Value,
)
    requires
        all_times(cols, cs),
        cols.elements == Map::<Text, Text>::empty(),
        k < cs.len(),
        shares_letters(format),
        row_dated(asks_of(g, whole), cols, cs, format, k, was, mid),
        u == date_of(format, whole)(
            g,
            field_of(asks_of(g, whole), converted_layout(cols, cs, k), mid, cs[k as int].from),
        ),
        row_alike(r, put_in_row(mid, column_of(cs[k as int].to), u)),
    ensures
        row_dated(asks_of(g, whole), cols, cs, format, k + 1, was, r),
{
    let s = asks_of(g, whole);
    let to = cs[k as int].to;
    let x = converted(s, cols, cs, format, k, was)->0;
    lemma_next_read(s, cols, cs, format, k, was, mid, x);
    assert(is_filled(cols, to));
    lemma_one_more(g, whole, cols, cs, format, k, was, x);
    assert(converted(s, cols, cs, format, k + 1, was) == Some(
        put_in_row(x, place_of(cols, to), u),
    ));
    assert(place_of(cols, to) == column_of(to));
    super::assigned::lemma_put_alike(r, mid, x, column_of(to), u);
}

/// A field holds the same after some functions, whatever they made known.
proof fn lemma_same_field(
    s: Searched,
    cols: Layout,
    cs: Seq<Converted>,
    k: nat,
    mid: Record,
    x: Record,
    name: Text,
)
    requires
        all_times(cols, cs),
        cols.elements == Map::<Text, Text>::empty(),
        k <= cs.len(),
        row_alike(mid, x),
    ensures
        field_of(s, converted_layout(cols, cs, k), mid, name) == field_of(s, cols, x, name),
{
    let now = converted_layout(cols, cs, k);
    lemma_layout(cols, cs, k);
    lemma_field_alike(s, now, mid, x, name);
    lemma_field_cell(s, now, x, name);
    lemma_field_cell(s, cols, x, name);
    assert(place_of(now, name) == place_of(cols, name));
}

/// What a function writes is what its column may hold.
proof fn lemma_date_held(
    was: Column,
    c: Converted,
    g: Ground,
    whole: super::held::Whole,
    format: Text,
    v: Value,
)
    ensures
        is_held(dated_column(was, c), one(date_of(format, whole)(g, v))),
{
    let u = date_of(format, whole)(g, v);
    if u is Missing {
        assert(opentide_semantics::value::listed(u) =~= seq![u]);
    } else {
        assert(opentide_semantics::value::listed(u) =~= seq![u]);
    }
}

/// The table after one more function.
#[verifier::spinoff_prover]
proof fn lemma_step(
    me: Lowering,
    from: Table,
    to: Table,
    cols: Layout,
    cs: Seq<Converted>,
    format: Text,
    k: nat,
    may: spec_fn(Ground, Flow) -> bool,
    term: Term,
)
    requires
        all_times(cols, cs),
        cols.elements == Map::<Text, Text>::empty(),
        k < cs.len(),
        shares_letters(format),
        cols_of(from) == converted_layout(cols, cs, k),
        flows(me, from, dated_rows(me.whole(), cols, cs, format, k, may)),
        exists|pin: Table| #[trigger]
            put_from(
                from,
                pin,
                cs[k as int].to,
                term,
                dated_column(known_of(cols_of(from), cs[k as int].to), cs[k as int]),
                to,
            ),
        worth_of(
            me,
            from,
            cs[k as int].from,
            term,
            date_of(format, me.whole()),
            is_told(me.whole()),
        ),
    ensures
        flows(me, to, dated_rows(me.whole(), cols, cs, format, k + 1, may)),
{
    let whole = me.whole();
    let c = cs[k as int];
    let now = cols_of(from);
    let (f, good) = (date_of(format, whole), is_told(whole));
    let column = dated_column(known_of(now, c.to), c);
    let (less, more) = (
        dated_rows(whole, cols, cs, format, k, may),
        dated_rows(whole, cols, cs, format, k + 1, may),
    );
    lemma_layout(cols, cs, k);
    assert forall|g: Ground, b: Flow, i: int|
        #![trigger less(g, b), b.rows[i]]
        less(g, b) && b.cols == now && 0 <= i < b.rows.len() implies good(
        g,
        field_of(asks_of(g, whole), now, b.rows[i], c.from),
    ) by {
        let s = asks_of(g, whole);
        let was = choose|was: Flow| #[trigger]
            may(g, was) && was.cols == cols && rows_dated(s, cols, cs, format, k, was, b);
        assert(row_dated(s, cols, cs, format, k, was.rows[i], b.rows[i]));
        let x = converted(s, cols, cs, format, k, was.rows[i])->0;
        lemma_same_field(s, cols, cs, k, b.rows[i], x, c.from);
        lemma_told_next(s, cols, cs, format, k, was.rows[i], x);
    }
    assert forall|g: Ground, v: Value|
        #![trigger f(g, v)]
        good(g, v) && is_held(known_of(now, c.from), v) implies is_held(column, one(f(g, v))) by {
        lemma_date_held(known_of(now, c.to), c, g, whole, format, v);
    }
    assert forall|g: Ground, before: Flow, after: Flow| #[trigger]
        less(g, before) && before.cols == now && #[trigger] revalued(
            g,
            whole,
            before,
            after,
            c.from,
            c.to,
            column,
            f,
        ) implies more(g, after) by {
        let s = asks_of(g, whole);
        let was = choose|was: Flow| #[trigger]
            may(g, was) && was.cols == cols && rows_dated(s, cols, cs, format, k, was, before);
        assert forall|i: int| 0 <= i < after.rows.len() implies row_dated(
            s,
            cols,
            cs,
            format,
            k + 1,
            was.rows[i],
            #[trigger] after.rows[i],
        ) by {
            assert(row_dated(s, cols, cs, format, k, was.rows[i], before.rows[i]));
            lemma_row_step(
                g,
                whole,
                cols,
                cs,
                format,
                k,
                was.rows[i],
                before.rows[i],
                after.rows[i],
                f(g, field_of(s, now, before.rows[i], c.from)),
            );
        }
        assert(rows_dated(s, cols, cs, format, k + 1, was, after));
    }
    lemma_revalued(me, from, to, c.from, c.to, term, column, f, good, less, more);
}

/// Before the first function the table is as it was.
proof fn lemma_begins(
    me: Lowering,
    from: Table,
    of: Stage,
    words: Vec<Word>,
    cs: Seq<Converted>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        of.does == Does::Convert(words),
        conversions(words@) == Some(cs),
        flows(me, from, may),
        reached(me.whole(), cols_of(from), of, may),
    ensures
        flows(me, from, dated_rows(me.whole(), cols_of(from), cs, time_format(of), 0, may)),
{
    let (whole, cols, format) = (me.whole(), cols_of(from), time_format(of));
    let more = dated_rows(whole, cols, cs, format, 0, may);
    assert forall|g: Ground, f: Flow| #[trigger]
        may(g, f) && f.cols == cols && rows_in(g, whole, f) implies more(g, f) by {
        let s = asks_of(g, whole);
        assert forall|i: int| 0 <= i < f.rows.len() implies row_dated(
            s,
            cols,
            cs,
            format,
            0,
            f.rows[i],
            #[trigger] f.rows[i],
        ) && hears_zone(s) by {
            assert(in_reach(s, cols, of, f.rows[i]));
            reveal(dates_in_reach);
            assert(super::flows::is_row(g, whole, cols, f.rows[i]));
        }
        if f.rows.len() > 0 {
            assert(row_dated(s, cols, cs, format, 0, f.rows[0], f.rows[0]) && hears_zone(s));
        }
        assert(rows_dated(s, cols, cs, format, 0, f, f));
    }
    lemma_wider_flow(me, from, may, more);
}

/// After the last function the rows are those of the meaning.
proof fn lemma_ends(
    me: Lowering,
    cols: Layout,
    to: Table,
    of: Stage,
    first: bool,
    words: Vec<Word>,
    cs: Seq<Converted>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        of.does == Does::Convert(words),
        conversions(words@) == Some(cs),
        told_convert(cols, of, words@),
        cols_of(to) == converted_layout(cols, cs, cs.len()),
        flows(me, to, dated_rows(me.whole(), cols, cs, time_format(of), cs.len(), may)),
    ensures
        flows(me, to, given(me.whole(), of, first, may)),
{
    let (whole, format) = (me.whole(), time_format(of));
    let less = dated_rows(whole, cols, cs, format, cs.len(), may);
    let more = given(whole, of, first, may);
    assert forall|g: Ground, f: Flow| #[trigger]
        less(g, f) && f.cols == cols_of(to) && rows_in(g, whole, f) implies more(g, f) by {
        let s = asks_of(g, whole);
        let b = choose|b: Flow| #[trigger]
            may(g, b) && b.cols == cols && rows_dated(s, cols, cs, format, cs.len(), b, f);
        lemma_said(s, of, first, words, cs, b, f);
    }
    lemma_wider_flow(me, to, less, more);
}

/// What a `convert` gives.
proof fn lemma_said(
    s: Searched,
    of: Stage,
    first: bool,
    words: Vec<Word>,
    cs: Seq<Converted>,
    before: Flow,
    after: Flow,
)
    requires
        of.does == Does::Convert(words),
        conversions(words@) == Some(cs),
        told_convert(before.cols, of, words@),
        rows_dated(s, before.cols, cs, time_format(of), cs.len(), before, after),
    ensures
        command(s, of, first, before, after),
{
    reveal(told_convert);
    let (cols, format) = (before.cols, time_format(of));
    assert forall|i: int|
        0 <= i < before.rows.len() && said_up_to(
            s,
            cols,
            cs,
            format,
            before.rows,
            i,
        ) implies same_row(
        after.cols,
        after.rows[i],
        converted(s, cols, cs, format, cs.len(), #[trigger] before.rows[i])->0,
    ) by {
        assert(row_dated(s, cols, cs, format, cs.len(), before.rows[i], after.rows[i]));
        let x = converted(s, cols, cs, format, cs.len(), before.rows[i])->0;
        lemma_alike_same(after.cols, after.rows[i], x);
    }
    assert forall|i: int| 0 <= i < cs.len() implies writable(cols, (#[trigger] cs[i]).to) by {
        assert(is_filled(cols, cs[i].to));
    }
}

/// Rows that no search tells apart are the same to the meaning.
pub(in crate::spl) proof fn lemma_alike_same(cols: Layout, a: Record, b: Record)
    requires
        row_alike(a, b),
    ensures
        same_row(cols, a, b),
{
    super::cells::lemma_time_names();
    assert(is_read("$time"@) && is_read("$arrived"@));
    assert forall|n: Text| !opentide_semantics::value::own(n) implies (#[trigger] cell(
        a,
        n,
    ) is Missing <==> cell(b, n) is Missing) && one(cell(a, n)) == one(cell(b, n)) by {
        assert(is_read(n));
    }
    super::cells::lemma_same_row(cols, a, b);
}

/// The invariant of the code: whatever tables were allowed, the functions done so far are.
pub(in crate::spl) open spec fn dated_so_far(
    me: Lowering,
    from: Table,
    table: Table,
    of: Stage,
    cs: Seq<Converted>,
    k: nat,
) -> bool {
    &&& cols_of(table) == converted_layout(cols_of(from), cs, k)
    &&& forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(me, from, may) && reached(me.whole(), cols_of(from), of, may) ==> flows(
            me,
            table,
            dated_rows(me.whole(), cols_of(from), cs, time_format(of), k, may),
        )
}

/// One more function keeps it.
proof fn lemma_so_far(
    me: Lowering,
    from: Table,
    table: Table,
    to: Table,
    of: Stage,
    cs: Seq<Converted>,
    k: nat,
    term: Term,
)
    requires
        dated_so_far(me, from, table, of, cs, k),
        all_times(cols_of(from), cs),
        shares_letters(time_format(of)),
        k < cs.len(),
        exists|pin: Table| #[trigger]
            put_from(
                table,
                pin,
                cs[k as int].to,
                term,
                dated_column(known_of(cols_of(table), cs[k as int].to), cs[k as int]),
                to,
            ),
        worth_of(
            me,
            table,
            cs[k as int].from,
            term,
            date_of(time_format(of), me.whole()),
            is_told(me.whole()),
        ),
    ensures
        dated_so_far(me, from, to, of, cs, k + 1),
{
    let cols = cols_of(from);
    lemma_layout(cols, cs, k);
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(me, from, may) && reached(me.whole(), cols, of, may) implies flows(
        me,
        to,
        dated_rows(me.whole(), cols, cs, time_format(of), k + 1, may),
    ) by {
        assert(cols.elements == Map::<Text, Text>::empty());
        lemma_step(me, table, to, cols, cs, time_format(of), k, may, term);
    }
}

} // verus!

/// The most functions that are a stage of the plan each.
#[verus_verify]
const MOST_FUNCTIONS: usize = 16;

/// `convert` of `ctime` alone.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => carries(*lower, table, *lower, to) && forall|first: bool| #![trigger stage_said(*lower, table, *lower, to, *of, first)]
                of.does == Does::Convert(*words) ==> stage_said(*lower, table, *lower, to, *of, first),
            Err(from) => from == table && !(told_convert(cols_of(table), *of, words@)),
        },
)]
pub(super) fn dated(
    lower: &Lowering<'_>,
    of: &Stage,
    words: &Vec<Word>,
    table: Table,
) -> Result<Table, Table> {
    proof! { reveal(told_convert); }
    let Some(format) = only_option(of, "timeformat") else {
        return Err(table);
    };
    let format = format.unwrap_or("%m/%d/%Y %H:%M:%S");
    if characters(format).is_empty() || !is_as_written(format) {
        return Err(table);
    }
    let Some(pairs) = times(words.as_slice()) else {
        return Err(table);
    };
    if pairs.is_empty() || pairs.len() > MOST_FUNCTIONS || !are_told(pairs.as_slice(), &table) {
        return Err(table);
    }
    proof_decl! {
        let ghost from = table;
        let ghost cs = times_of(pairs@);
        let ghost speaks = says_zone(*lower);
    }
    proof! {
        assert(format@ == time_format(*of));
        super::stopped::lemma_carries_placed(*lower, from, from);
        assert(told_convert(cols_of(from), *of, words@));
        if of.does == Does::Convert(*words) {
            lemma_none_so_far(*lower, from, *of, *words, cs);
        }
    }
    let mut table = table;
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= at <= pairs@.len(),
            cs == times_of(pairs@),
            format@ == time_format(*of),
            shares_letters(format@),
            all_times(cols_of(from), cs),
            speaks == says_zone(*lower),
            carries(*lower, from, *lower, table),
            speaks && of.does == Does::Convert(*words) ==> dated_so_far(*lower, from, table, *of, cs, at as nat),
        decreases pairs@.len() - at,
    ))]
    while at < pairs.len() {
        let (source, name) = pairs[at];
        let same = source == name;
        let was = table.column(name);
        let read = lower.field(source, &table);
        proof_decl! { let ghost (before, held) = (table, read); }
        let term = date(lower, read, format, &table);
        let column = Column {
            kind: if same { Kind::Text } else { Kind::Str },
            list: same && was.list,
            evaluated: same && was.evaluated,
        };
        proof_decl! { let ghost made = term; }
        table = put(table, name, term, column);
        proof! {
            let c = cs[at as int];
            lemma_goes_on_itself(*lower);
            super::stopped::lemma_carries_put(*lower, before, *lower, table, name@, made, column);
            assert(c == Converted { ctime: true, from: source@, to: name@ });
            if speaks && of.does == Does::Convert(*words) {
                lemma_read_worth(*lower, before, held, c.from, made, format@);
                lemma_so_far(*lower, from, before, table, *of, cs, at as nat, made);
            }
        }
        at += 1;
    }
    proof! {
        if of.does == Does::Convert(*words) {
            lemma_all_so_far(*lower, from, table, *of, *words, cs);
        }
    }
    Ok(table)
}

verus! {

/// Before the first function the rows are as they were.
proof fn lemma_none_so_far(
    me: Lowering,
    from: Table,
    of: Stage,
    words: Vec<Word>,
    cs: Seq<Converted>,
)
    requires
        of.does == Does::Convert(words),
        conversions(words@) == Some(cs),
        cols_of(from) == converted_layout(cols_of(from), cs, 0),
    ensures
        dated_so_far(me, from, from, of, cs, 0),
{
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(me, from, may) && reached(me.whole(), cols_of(from), of, may) implies flows(
        me,
        from,
        dated_rows(me.whole(), cols_of(from), cs, time_format(of), 0, may),
    ) by {
        lemma_begins(me, from, of, words, cs, may);
    }
}

/// After the last one the stage is said.
proof fn lemma_all_so_far(
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    words: Vec<Word>,
    cs: Seq<Converted>,
)
    requires
        of.does == Does::Convert(words),
        conversions(words@) == Some(cs),
        told_convert(cols_of(from), of, words@),
        says_zone(me) ==> dated_so_far(me, from, to, of, cs, cs.len()),
    ensures
        forall|first: bool| #[trigger] stage_said(me, from, me, to, of, first),
{
    lemma_goes_on_itself(me);
    if says_zone(me) {
        assert forall|first: bool, may: spec_fn(Ground, Flow) -> bool|
            #![trigger given(me.whole(), of, first, may)]
            flows(me, from, may) && reached(me.whole(), cols_of(from), of, may) implies flows(
            me,
            to,
            given(me.whole(), of, first, may),
        ) by {
            lemma_ends(me, cols_of(from), to, of, first, words, cs, may);
        }
    }
}

/// The term of a field's date is worth what a function gives of it.
proof fn lemma_read_worth(
    me: Lowering,
    table: Table,
    read: Val,
    source: Text,
    made: Term,
    format: Text,
)
    requires
        says_zone(me),
        read.kind == known_of(table.layout(me.elements()), source).kind,
        forall|on: On, w: World, at: Scope| #[trigger]
            me.fits(table, on, w, at) ==> worth(
                w,
                read.term,
                at,
                super::meaning::field(on, source),
            ),
        forall|on: On, w: World, here: Scope, v: Value|
            #![trigger asked(me, table, on, w, here), worth(w, read.term, here, v)]
            asked(me, table, on, w, here) && says_zone(me) && worth(w, read.term, here, v) && one(v)
                == v && (read.kind is Time ==> v is Missing || v is Time) && is_told(me.whole())(
                ground(w),
                v,
            ) ==> worth(w, made, here, date_of(format, me.whole())(ground(w), v)),
    ensures
        worth_of(me, table, source, made, date_of(format, me.whole()), is_told(me.whole())),
{
    assert forall|on: On, w: World, here: Scope| #[trigger]
        asked(me, table, on, w, here) && me.elements() == Map::<Text, Text>::empty() && is_told(
            me.whole(),
        )(ground(w), super::meaning::field(on, source)) implies worth(
        w,
        made,
        here,
        date_of(format, me.whole())(ground(w), super::meaning::field(on, source)),
    ) by {
        let v = super::meaning::field(on, source);
        super::meaning::values::known::lemma_field_held(on, source);
        assert(worth(w, read.term, here, v));
        if read.kind is Time && !(v is Missing) {
            assert(super::meaning::can_hold(known_of(on.cols, source), v));
            assert(super::meaning::is_of(read.kind, opentide_semantics::value::listed(v)[0]));
        }
    }
}

} // verus!

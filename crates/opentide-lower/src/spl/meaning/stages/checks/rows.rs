//! The commands of [`stages::rows`](super::super::rows) at measured cases: at least
//! three for each command, each named by its search, saying what is allowed there and
//! that a wrong answer is not.
//!
//! The answers are Splunk Enterprise 10.6.1's, asked over the same events (#5244, T5a
//! of the SPL plan, rounds 1 and 2 on the GitHub runner), or the measured cases of
//! `tests/cases/spl.json`. A lemma takes of the rows only what its command reads: what
//! a condition or an expression gives there is [`values`](super::super::super::values)'s,
//! and its checks hold it to Splunk; what a pattern matches is the module's reading of
//! a regular expression, and is taken as given.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::super::plain;
#[cfg(verus_keep_ghost)]
use super::super::super::super::table::Clock;
#[cfg(verus_keep_ghost)]
use super::super::super::terms::{
    Unit, ahead_at, moved, nanos, refused as refused_time, relative, run as letters_run, snapped,
    steady, unit, window_fails, window_from, window_setters, window_to, wrapped, written_at,
};
#[cfg(verus_keep_ghost)]
use super::super::super::values::{truth, value};
#[cfg(verus_keep_ghost)]
use super::super::super::{Layout, On, column_of, field, is_arrival, place_of, zone_of};
#[cfg(verus_keep_ghost)]
use super::super::rows::*;
#[cfg(verus_keep_ghost)]
use super::super::{Flow, Searched, boxed, is_box, of_events, on_row, shown_only};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Match, digits_value, find, leading, read_number, split};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Record, Text, Value, listed, one, texts};
use vstd::prelude::*;

verus! {

// ---- The frame of these checks
/// A table of three rows.
pub(in crate::spl) open spec fn three(cols: Layout, a: Record, b: Record, c: Record) -> Flow {
    Flow { rows: seq![a, b, c], cols }
}

/// A stage without options.
pub(in crate::spl) open spec fn bare(of: plain::Stage) -> bool {
    of.options@.len() == 0
}

/// A stage with one option.
pub(in crate::spl) open spec fn with_option(of: plain::Stage, name: Text, v: Text) -> bool {
    of.options@.len() == 1 && of.options@[0].name@ == name && of.options@[0].value@ == v
        && !of.options@[0].joins
}

/// Rows that a search can tell apart.
pub(in crate::spl) open spec fn apart(cols: Layout, a: Record, b: Record) -> bool {
    shown(a) != shown(b)
}

proof fn lemma_same_rows_refl(cols: Layout, rows: Seq<Record>)
    ensures
        same_rows(cols, rows, rows),
{
}

proof fn lemma_one_option(of: plain::Stage, name: Text, v: Text)
    requires
        with_option(of, name, v),
    ensures
        option(of, name) == Some(v),
{
    assert(of.options@[0].name@ == name);
}

proof fn lemma_options_in(of: plain::Stage, name: Text, v: Text, names: Seq<Text>)
    requires
        with_option(of, name, v),
        names.contains(name),
    ensures
        options_in(of, names),
{
}

proof fn lemma_no_option(of: plain::Stage, name: Text)
    requires
        bare(of),
    ensures
        option(of, name) is None,
        forall|names: Seq<Text>| options_in(of, names),
{
}

proof fn lemma_filter3(a: Record, b: Record, c: Record, keep: spec_fn(Record) -> bool)
    requires
        keep(a),
        !keep(b),
        keep(c),
    ensures
        seq![a, b, c].filter(keep) == seq![a, c],
{
    reveal_with_fuel(Seq::filter, 4);
    assert(seq![a, b, c].drop_last() =~= seq![a, b]);
    assert(seq![a, b].drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= Seq::<Record>::empty());
    assert(seq![a].filter(keep) =~= seq![a]);
    assert(seq![a, b].filter(keep) =~= seq![a]);
    assert(seq![a, b, c].filter(keep) =~= seq![a, c]);
}

proof fn lemma_filter2(a: Record, b: Record, keep: spec_fn(Record) -> bool)
    requires
        keep(a),
        !keep(b),
    ensures
        seq![a, b].filter(keep) == seq![a],
{
    reveal_with_fuel(Seq::filter, 3);
    assert(seq![a, b].drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= Seq::<Record>::empty());
    assert(seq![a].filter(keep) =~= seq![a]);
    assert(seq![a, b].filter(keep) =~= seq![a]);
}

// ---- search
/// `index=main | table id` over events of times 3, 1 and 2 that it finds: newest
/// first, 3, 2, 1 ("search: newest first", and the profile's "Events run newest
/// first"). The order 1, 3, 2 is not allowed.
pub(in crate::spl) proof fn check_search_newest_first(
    s: Searched,
    of: plain::Stage,
    search: plain::Search,
    cols: Layout,
)
    requires
        s.events.len() == 3,
        instant_of(s.events[0]) == 3,
        instant_of(s.events[1]) == 1,
        instant_of(s.events[2]) == 2,
        forall|k: int| 0 <= k < 3 ==> finds(s, cols, search, true, #[trigger] s.events[k]),
    ensures
        search_command(
            s,
            of,
            Some(search),
            true,
            Flow { rows: Seq::empty(), cols },
            Flow { rows: seq![s.events[0], s.events[2], s.events[1]], cols },
        ),
        !search_command(
            s,
            of,
            Some(search),
            true,
            Flow { rows: Seq::empty(), cols },
            Flow { rows: seq![s.events[1], s.events[0], s.events[2]], cols },
        ),
{
    hide(value);
    hide(truth);
    hide(finds);
    let rows = seq![s.events[0], s.events[2], s.events[1]];
    let places = seq![0int, 2int, 1int];
    assert(places.no_duplicates());
    assert(picks(cols, s.events, rows, places));
    assert forall|k: int| 0 <= k < s.events.len() implies (places.contains(k) <==> finds(
        s,
        cols,
        search,
        true,
        #[trigger] s.events[k],
    )) by {
        if k == 0 {
            assert(places[0] == k);
        } else if k == 1 {
            assert(places[2] == k);
        } else {
            assert(places[1] == k);
        }
    }
    assert(events_found(s, cols, search, rows, places));
    let wrong = seq![s.events[1], s.events[0], s.events[2]];
    assert(!newest_first(wrong)) by {
        assert(instant_of(wrong[0]) < instant_of(wrong[1]));
    }
}

/// An event that the search does not find is not there: of three events of which it
/// finds the first and the last ("search: a text in any case" keeps b, g and h of
/// eight), three rows are not allowed.
pub(in crate::spl) proof fn check_search_drops(
    s: Searched,
    of: plain::Stage,
    search: plain::Search,
    cols: Layout,
)
    requires
        s.events.len() == 3,
        !finds(s, cols, search, true, s.events[1]),
    ensures
        !search_command(
            s,
            of,
            Some(search),
            true,
            Flow { rows: Seq::empty(), cols },
            Flow { rows: s.events, cols },
        ),
{
    hide(value);
    hide(truth);
    hide(finds);
    if search_command(
        s,
        of,
        Some(search),
        true,
        Flow { rows: Seq::empty(), cols },
        Flow { rows: s.events, cols },
    ) {
        let places = choose|places: Seq<int>| #[trigger]
            events_found(s, cols, search, s.events, places);
        assert(picks(cols, s.events, s.events, places));
        assert(0 <= places[0] < 3 && 0 <= places[1] < 3 && 0 <= places[2] < 3);
        assert(places[0] != places[1] && places[0] != places[2] && places[1] != places[2]);
        let k = if places[0] == 1 {
            0int
        } else if places[1] == 1 {
            1int
        } else {
            2int
        };
        assert(places[k] == 1);
        assert(places.contains(1));
        assert(finds(s, cols, search, true, s.events[1]));
    }
}

/// A `search` further down keeps the rows its terms hold of, in their order: of rows
/// for which they hold, do not, and hold, the first and the last ("search: a later
/// search"). The two in the other order are not allowed.
pub(in crate::spl) proof fn check_later_search_keeps(
    s: Searched,
    of: plain::Stage,
    search: plain::Search,
    cols: Layout,
    a: Record,
    b: Record,
    c: Record,
)
    requires
        finds(s, cols, search, false, a),
        !finds(s, cols, search, false, b),
        finds(s, cols, search, false, c),
        apart(cols, a, c),
    ensures
        search_command(
            s,
            of,
            Some(search),
            false,
            three(cols, a, b, c),
            Flow { rows: seq![a, c], cols },
        ),
        !search_command(
            s,
            of,
            Some(search),
            false,
            three(cols, a, b, c),
            Flow { rows: seq![c, a], cols },
        ),
{
    hide(value);
    hide(truth);
    hide(finds);
    let keep = |row: Record| finds(s, cols, search, false, row);
    lemma_filter3(a, b, c, keep);
    lemma_same_rows_refl(cols, seq![a, c]);
}

// ---- where
/// `where u="bob"`: the rows for which the condition is true, in their order (`where`
/// "a comparison with nothing is false"). A row for which it is not is not kept.
pub(in crate::spl) proof fn check_where_keeps(
    s: Searched,
    of: plain::Stage,
    e: plain::Expr,
    cols: Layout,
    a: Record,
    b: Record,
    c: Record,
)
    requires
        !where_refused(cols, e),
        truth(on_row(s, cols, a), e),
        !truth(on_row(s, cols, b), e),
        truth(on_row(s, cols, c), e),
    ensures
        where_command(s, of, Some(e), false, three(cols, a, b, c), Flow { rows: seq![a, c], cols }),
        !where_command(s, of, Some(e), false, three(cols, a, b, c), three(cols, a, b, c)),
{
    hide(value);
    hide(truth);
    hide(finds);
    let keep = |row: Record| truth(on_row(s, cols, row), e);
    lemma_filter3(a, b, c, keep);
    lemma_same_rows_refl(cols, seq![a, c]);
}

/// `where n` (Splunk: no row): a field is no condition, so the check refuses it, and
/// anything is allowed, as of a box; the search may fail there.
pub(in crate::spl) proof fn check_where_field_refused(
    s: Searched,
    of: plain::Stage,
    e: plain::Expr,
    before: Flow,
    after: Flow,
)
    requires
        e.says matches plain::Says::Name(n) && !n@.contains('.'),
    ensures
        where_refused(before.cols, e),
        where_command(s, of, Some(e), false, before, after),
{
}

/// `where n=10` of a row with n 10 and one with n 3 ("where: n=10": id 2 alone): the
/// first is kept and not the other; both is not allowed.
pub(in crate::spl) proof fn check_where_one_of_two(
    s: Searched,
    of: plain::Stage,
    e: plain::Expr,
    cols: Layout,
    a: Record,
    b: Record,
)
    requires
        !where_refused(cols, e),
        truth(on_row(s, cols, a), e),
        !truth(on_row(s, cols, b), e),
    ensures
        where_command(
            s,
            of,
            Some(e),
            false,
            Flow { rows: seq![a, b], cols },
            Flow { rows: seq![a], cols },
        ),
        !where_command(
            s,
            of,
            Some(e),
            false,
            Flow { rows: seq![a, b], cols },
            Flow { rows: seq![a, b], cols },
        ),
{
    hide(value);
    hide(truth);
    hide(finds);
    let keep = |row: Record| truth(on_row(s, cols, row), e);
    lemma_filter2(a, b, keep);
    lemma_same_rows_refl(cols, seq![a]);
}

// ---- eval
/// `eval a=1, b=a+1` gives b 2: "each reading the one before". The second assignment
/// is asked of the row the first left, with what is known after it.
pub(in crate::spl) proof fn check_eval_reads_the_one_before(
    s: Searched,
    cols: Layout,
    parts: Seq<plain::Assigned>,
    row: Record,
)
    requires
        parts.len() == 2,
        parts[0].name@ == "a"@ && parts[0].value is Some,
        parts[1].name@ == "b"@ && parts[1].value is Some,
    ensures
        ({
            let first = put(row, "a"@, value(on_row(s, cols, row), parts[0].value->0));
            let layout = assigned_layout(cols, "a"@, parts[0].value->0);
            eval_row(s, cols, parts, 2, row) == put(
                first,
                "b"@,
                value(on_row(s, layout, first), parts[1].value->0),
            )
        }),
{
    hide(value);
    hide(truth);
    hide(finds);
    reveal_strlit("a");
    reveal_strlit("b");
    reveal_with_fuel(eval_layout, 2);
    reveal_with_fuel(eval_row, 3);
    assert(column_of("a"@) == "a"@);
    assert(column_of("b"@) == "b"@);
    assert(eval_layout(cols, parts, 0) == cols);
    assert(eval_layout(cols, parts, 1) == assigned_layout(cols, "a"@, parts[0].value->0));
    assert(eval_row(s, cols, parts, 0, row) == row);
}

/// `eval x=null()` (Splunk: no x): "an assignment of nothing takes the field away".
pub(in crate::spl) proof fn check_eval_nothing_takes_away(
    s: Searched,
    cols: Layout,
    parts: Seq<plain::Assigned>,
    row: Record,
)
    requires
        parts.len() == 1,
        parts[0].name@ == "x"@ && parts[0].value is Some,
        value(on_row(s, cols, row), parts[0].value->0) is Missing,
    ensures
        eval_row(s, cols, parts, 1, row) == without(row, "x"@),
{
    hide(value);
    hide(truth);
    hide(finds);
    reveal_with_fuel(eval_layout, 1);
    reveal_with_fuel(eval_row, 2);
    reveal_strlit("x");
    assert(column_of("x"@) == "x"@);
}

/// `eval x=n>1` (Splunk: no row): "Fields cannot be assigned a boolean result", so it
/// is refused and anything is allowed; `eval x=if(n>1,1,0)` is not.
pub(in crate::spl) proof fn check_eval_condition_refused(
    cols: Layout,
    e: plain::Expr,
    a: plain::Expr,
    b: plain::Expr,
)
    requires
        e.says matches plain::Says::Compare(sign, _, x, y) && *x == a && *y == b,
    ensures
        eval_refused(cols, e),
{
}

/// `eval _time=100 | eval t=_time` gives t 100: `_time` is the column from then on, and
/// the event's own is no longer read.
pub(in crate::spl) proof fn check_eval_sets_time(cols: Layout, e: plain::Expr)
    ensures
        assigned_layout(cols, "_time"@, e).clock is Column,
        place_of(assigned_layout(cols, "_time"@, e), "_time"@) == "_time"@,
        !assigned_layout(cols, "_indextime"@, e).arrival,
{
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    assert(column_of("_time"@) == "_time"@);
}

// ---- table and fields
/// `table id` of an event: every column but `id` goes, `_time` and `_raw` too
/// (Splunk: "internal: table id"); the rows have no other column.
pub(in crate::spl) proof fn check_table_drops_internal(cols: Layout)
    requires
        cols.clock is Own,
        !cols.closed,
    ensures
        table_layout(cols, seq!["id"@]).clock is Gone,
        table_layout(cols, seq!["id"@]).closed,
        !table_layout(cols, seq!["id"@]).arrival,
        !listed_name(seq!["id"@], "_raw"@),
        listed_name(seq!["id"@], "id"@),
{
    reveal_strlit("id");
    reveal_strlit("_raw");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    assert(seq!["id"@][0] == "id"@);
    if listed_name(seq!["id"@], "_time"@) {
        assert(!opentide_semantics::nodes::fits_name("id"@, "_time"@)) by {
            reveal_with_fuel(opentide_semantics::nodes::fits_name, 2);
        }
    }
    if listed_name(seq!["id"@], "_raw"@) {
        assert(!opentide_semantics::nodes::fits_name("id"@, "_raw"@)) by {
            reveal_with_fuel(opentide_semantics::nodes::fits_name, 2);
        }
    }
    if listed_name(seq!["id"@], "_indextime"@) {
        assert(!opentide_semantics::nodes::fits_name("id"@, "_indextime"@)) by {
            reveal_with_fuel(opentide_semantics::nodes::fits_name, 2);
        }
    }
    assert(opentide_semantics::nodes::fits_name("id"@, "id"@)) by {
        reveal_with_fuel(opentide_semantics::nodes::fits_name, 3);
    }
    assert(seq!["id"@][0] == "id"@);
}

/// `table id _indextime` keeps `_indextime` (Splunk: "internal: table id _indextime"):
/// in a table that has no other column it is a column of its own, which holds the
/// event's.
pub(in crate::spl) proof fn check_table_keeps_indextime(cols: Layout, row: Record)
    requires
        cols.clock is Own,
        !cols.closed,
        cols.arrival,
        !cols.known.contains_key("_indextime"@),
    ensures
        table_row(cols, seq!["id"@, "_indextime"@], row) == put(
            kept_columns(row, |name: Text| listed_name(seq!["id"@, "_indextime"@], name)),
            "_indextime"@,
            at(row, "$arrived"@),
        ),
{
    reveal_strlit("_indextime");
    reveal_strlit("id");
    reveal_strlit("$arrived");
    let names = seq!["id"@, "_indextime"@];
    assert(opentide_semantics::nodes::fits_name("_indextime"@, "_indextime"@)) by {
        reveal_with_fuel(opentide_semantics::nodes::fits_name, 11);
    }
    assert(names[1] == "_indextime"@);
    assert(listed_name(names, "_indextime"@));
    assert(!starred("id"@) && !starred("_indextime"@));
    assert(!exists|i: int| 0 <= i < names.len() && starred(#[trigger] names[i])) by {
        assert forall|i: int| 0 <= i < names.len() implies !starred(#[trigger] names[i]) by {
            if i == 0 {
                assert(names[0] == "id"@);
            } else {
                assert(names[1] == "_indextime"@);
            }
        }
    }
    assert(table_layout(cols, names).closed);
}

/// `fields id` keeps `id` and every internal field, `_x` that `eval` set among them,
/// and drops `index` and `u` (Splunk: "internal: fields id").
pub(in crate::spl) proof fn check_fields_keeps_internal()
    ensures
        fields_keeps(false, seq!["id"@], "_x"@),
        fields_keeps(false, seq!["id"@], "_indextime"@),
        fields_keeps(false, seq!["id"@], "id"@),
        !fields_keeps(false, seq!["id"@], "u"@),
{
    reveal_strlit("id");
    reveal_strlit("_x");
    reveal_strlit("_indextime");
    reveal_strlit("u");
    assert(opentide_semantics::nodes::fits_name("id"@, "id"@)) by {
        reveal_with_fuel(opentide_semantics::nodes::fits_name, 3);
    }
    assert(seq!["id"@][0] == "id"@);
    if listed_name(seq!["id"@], "u"@) {
        assert(!opentide_semantics::nodes::fits_name("id"@, "u"@)) by {
            reveal_with_fuel(opentide_semantics::nodes::fits_name, 2);
        }
    }
}

/// `fields - _*` takes every internal field away, `_time` and `_indextime` too
/// (Splunk: "internal: fields - _*"), and keeps `u`.
pub(in crate::spl) proof fn check_fields_minus_internal(cols: Layout)
    ensures
        fields_layout(cols, true, seq!["_*"@]).clock is Gone,
        !fields_layout(cols, true, seq!["_*"@]).arrival,
        fields_keeps(true, seq!["_*"@], "u"@),
{
    reveal_strlit("_*");
    reveal_strlit("u");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    assert(opentide_semantics::nodes::fits_name("_*"@, "_time"@)) by {
        reveal_with_fuel(opentide_semantics::nodes::fits_name, 7);
    }
    assert(opentide_semantics::nodes::fits_name("_*"@, "_indextime"@)) by {
        reveal_with_fuel(opentide_semantics::nodes::fits_name, 12);
    }
    assert(seq!["_*"@][0] == "_*"@);
    if listed_name(seq!["_*"@], "u"@) {
        assert(!opentide_semantics::nodes::fits_name("_*"@, "u"@)) by {
            reveal_with_fuel(opentide_semantics::nodes::fits_name, 2);
        }
    }
}

// ---- rename
/// `rename a as x, a as y` gives y alone (Splunk: "rename: one name twice"): the later
/// item with the same old name is the one that counts.
pub(in crate::spl) proof fn check_rename_twice(cols: Layout, row: Record)
    requires
        !cols.elements.contains_key("a"@),
    ensures
        rename_row(cols, seq![("a"@, "x"@), ("a"@, "y"@)], 2, row) == renamed_row(
            cols,
            "a"@,
            "y"@,
            row,
        ),
{
    reveal_strlit("a");
    reveal_strlit("x");
    reveal_strlit("y");
    let items = seq![("a"@, "x"@), ("a"@, "y"@)];
    assert(renamed_again(items, 0)) by {
        assert(items[1].0 == items[0].0);
    }
    assert(!renamed_again(items, 1));
    reveal_with_fuel(rename_layout, 2);
    reveal_with_fuel(rename_row, 3);
    assert(rename_layout(cols, items, 1) == cols);
    assert(rename_row(cols, items, 1, row) == row);
}

/// `rename a as b, b as c` gives c alone (Splunk: "rename: a chain in the order it is
/// written"): each item reads the row the one before left.
pub(in crate::spl) proof fn check_rename_chain(cols: Layout, row: Record)
    ensures
        rename_row(cols, seq![("a"@, "b"@), ("b"@, "c"@)], 2, row) == renamed_row(
            renamed_layout(cols, "a"@, "b"@),
            "b"@,
            "c"@,
            renamed_row(cols, "a"@, "b"@, row),
        ),
{
    reveal_strlit("a");
    reveal_strlit("b");
    reveal_strlit("c");
    let items = seq![("a"@, "b"@), ("b"@, "c"@)];
    assert(!renamed_again(items, 0)) by {
        assert(items[1].0 != items[0].0);
    }
    assert(!renamed_again(items, 1));
    reveal_with_fuel(rename_layout, 2);
    reveal_with_fuel(rename_row, 3);
    assert(rename_layout(cols, items, 1) == renamed_layout(cols, "a"@, "b"@));
}

/// `rename x as a` without an `x` takes `a` away (Splunk: "rename: x as a" keeps b and c
/// alone; profile "One of that name is replaced, also by nothing").
pub(in crate::spl) proof fn check_rename_by_nothing(cols: Layout, row: Record)
    requires
        cols.clock is Own,
        !cols.known.contains_key("x"@),
        at(row, place_of(cols, "x"@)) is Missing,
    ensures
        renamed_row(cols, "x"@, "a"@, row) == without(without(row, "x"@), "a"@),
{
    reveal_strlit("x");
    reveal_strlit("a");
    assert(place_of(cols, "x"@) == "x"@);
    assert(column_of("a"@) == "a"@);
}

/// `rename p.* as x*` of p.a gives xa (Splunk: "rename: p.* as x*"), and leaves q.
pub(in crate::spl) proof fn check_rename_pattern()
    ensures
        moved_name(seq!['p', '.', '*'], seq!['x', '*'], seq!['p', '.', 'a']) == Some(
            seq!['x', 'a'],
        ),
        moved_name(seq!['p', '.', '*'], seq!['x', '*'], seq!['q']) is None,
{
    let from = seq!['p', '.', '*'];
    let to = seq!['x', '*'];
    let star = seq!['*'];
    reveal_strlit("*");
    assert("*"@ =~= star);
    reveal_with_fuel(opentide_semantics::text::find, 4);
    assert(!opentide_semantics::text::starts(from.skip(0), star)) by {
        assert(from.skip(0).take(1)[0] == 'p');
    }
    assert(!opentide_semantics::text::starts(from.skip(1), star)) by {
        assert(from.skip(1).take(1)[0] == '.');
    }
    assert(opentide_semantics::text::starts(from.skip(2), star)) by {
        assert(from.skip(2).take(1) =~= star);
    }
    assert(!opentide_semantics::text::starts(to.skip(0), star)) by {
        assert(to.skip(0).take(1)[0] == 'x');
    }
    assert(opentide_semantics::text::starts(to.skip(1), star)) by {
        assert(to.skip(1).take(1) =~= star);
    }
    assert(opentide_semantics::text::find(from, star, 2) == Some(2nat));
    assert(opentide_semantics::text::find(from, star, 1) == Some(2nat));
    assert(opentide_semantics::text::find(from, star, 0) == Some(2nat));
    assert(opentide_semantics::text::find(to, star, 1) == Some(1nat));
    assert(opentide_semantics::text::find(to, star, 0) == Some(1nat));
    assert(from.take(2) =~= seq!['p', '.']);
    assert(from.skip(3) =~= Seq::<char>::empty());
    assert(seq!['p', '.', 'a'].take(2) =~= seq!['p', '.']);
    assert(seq!['p', '.', 'a'].skip(3) =~= Seq::<char>::empty());
    assert(seq!['p', '.', 'a'].subrange(2, 3) =~= seq!['a']);
    assert(to.take(1) + seq!['a'] + to.skip(2) =~= seq!['x', 'a']);
}

// ---- head, tail and reverse
proof fn lemma_digit(c: char)
    requires
        '0' <= c <= '9',
    ensures
        whole(seq![c]) == Some((c as nat - 48) as nat),
{
    let t = seq![c];
    reveal_with_fuel(opentide_semantics::text::leading, 2);
    reveal_with_fuel(opentide_semantics::text::digits_value, 2);
    assert(t.skip(1) =~= Seq::<char>::empty());
    assert(t.drop_last() =~= Seq::<char>::empty());
}

proof fn lemma_digits()
    ensures
        whole("0"@) == Some(0nat),
        whole("2"@) == Some(2nat),
        whole("3"@) == Some(3nat),
{
    reveal_strlit("0");
    reveal_strlit("2");
    reveal_strlit("3");
    lemma_digit('0');
    lemma_digit('2');
    lemma_digit('3');
    assert("0"@ =~= seq!['0']);
    assert("2"@ =~= seq!['2']);
    assert("3"@ =~= seq!['3']);
}

/// `head 3` over eight events gives the newest three ("head: the newest": f, g, h),
/// the first three in the running order; two are not allowed.
pub(in crate::spl) proof fn check_head_three(
    s: Searched,
    of: plain::Stage,
    cut: plain::Cut,
    cols: Layout,
    rows: Seq<Record>,
)
    requires
        bare(of),
        !cut.other,
        cut.number matches Some(n) && n@ == "3"@,
        rows.len() == 8,
    ensures
        head_command(s, of, cut, false, Flow { rows, cols }, Flow { rows: rows.take(3), cols }),
        !head_command(s, of, cut, false, Flow { rows, cols }, Flow { rows: rows.take(2), cols }),
{
    reveal_strlit("3");
    reveal_strlit("limit");
    lemma_no_option(of, "limit"@);
    lemma_digits();
    assert(how_many(of, cut) == Some(3nat));
    assert(cut_said(of, cut, seq!["limit"@]));
}

/// `head` without a number gives ten (Splunk: `head` over twelve rows gives 1 to 10).
pub(in crate::spl) proof fn check_head_ten(of: plain::Stage, cut: plain::Cut)
    requires
        bare(of),
        cut.number is None,
    ensures
        how_many(of, cut) == Some(10nat),
{
    reveal_strlit("limit");
    lemma_no_option(of, "limit"@);
}

/// `head 3 limit=2` gives nothing (Splunk): both is no form Splunk has, so anything is
/// allowed, as of a box. `head limit=2` alone takes two ("head: with its option").
pub(in crate::spl) proof fn check_head_limit(of: plain::Stage, cut: plain::Cut)
    requires
        with_option(of, "limit"@, "2"@),
    ensures
        cut.number is Some ==> how_many(of, cut) is None,
        cut.number is None ==> how_many(of, cut) == Some(2nat),
{
    reveal_strlit("limit");
    reveal_strlit("2");
    lemma_one_option(of, "limit"@, "2"@);
    lemma_digits();
}

/// `head 0` and `tail 0` are no form Splunk has ("The number of results must be a positive
/// number"), so they are boxes, and may fail the search.
pub(in crate::spl) proof fn check_head_zero(
    s: Searched,
    of: plain::Stage,
    cut: plain::Cut,
    before: Flow,
    after: Flow,
)
    requires
        bare(of),
        cut.number matches Some(n) && n@ == "0"@,
    ensures
        how_many(of, cut) is None,
        head_command(s, of, cut, false, before, after),
        tail_command(s, of, cut, false, before, after),
{
    reveal_strlit("limit");
    lemma_no_option(of, "limit"@);
    lemma_digits();
}

/// `tail 2` over twelve rows gives 12, 11 ("tail: the oldest" a, b of eight): the last,
/// the last one first; in the order they came is not allowed.
pub(in crate::spl) proof fn check_tail_two(
    s: Searched,
    of: plain::Stage,
    cut: plain::Cut,
    cols: Layout,
    a: Record,
    b: Record,
    c: Record,
)
    requires
        bare(of),
        !cut.other,
        cut.number matches Some(n) && n@ == "2"@,
        apart(cols, b, c),
    ensures
        tail_command(s, of, cut, false, three(cols, a, b, c), Flow { rows: seq![c, b], cols }),
        !tail_command(s, of, cut, false, three(cols, a, b, c), Flow { rows: seq![b, c], cols }),
{
    reveal_strlit("2");
    reveal_strlit("limit");
    lemma_no_option(of, "limit"@);
    lemma_digits();
    assert(seq![a, b, c].reverse().take(2) =~= seq![c, b]);
}

/// `tail limit=2` takes two (Splunk: 12, 11 of twelve), and `tail` ten.
pub(in crate::spl) proof fn check_tail_limit(of: plain::Stage, cut: plain::Cut, other: plain::Stage)
    requires
        with_option(of, "limit"@, "2"@),
        cut.number is None,
        !cut.other,
        bare(other),
    ensures
        cut_said(of, cut, seq!["limit"@]),
        how_many(of, cut) == Some(2nat),
        how_many(other, cut) == Some(10nat),
{
    reveal_strlit("limit");
    reveal_strlit("2");
    lemma_one_option(of, "limit"@, "2"@);
    assert(seq!["limit"@][0] == "limit"@);
    lemma_options_in(of, "limit"@, "2"@, seq!["limit"@]);
    lemma_digits();
    lemma_no_option(other, "limit"@);
}

/// `reverse`: the running order turned round ("reverse: the oldest are first").
pub(in crate::spl) proof fn check_reverse(
    s: Searched,
    of: plain::Stage,
    cols: Layout,
    a: Record,
    b: Record,
    c: Record,
)
    requires
        bare(of),
        apart(cols, a, c),
    ensures
        reverse_command(s, of, false, three(cols, a, b, c), three(cols, c, b, a)),
        !reverse_command(s, of, false, three(cols, a, b, c), three(cols, a, b, c)),
{
    assert(seq![a, b, c].reverse() =~= seq![c, b, a]);
}

/// `reverse | head 2` of eight events gives the oldest two, a and b: what `reverse`
/// gives, `head` takes the first of.
pub(in crate::spl) proof fn check_reverse_then_head(rows: Seq<Record>)
    requires
        rows.len() == 8,
    ensures
        rows.reverse().take(2) =~= seq![rows[7], rows[6]],
{
}

/// `reverse` is no box, and neither is `noop`; `timechart` is.
pub(in crate::spl) proof fn check_reverse_said(of: plain::Stage)
    requires
        of.name@ == "reverse"@,
        of.does is Unread,
    ensures
        !is_box(of),
{
    reveal_strlit("reverse");
}

// ---- sort
proof fn lemma_two_to(n: nat)
    ensures
        opentide_semantics::value::two_to(n) >= 1,
    decreases n,
{
    if n > 0 {
        lemma_two_to((n - 1) as nat);
    }
}

/// A text without a point is no address.
proof fn lemma_no_octets(t: Text)
    requires
        !t.contains('.'),
    ensures
        octets(t) is None,
{
    reveal_strlit(".");
    assert("."@ =~= seq!['.']);
    lemma_find_none(t, 0);
    assert(split(t, "."@) == seq![t]);
}

proof fn lemma_find_none(t: Text, from: nat)
    requires
        !t.contains('.'),
        "."@ == seq!['.'],
    ensures
        find(t, "."@, from) is None,
    decreases t.len() + 1 - from,
{
    if from < t.len() {
        assert(t.skip(from as int).take(1)[0] == t[from as int]);
        assert(t.contains(t[from as int]));
        assert(seq!['.'][0] == '.');
        lemma_find_none(t, from + 1);
    } else if from == t.len() {
        assert(t.skip(from as int).len() == 0);
        lemma_find_none(t, from + 1);
    }
}

/// `5 a` goes before `10 a`, by the number each starts with (`commands.toml`: `sort 0
/// v` of `10 a`, `5 a`, `9:30`, 7, 10 gives `5 a`, 7, `9:30`, 10, `10 a`), where a text
/// would put `10 a` first.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn check_sort_by_number()
    requires
        read_number("5 a"@) is None,
        read_number("5 "@) is None,
        read_number("5"@) == Some(Value::Int(5)),
        read_number("10 a"@) is None,
        read_number("10 "@) is None,
        read_number("10"@) == Some(Value::Int(10)),
    ensures
        text_order("5 a"@, "10 a"@) is Before,
        texts("10 a"@, "5 a"@) is Before,
        // Of the same number, the one that is a number and nothing else is before, as a text.
        text_order("10"@, "10 a"@) is Before,
        text_order("10"@, "10"@) is Tied,
{
    reveal_strlit("5 a");
    reveal_strlit("5 ");
    reveal_strlit("5");
    reveal_strlit("10 a");
    reveal_strlit("10 ");
    reveal_strlit("10");
    assert(blanks("5 a"@) == 0);
    assert(blanks("10 a"@) == 0);
    assert("5 a"@.skip(0) =~= "5 a"@);
    assert("10 a"@.skip(0) =~= "10 a"@);
    assert("5 a"@.take(3) =~= "5 a"@ && "5 a"@.take(2) =~= "5 "@ && "5 a"@.take(1) =~= "5"@);
    assert("10 a"@.take(4) =~= "10 a"@ && "10 a"@.take(3) =~= "10 "@ && "10 a"@.take(2) =~= "10"@);
    reveal_with_fuel(number_length, 4);
    lemma_no_octets("5 a"@);
    assert(number_start("5 a"@) == Some("5"@));
    assert(number_start("10 a"@) == Some("10"@));
    assert(blanks("10"@) == 0);
    assert("10"@.skip(0) =~= "10"@);
    lemma_no_octets("10"@);
    lemma_no_octets("10 a"@);
    assert(number_start("10"@) == Some("10"@));
    assert(!is_hex("5 a"@) && !is_hex("10 a"@) && !is_hex("10"@));
    lemma_two_to(1074);
    let t = opentide_semantics::value::two_to(1074) as int;
    assert(5 * t < 10 * t) by (nonlinear_arith)
        requires
            t >= 1,
    ;
    reveal_with_fuel(texts, 4);
    assert(texts("10"@, "10 a"@) is Before);
    assert(sort_number("10"@) == Some((Value::Int(10), true)));
    assert(sort_number("10 a"@) == Some((Value::Int(10), false)));
}

/// `0x1A` is 26 to `sort`, and `0xg` no more than the 0 it starts with (Splunk: `sort 0 v` of 27,
/// `0x1A`, 25 gives 25, `0x1A`, 27).
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn check_sort_hexadecimal()
    ensures
        sort_number("0x1A"@) == Some((Value::Int(26), true)),
        !is_hex("0xg"@),
{
    reveal_strlit("0x1A");
    reveal_strlit("0xg");
    let t = "0x1A"@;
    assert(blanks(t) == 0);
    assert(t.skip(0) =~= t);
    let digits = t.skip(2);
    assert(digits =~= seq!['1', 'A']);
    assert(digits.skip(1) =~= seq!['A']);
    assert(digits.skip(1).skip(1) =~= Seq::<char>::empty());
    reveal_with_fuel(hex_length, 3);
    assert(hex_length(digits) == 2);
    assert(digits.take(2) =~= digits);
    assert(digits.drop_last() =~= seq!['1']);
    assert(digits.drop_last().drop_last() =~= Seq::<char>::empty());
    reveal_with_fuel(hex_value, 3);
    assert(hex_value(digits) == 26);
    assert("0xg"@.skip(2)[0] == 'g');
}

/// `-` goes before 1 as a text (Splunk: `sort 0 v` of `-`, 1, a, `~` keeps them so).
pub(in crate::spl) proof fn check_sort_as_text()
    requires
        read_number("-"@) is None,
    ensures
        text_order("-"@, "1"@) is Before,
{
    reveal_strlit("-");
    reveal_strlit("1");
    assert(blanks("-"@) == 0);
    assert("-"@.skip(0) =~= "-"@ && "-"@.take(1) =~= "-"@);
    reveal_with_fuel(number_length, 2);
    assert(number_start("-"@) is None);
    reveal_with_fuel(texts, 2);
}

/// 10.0.0.9 goes before 10.0.0.10, and 10.2.0.1 before 10.10.0.1, by the numbers of the
/// addresses (Splunk: `sort 0 ip`), where the number each starts with ties the first two
/// and puts 10.10 before 10.2.
pub(in crate::spl) proof fn check_sort_addresses(a: Text, b: Text, c: Text, d: Text)
    requires
        octets(a) == Some(seq![10nat, 0, 0, 9]),
        octets(b) == Some(seq![10nat, 0, 0, 10]),
        octets(c) == Some(seq![10nat, 2, 0, 1]),
        octets(d) == Some(seq![10nat, 10, 0, 1]),
    ensures
        text_order(a, b) is Before,
        text_order(b, a) is After,
        text_order(c, d) is Before,
        text_order(a, a) is Tied,
{
    hide(octets);
    reveal_with_fuel(sizes_order, 5);
}

/// 1.2.3.4 is an address, and 1.2.3 and a text without points are none.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn check_octets()
    ensures
        octets("1.2.3.4"@) == Some(seq![1nat, 2, 3, 4]),
        octets("1.2.3"@) is None,
{
    reveal_strlit("1.2.3.4");
    reveal_strlit("1.2.3");
    reveal_strlit(".");
    lemma_digit('1');
    lemma_digit('2');
    lemma_digit('3');
    lemma_digit('4');
    lemma_split_digit('3', seq!['4']);
    lemma_split_digit('2', seq!['3', '.', '4']);
    lemma_split_digit('1', seq!['2', '.', '3', '.', '4']);
    lemma_split_digit('2', seq!['3']);
    lemma_split_digit('1', seq!['2', '.', '3']);
    lemma_split_last('4');
    lemma_split_last('3');
    assert("1.2.3.4"@ =~= seq!['1', '.'] + seq!['2', '.', '3', '.', '4']);
    assert(seq!['2', '.', '3', '.', '4'] =~= seq!['2', '.'] + seq!['3', '.', '4']);
    assert(seq!['3', '.', '4'] =~= seq!['3', '.'] + seq!['4']);
    assert("1.2.3"@ =~= seq!['1', '.'] + seq!['2', '.', '3']);
    assert(seq!['2', '.', '3'] =~= seq!['2', '.'] + seq!['3']);
    let four = split("1.2.3.4"@, "."@);
    assert(four =~= seq![seq!['1'], seq!['2'], seq!['3'], seq!['4']]);
    assert(four.map_values(|p: Text| whole(p)->0) =~= seq![1nat, 2, 3, 4]);
    assert(split("1.2.3"@, "."@).len() == 3);
}

proof fn lemma_split_digit(c: char, rest: Text)
    requires
        c != '.',
    ensures
        split(seq![c, '.'] + rest, "."@) == seq![seq![c]] + split(rest, "."@),
{
    reveal_strlit(".");
    let t = seq![c, '.'] + rest;
    let by = "."@;
    assert(by =~= seq!['.']);
    assert(t.skip(0).take(1) =~= seq![c]);
    assert(t.skip(1).take(1) =~= by);
    assert(seq![c][0] != by[0]);
    reveal_with_fuel(find, 3);
    assert(find(t, by, 1) == Some(1nat));
    assert(find(t, by, 0) == Some(1nat));
    assert(t.take(1) =~= seq![c]);
    assert(t.skip(2) =~= rest);
}

proof fn lemma_split_last(c: char)
    requires
        c != '.',
    ensures
        split(seq![c], "."@) == seq![seq![c]],
{
    reveal_strlit(".");
    let by = "."@;
    assert(by =~= seq!['.']);
    assert(seq![c].skip(0).take(1) =~= seq![c]);
    assert(seq![c].skip(1).len() == 0);
    assert(seq![c][0] != by[0]);
    reveal_with_fuel(find, 3);
}

/// `sort 0 l` where l is a, b goes by `a`, a line feed and `b` (Splunk: after a alone), and
/// a list of no value has none.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn check_sort_list(a: Text, b: Text)
    ensures
        sort_text(Value::List(seq![Value::Str(a), Value::Str(b)])) == Some(a + "\n"@ + b),
        sort_text(Value::Str(a)) == Some(a),
        sort_text(Value::List(Seq::empty())) is None,
        sort_text(Value::Missing) is None,
{
    hide(super::super::joined::flat);
    super::joined::check_join_list(a, b);
    super::joined::lemma_text(a);
}

/// Where the keys go round among three rows, any order of the rows is allowed; where they
/// go round among none, only one in their order.
pub(in crate::spl) proof fn check_sort_round(
    s: Searched,
    cols: Layout,
    keys_of: Seq<(Text, bool)>,
    from: Seq<Record>,
    rows: Seq<Record>,
)
    requires
        rearranged(cols, from, rows),
        !in_order(s, cols, keys_of, rows),
    ensures
        goes_round(s, cols, keys_of, from, 0, 1, 2) ==> sorts(s, cols, keys_of, from, rows),
        (forall|i: int, j: int, k: int| !#[trigger] goes_round(s, cols, keys_of, from, i, j, k))
            ==> !sorts(s, cols, keys_of, from, rows),
{
    hide(rearranged);
    hide(in_order);
    hide(goes_round);
}

/// `+5`, `,` and `-3` go round (Splunk): `+5` before `,` and that before `-3`, but -3 before
/// 5.
pub(in crate::spl) proof fn check_goes_round(
    s: Searched,
    cols: Layout,
    keys_of: Seq<(Text, bool)>,
    a: Record,
    b: Record,
    c: Record,
)
    requires
        rows_order(s, cols, keys_of, keys_of.len(), a, b) is Before,
        rows_order(s, cols, keys_of, keys_of.len(), b, c) is Before,
        rows_order(s, cols, keys_of, keys_of.len(), a, c) is After,
    ensures
        goes_round(s, cols, keys_of, seq![a, b, c], 0, 1, 2),
        !goes_round(s, cols, keys_of, seq![a, b, c], 1, 2, 2),
{
    hide(rows_order);
    let rows = seq![a, b, c];
    assert(rows[0] == a && rows[1] == b && rows[2] == c);
}

/// A row without the field is last, both ways ("sort: numbers, then texts, then
/// nothing"; Splunk: `sort 0 -v` puts the row without v last).
pub(in crate::spl) proof fn check_sort_nothing_last(t: Text)
    ensures
        key_order(Some(t), None, false) is Before,
        key_order(Some(t), None, true) is Before,
        key_order(None, Some(t), true) is After,
{
}

/// `sort 0 - k +u w` goes down by `k` and `w` and up by `u`; `sort 0 -k u` up by `u`
/// (Splunk, round 1).
pub(in crate::spl) proof fn check_sort_signs(
    keys_of: Seq<Option<plain::SortKey>>,
    k: plain::SortKey,
    u: plain::SortKey,
    w: plain::SortKey,
)
    requires
        keys_of == seq![Some(k), Some(u), Some(w)],
        k.sign == Some(true) && k.apart,
        u.sign == Some(false) && !u.apart,
        w.sign is None,
    ensures
        goes_down(keys_of, 0),
        !goes_down(keys_of, 1),
        goes_down(keys_of, 2),
        !goes_down(seq![Some(plain::SortKey { apart: false, ..k }), Some(w)], 1),
{
    reveal_with_fuel(sign_before, 3);
}

/// `sort 4 limit=2 id` keeps two ("sort: limit wins over the number"), `sort 0` all,
/// and `sort` alone 10000.
pub(in crate::spl) proof fn check_sort_count(
    of: plain::Stage,
    sort: plain::Sort,
    other: plain::Stage,
)
    requires
        with_option(of, "limit"@, "2"@),
        bare(other),
    ensures
        sort_count(of, sort) == Some(2nat),
        sort.number is None ==> sort_count(other, sort) == Some(10000nat),
        first_rows(seq![Seq::<(Text, Value)>::empty(), Seq::empty(), Seq::empty()], 0).len() == 3,
{
    reveal_strlit("limit");
    reveal_strlit("2");
    lemma_one_option(of, "limit"@, "2"@);
    lemma_digits();
    lemma_no_option(other, "limit"@);
}

/// Sorted rows by a key with no ties: of rows with keys 2, 1 and 3 (ascending), 1, 2,
/// 3 is the one order allowed where the keys are known to stand so.
pub(in crate::spl) proof fn check_sort_in_order(
    s: Searched,
    cols: Layout,
    keys_of: Seq<(Text, bool)>,
    a: Record,
    b: Record,
    c: Record,
)
    requires
        rows_order(s, cols, keys_of, keys_of.len(), a, b) is After,
        rows_order(s, cols, keys_of, keys_of.len(), b, a) is Before,
    ensures
        !in_order(s, cols, keys_of, seq![a, b, c]),
{
    let rows = seq![a, b, c];
    assert(rows[0] == a && rows[1] == b);
}

// ---- dedup
/// A list is one key: a, b is not b, a ("dedup: a list is one key"; Splunk: of a, b; b,
/// a; a, b; a it keeps the first, second and fourth).
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn check_dedup_list_key()
    ensures
        key_of(Value::List(seq![Value::Str("a"@), Value::Str("b"@)])) != key_of(
            Value::List(seq![Value::Str("b"@), Value::Str("a"@)]),
        ),
        key_of(Value::Missing) is None,
{
    reveal_strlit("a");
    reveal_strlit("b");
    let ab = Value::List(seq![Value::Str("a"@), Value::Str("b"@)]);
    let ba = Value::List(seq![Value::Str("b"@), Value::Str("a"@)]);
    assert(texts_held(ab)[0] == Some("a"@));
    assert(texts_held(ba)[0] == Some("b"@));
}

/// `dedup h` keeps the first row of each key, in the running order ("dedup: the newest
/// of each"): of keys web1, web1, db1, the first and the third.
pub(in crate::spl) proof fn check_dedup_first(
    s: Searched,
    cols: Layout,
    names: Seq<Text>,
    a: Record,
    b: Record,
    c: Record,
    one: Seq<Seq<Option<Text>>>,
    two: Seq<Seq<Option<Text>>>,
)
    requires
        row_key(s, cols, names, a) == Some(one),
        row_key(s, cols, names, b) == Some(one),
        row_key(s, cols, names, c) == Some(two),
        one != two,
    ensures
        dedup_rows(s, cols, names, 1, false, seq![a, b, c]) =~= seq![a, c],
{
    let rows = seq![a, b, c];
    let key = |r: Record| row_key(s, cols, names, r) == Some(one);
    let key2 = |r: Record| row_key(s, cols, names, r) == Some(two);
    reveal_with_fuel(Seq::filter, 4);
    assert(rows.take(0) =~= Seq::<Record>::empty());
    assert(rows.take(1) =~= seq![a]);
    assert(rows.take(2) =~= seq![a, b]);
    assert(rows.take(0).filter(key).len() == 0);
    assert(rows.take(1).filter(key) =~= seq![a]);
    assert(rows.take(2).filter(key2).len() == 0);
    assert(deduped(s, cols, names, 1, false, rows, 0));
    assert(!deduped(s, cols, names, 1, false, rows, 1));
    assert(deduped(s, cols, names, 1, false, rows, 2));
    let pairs = Seq::new(rows.len(), |i: int| (i, rows[i]));
    let keep = |p: (int, Record)| deduped(s, cols, names, 1, false, rows, p.0);
    assert(pairs =~= seq![(0int, a), (1int, b), (2int, c)]);
    assert(pairs.filter(keep) =~= seq![(0int, a), (2int, c)]);
}

/// A row without the key is dropped, and kept with `keepempty=t` ("dedup: a row
/// without the key is dropped", "dedup: or kept").
pub(in crate::spl) proof fn check_dedup_empty(
    s: Searched,
    cols: Layout,
    names: Seq<Text>,
    rows: Seq<Record>,
)
    requires
        rows.len() == 1,
        row_key(s, cols, names, rows[0]) is None,
    ensures
        !deduped(s, cols, names, 1, false, rows, 0),
        deduped(s, cols, names, 1, true, rows, 0),
{
}

// ---- fillnull
/// `fillnull value=none u n` puts none where u is not there, and keeps `""` ("fillnull:
/// an empty text stays").
pub(in crate::spl) proof fn check_fillnull_puts(cols: Layout, row: Record, other: Record)
    requires
        cols.clock is Own,
        !cols.known.contains_key("u"@),
        at(row, "u"@) is Missing,
        at(other, "u"@) == Value::Str(Seq::empty()),
    ensures
        filled(cols, row, "u"@, "none"@) == put(row, "u"@, Value::Str("none"@)),
        filled(cols, other, "u"@, "none"@) == other,
{
    reveal_strlit("u");
    reveal_strlit("none");
    assert(place_of(cols, "u"@) == "u"@);
}

/// `fillnull` without `value=` puts 0 (Splunk: "fillnull: default").
pub(in crate::spl) proof fn check_fillnull_zero(of: plain::Stage)
    requires
        bare(of),
    ensures
        fill_value(of) == "0"@,
{
    reveal_strlit("0");
    reveal_strlit("value");
    lemma_no_option(of, "value"@);
}

/// A field that holds a list of no value is there, and `fillnull a` leaves it so
/// (Splunk: "makemv: no value fillnull" has `mvcount` 0).
pub(in crate::spl) proof fn check_fillnull_empty_list(cols: Layout, row: Record)
    requires
        cols.clock is Own,
        !cols.known.contains_key("a"@),
        at(row, "a"@) == Value::List(Seq::empty()),
    ensures
        filled(cols, row, "a"@, "0"@) == row,
{
    reveal_strlit("a");
    reveal_strlit("0");
    assert(place_of(cols, "a"@) == "a"@);
}

// ---- makemv, nomv and mvexpand
/// `makemv delim="," a` of `a,,b` gives a, b, without the empty value
/// (`commands.toml`).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(in crate::spl) proof fn check_makemv_drops_empty()
    requires
        opentide_semantics::text::split("a,,b"@, ","@) == seq!["a"@, ""@, "b"@],
    ensures
        split_values(Value::Str("a,,b"@), ","@) == Value::List(
            seq![Value::Str("a"@), Value::Str("b"@)],
        ),
{
    reveal_strlit("a,,b");
    reveal_strlit(",");
    reveal_strlit("a");
    reveal_strlit("");
    reveal_strlit("b");
    let v = Value::Str("a,,b"@);
    reveal_with_fuel(Seq::filter, 4);
    assert(texts_held(v) =~= seq![Some("a,,b"@)]);
    let some = |t: Option<Text>| t is Some;
    assert(texts_held(v).filter(some) =~= seq![Some("a,,b"@)]);
    assert(texts_held(v).filter(some).map_values(|t: Option<Text>| t->0) =~= seq!["a,,b"@]);
    assert(opentide_semantics::text::joined(seq!["a,,b"@], seq!['\n']) == "a,,b"@);
    let full = |t: Text| t.len() > 0;
    assert(seq!["a"@, ""@, "b"@].filter(full) =~= seq!["a"@, "b"@]);
    assert(seq!["a"@, "b"@].map_values(|t: Text| Value::Str(t)) =~= seq![
        Value::Str("a"@),
        Value::Str("b"@),
    ]);
}

/// `makemv` of `""` leaves a field with no value, which is there (Splunk: `isnull` of
/// it is false, `mvcount` 0, `where a!="q"` keeps the row; #5632).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(in crate::spl) proof fn check_makemv_no_value()
    requires
        opentide_semantics::text::split(""@, ","@) == seq![""@],
    ensures
        split_values(Value::Str(""@), ","@) == Value::List(Seq::empty()),
{
    reveal_strlit("");
    reveal_strlit(",");
    let v = Value::Str(""@);
    reveal_with_fuel(Seq::filter, 2);
    assert(texts_held(v) =~= seq![Some(""@)]);
    let some = |t: Option<Text>| t is Some;
    assert(texts_held(v).filter(some) =~= seq![Some(""@)]);
    assert(texts_held(v).filter(some).map_values(|t: Option<Text>| t->0) =~= seq![""@]);
    let full = |t: Text| t.len() > 0;
    assert(seq![""@].drop_last() =~= Seq::<Text>::empty());
    assert(seq![""@].filter(full) =~= Seq::<Text>::empty());
    assert(Seq::<Text>::empty().map_values(|t: Text| Value::Str(t)) =~= Seq::<Value>::empty());
}

proof fn lemma_texts_of_two(x: Text, y: Text)
    ensures
        texts_held(Value::List(seq![Value::Str(x), Value::Str(y)])) == seq![Some(x), Some(y)],
{
    let v = Value::List(seq![Value::Str(x), Value::Str(y)]);
    assert(one(v) == v);
    assert(listed(one(v)) =~= seq![Value::Str(x), Value::Str(y)]);
    assert(texts_held(v) =~= seq![Some(x), Some(y)]);
}

proof fn lemma_some_two(x: Text, y: Text)
    ensures
        seq![Some(x), Some(y)].filter(|t: Option<Text>| t is Some).map_values(
            |t: Option<Text>| t->0,
        ) == seq![x, y],
{
    let some = |t: Option<Text>| t is Some;
    reveal_with_fuel(Seq::filter, 3);
    assert(seq![Some(x), Some(y)].drop_last() =~= seq![Some(x)]);
    assert(seq![Some(x)].drop_last() =~= Seq::<Option<Text>>::empty());
    assert(seq![Some(x), Some(y)].filter(some) =~= seq![Some(x), Some(y)]);
    assert(seq![Some(x), Some(y)].filter(some).map_values(|t: Option<Text>| t->0) =~= seq![x, y]);
}

/// `makemv delim=","` of a field of `x,y` and `z` reads them with a line feed between:
/// x and `y\nz` (Splunk: "makemv: of several"; #5632).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(in crate::spl) proof fn check_makemv_of_several()
    requires
        opentide_semantics::text::split("x,y\nz"@, ","@) == seq!["x"@, "y\nz"@],
    ensures
        split_values(Value::List(seq![Value::Str("x,y"@), Value::Str("z"@)]), ","@) == Value::List(
            seq![Value::Str("x"@), Value::Str("y\nz"@)],
        ),
{
    reveal_strlit("x,y");
    reveal_strlit("z");
    reveal_strlit("x,y\nz");
    reveal_strlit("x");
    reveal_strlit("y\nz");
    lemma_texts_of_two("x,y"@, "z"@);
    lemma_some_two("x,y"@, "z"@);
    assert(opentide_semantics::text::joined(seq!["x,y"@, "z"@], seq!['\n']) =~= "x,y\nz"@) by {
        reveal_with_fuel(opentide_semantics::text::joined, 2);
        assert(seq!["x,y"@, "z"@].drop_last() =~= seq!["x,y"@]);
    }
    let full = |t: Text| t.len() > 0;
    reveal_with_fuel(Seq::filter, 3);
    assert(seq!["x"@, "y\nz"@].drop_last() =~= seq!["x"@]);
    assert(seq!["x"@].drop_last() =~= Seq::<Text>::empty());
    assert(seq!["x"@, "y\nz"@].filter(full) =~= seq!["x"@, "y\nz"@]);
    assert(seq!["x"@, "y\nz"@].map_values(|t: Text| Value::Str(t)) =~= seq![
        Value::Str("x"@),
        Value::Str("y\nz"@),
    ]);
}

/// `mvexpand a` of a, b gives a row for each, in order ("mvexpand: a row for each
/// value").
pub(in crate::spl) proof fn check_mvexpand_each(some: bool, row: Record)
    requires
        at(row, "a"@) == Value::List(seq![Value::Str("p"@), Value::Str("q"@)]),
    ensures
        expanded(some, "a"@, 0, row) =~= seq![
            put(row, "a"@, Value::Str("p"@)),
            put(row, "a"@, Value::Str("q"@)),
        ],
        expanded(some, "a"@, 1, row) =~= seq![put(row, "a"@, Value::Str("p"@))],
{
    reveal_strlit("a");
    reveal_strlit("p");
    reveal_strlit("q");
}

/// A row without the field stays: with `""` where another has it, and with nothing where none has
/// (Splunk: "mvexpand: two fields, one that no row has a value in").
pub(in crate::spl) proof fn check_mvexpand_missing(one: Record, other: Record)
    requires
        at(one, "a"@) is Missing,
        at(other, "a"@) == Value::Str(Seq::empty()),
    ensures
        expanded(some_has(seq![one, other], "a"@), "a"@, 0, one) =~= seq![
            put(one, "a"@, Value::Str(Seq::empty())),
        ],
        expanded(some_has(seq![one, one], "a"@), "a"@, 0, one) =~= seq![
            put(one, "a"@, Value::Missing),
        ],
{
    reveal_strlit("a");
    assert(seq![one, other][1] == other);
}

/// A field with no value gives no row ("mvexpand: a makemv that leaves no value":
/// `stats count` is 0).
pub(in crate::spl) proof fn check_mvexpand_no_value(some: bool, row: Record)
    requires
        at(row, "a"@) == Value::List(Seq::empty()),
    ensures
        expanded(some, "a"@, 0, row).len() == 0,
{
    reveal_strlit("a");
}

// ---- convert
/// `convert num(v)` of `5 a` is 5, as written, and of `a` nothing (Splunk, round 1).
pub(in crate::spl) proof fn check_convert_num()
    requires
        read_number("5 a"@) is None,
        read_number("5 "@) is None,
        read_number("5"@) == Some(Value::Int(5)),
        read_number("a"@) is None,
    ensures
        number_text(Value::Str("5 a"@)) == Some(Value::Str("5"@)),
        number_text(Value::Str("a"@)) is None,
{
    reveal_strlit("5 a");
    reveal_strlit("5 ");
    reveal_strlit("5");
    reveal_strlit("a");
    assert(blanks("5 a"@) == 0 && blanks("a"@) == 0);
    assert("5 a"@.skip(0) =~= "5 a"@ && "a"@.skip(0) =~= "a"@);
    assert("5 a"@.take(3) =~= "5 a"@ && "5 a"@.take(2) =~= "5 "@ && "5 a"@.take(1) =~= "5"@);
    assert("a"@.take(1) =~= "a"@);
    reveal_with_fuel(number_length, 4);
}

proof fn lemma_number_digit(c: char)
    requires
        '0' <= c <= '9',
        read_number(seq![c]) is Some,
    ensures
        number_text(Value::Str(seq![c])) == Some(Value::Str(seq![c])),
{
    let t = seq![c];
    assert(blanks(t) == 0);
    assert(t.skip(0) =~= t);
    assert(t.take(1) =~= t);
    reveal_with_fuel(number_length, 2);
}

proof fn lemma_number_letter(c: char)
    requires
        read_number(seq![c]) is None,
        !is_blank(c),
    ensures
        number_text(Value::Str(seq![c])) is None,
{
    let t = seq![c];
    assert(blanks(t) == 0);
    assert(t.skip(0) =~= t);
    assert(t.take(1) =~= t);
    reveal_with_fuel(number_length, 2);
}

/// `ctime` of 1.5 is a box: Splunk writes `00:00:01.5`.
pub(in crate::spl) proof fn check_convert_ctime_fraction(
    on: super::super::super::On,
    c: Converted,
    format: Text,
)
    requires
        c.ctime,
    ensures
        convert_value(on, c, format, Value::Time(1_500_000_000)) is None,
{
    assert(super::super::super::calls::times::instant(
        super::super::super::values::Made {
            v: Value::Time(1_500_000_000),
            ty: super::super::super::values::Ty::Field,
        },
    ) == Some(Some(1_500_000_000int)));
}

/// After a row whose time has a fraction, Splunk writes `00:00:07.0` of 7: such a row and
/// those after it are not said; and `convert ctime(x) as a ctime(x) as b` is refused.
pub(in crate::spl) proof fn check_convert_after_fraction(
    s: Searched,
    cols: Layout,
    cs: Seq<Converted>,
    format: Text,
    rows: Seq<Record>,
)
    requires
        rows.len() == 3,
        converted(s, cols, cs, format, cs.len(), rows[0]) is Some,
        converted(s, cols, cs, format, cs.len(), rows[1]) is None,
    ensures
        said_up_to(s, cols, cs, format, rows, 0),
        !said_up_to(s, cols, cs, format, rows, 2),
        cs.len() == 2 && cs[0].from == cs[1].from ==> !read_once(cs),
{
    hide(converted);
    assert(converted(s, cols, cs, format, cs.len(), rows[1]) is None);
}

/// The format of `ctime` is `%m/%d/%Y %H:%M:%S` (Splunk: `convert ctime(x)` of 0 is
/// `01/01/1970 00:00:00`), and `timeformat=` replaces it.
pub(in crate::spl) proof fn check_convert_format(of: plain::Stage, other: plain::Stage)
    requires
        bare(of),
        with_option(other, "timeformat"@, "%Y-%m"@),
    ensures
        time_format(of) == "%m/%d/%Y %H:%M:%S"@,
        time_format(other) == "%Y-%m"@,
{
    reveal_strlit("timeformat");
    reveal_strlit("%Y-%m");
    reveal_strlit("%m/%d/%Y %H:%M:%S");
    lemma_no_option(of, "timeformat"@);
    lemma_one_option(other, "timeformat"@, "%Y-%m"@);
}

// ---- strcat
/// `strcat a m "x" o` with a of a and no m gives `ax` (`commands.toml`).
pub(in crate::spl) proof fn check_strcat_missing(
    s: Searched,
    cols: Layout,
    row: Record,
    words: Seq<plain::Word>,
)
    requires
        words.len() == 3,
        words[0].kind is Name && words[0].name@ == "a"@,
        words[1].kind is Name && words[1].name@ == "m"@,
        words[2].kind is Quoted && words[2].name@ == "x"@,
        field_of(s, cols, row, "a"@) == Value::Str("a"@),
        field_of(s, cols, row, "m"@) is Missing,
    ensures
        strcat_text(s, cols, row, words, 3) =~= "ax"@,
{
    reveal_strlit("a");
    reveal_strlit("m");
    reveal_strlit("x");
    reveal_strlit("ax");
    reveal_with_fuel(strcat_text, 4);
}

/// `strcat a s` gives nothing (Splunk): one field and the one it writes is no form it
/// takes; `strcat a b s` is.
pub(in crate::spl) proof fn check_strcat_two(cols: Layout, words: Seq<plain::Word>)
    requires
        words.len() == 2,
    ensures
        !strcat_said(cols, words),
{
}

/// `strcat allrequired=t a m s` with no m gives no s (Splunk); `allrequired=f` gives x.
pub(in crate::spl) proof fn check_strcat_allrequired(
    s: Searched,
    cols: Layout,
    row: Record,
    words: Seq<plain::Word>,
)
    requires
        words.len() == 2,
        words[1].kind is Name && words[1].name@ == "m"@,
        field_of(s, cols, row, "m"@) is Missing,
    ensures
        strcat_lacks(s, cols, row, words),
{
    reveal_strlit("m");
    assert(words[1].kind is Name);
}

// ---- regex
/// `regex p!="\.exe$"` keeps a row without the field, and `regex p="\.exe$"` drops it
/// ("regex: != keeps a row without the field").
pub(in crate::spl) proof fn check_regex_missing(pattern: Text)
    ensures
        !some_match(pattern, Value::Missing),
{
    assert(texts_held(Value::Missing) =~= seq![None]);
}

/// A text alone is a pattern of `_raw` (Splunk: `regex "st=4\d\d"` keeps the events
/// with a 4 after `st=`).
pub(in crate::spl) proof fn check_regex_raw(t: String)
    requires
        !(t@.len() >= 2 && t@[0] == '"' && t@[t@.len() - 1] == '"'),
    ensures
        regex_parts(plain::Tested::Text(t)) == Some(("_raw"@, false, unslashed(t@))),
{
    reveal_strlit("_raw");
}

/// A field of a list of no value is there and holds none: `regex a!="q"` keeps it
/// (Splunk: "regex: an empty list").
pub(in crate::spl) proof fn check_regex_empty_list(pattern: Text)
    ensures
        !some_match(pattern, Value::List(Seq::empty())),
{
    assert(texts_held(Value::List(Seq::empty())) =~= Seq::<Option<Text>>::empty());
}

// ---- rex
/// Without a match the field stays (Splunk: "rex: no match leaves the field"), and so
/// it does where its group took no part ("rex: a group that did not match leaves its
/// field").
pub(in crate::spl) proof fn check_rex_no_match(old: Value, m: Match)
    requires
        group_of(m, "x"@) is None,
    ensures
        group_written(old, Seq::empty(), 1, "x"@) == old,
        group_written(old, seq![m], 1, "x"@) == old,
{
    reveal_strlit("x");
}

/// `rex max_match=0 "a=(?<x>\d)|b=(?<y>\d)"` over `a=1 b=2 a=3` with y oy gives y oy,
/// 2: each group from the first match on (case "all matches over a field").
pub(in crate::spl) proof fn check_rex_first_match_on(one: Match, two: Match, three: Match)
    requires
        group_of(one, "y"@) is None,
        group_of(two, "y"@) == Some("2"@),
        group_of(three, "y"@) is None,
    ensures
        group_values(Value::Str("oy"@), seq![one, two, three], "y"@) =~= seq![
            Value::Str("oy"@),
            Value::Str("2"@),
        ],
{
    reveal_strlit("y");
    reveal_strlit("2");
    reveal_strlit("oy");
    let ms = seq![one, two, three];
    reveal_with_fuel(Seq::filter, 3);
    assert(ms.skip(1) =~= seq![two, three]);
    let took = |m: Match| group_of(m, "y"@) is Some;
    assert(seq![two, three].filter(took) =~= seq![two]);
}

/// `rex field=f "a=(?<x>\d)"` of `a=1`, `b`, `a=3` with x old gives old, 1, 3 (case "a
/// field of several values adds to what is there"), and 1, 3 without an x (Splunk).
pub(in crate::spl) proof fn check_rex_list_adds(first: Match, third: Match)
    requires
        group_of(first, "x"@) == Some(seq!['1']),
        group_of(third, "x"@) == Some(seq!['3']),
    ensures
        added(Value::Str(seq!['o']), seq![first, third], "x"@) == Value::List(
            seq![Value::Str(seq!['o']), Value::Str(seq!['1']), Value::Str(seq!['3'])],
        ),
        added(Value::Missing, seq![first, third], "x"@) == Value::List(
            seq![Value::Str(seq!['1']), Value::Str(seq!['3'])],
        ),
{
    let took = |m: Match| group_of(m, "x"@) is Some;
    reveal_with_fuel(Seq::filter, 3);
    assert(seq![first, third].drop_last() =~= seq![first]);
    assert(seq![first].drop_last() =~= Seq::<Match>::empty());
    assert(seq![first, third].filter(took) =~= seq![first, third]);
    let new = seq![first, third].filter(took).map_values(
        |m: Match| Value::Str(group_of(m, "x"@)->0),
    );
    assert(new =~= seq![Value::Str(seq!['1']), Value::Str(seq!['3'])]);
    assert(listed(one(Value::Str(seq!['o']))) =~= seq![Value::Str(seq!['o'])]);
    assert(seq![Value::Str(seq!['o'])] + new =~= seq![
        Value::Str(seq!['o']),
        Value::Str(seq!['1']),
        Value::Str(seq!['3']),
    ]);
    assert(Seq::<Value>::empty() + new =~= new);
}

/// `mode=sed "s/a/b/"` replaces the first match, `s/a/b/2` the second, `s/…/…/g` every
/// one (Splunk: of aaa, baa and aba).
pub(in crate::spl) proof fn check_sed_flags(all: Seq<Match>)
    requires
        all.len() == 3,
    ensures
        sed_matches(all, ""@) == Some(seq![all[0]]),
        sed_matches(all, "2"@) == Some(seq![all[1]]),
        sed_matches(all, "g"@) == Some(all),
{
    reveal_strlit("");
    reveal_strlit("2");
    reveal_strlit("g");
    lemma_digits();
    assert(all.take(1) =~= seq![all[0]]);
}

// ---- erex and spath
/// `erex` is a box (`commands.toml`: "unsupported"): any table may come after it
/// (Splunk: `erex x examples="web1" fromfield=h` gives x web1, which nothing here says).
pub(in crate::spl) proof fn check_erex_box(
    s: Searched,
    of: plain::Stage,
    p: Option<String>,
    before: Flow,
    after: Flow,
)
    ensures
        erex_command(s, of, p, false, before, after),
{
}

/// `spath` is a box: "a column for each path of the JSON, whose names the search does
/// not say" (Splunk: `spath input=j` of `{"a":1}` gives a 1).
pub(in crate::spl) proof fn check_spath_box(
    s: Searched,
    of: plain::Stage,
    p: Option<String>,
    before: Flow,
    after: Flow,
)
    ensures
        spath_command(s, of, p, false, before, after),
{
}

// ---- The commands that only change how results are shown
/// `noop` and `fieldformat` keep the table as it is (Splunk: `fieldformat x=x."!" |
/// eval y=x+1` gives y 6); another table is not allowed.
pub(in crate::spl) proof fn check_shown_keeps(
    s: Searched,
    of: plain::Stage,
    before: Flow,
    other: Flow,
)
    requires
        other != before,
    ensures
        shown_command(s, of, false, before, before),
        !shown_command(s, of, false, before, other),
{
}

/// `index=main NOT [| … | nosuchcmd]` fails: where Splunk may fail a subsearch that stands
/// in the condition, it may fail the search.
pub(in crate::spl) proof fn check_search_stops(
    s: Searched,
    of: plain::Stage,
    search: plain::Search,
    terms: plain::Asked,
    part: plain::Asked,
    p: plain::Pipeline,
    text: String,
    before: Flow,
)
    requires
        of.does == plain::Does::Search(Some(search)),
        search.terms == Some(terms),
        terms.asks matches plain::Asks::Not(inner) && *inner == part,
        part.asks == plain::Asks::Rows(Some(p), text),
        super::super::pipeline_stops(s, p),
    ensures
        stops(s, of, true, before),
{
    reveal_with_fuel(terms_stop, 3);
}

/// An event of another source is not found: `index=main` reads `events`, not the events of
/// a data model.
pub(in crate::spl) proof fn check_search_source(
    s: Searched,
    cols: Layout,
    of: plain::Search,
    row: Record,
)
    requires
        at(row, "$source"@) != Value::Str("events"@),
    ensures
        !finds(s, cols, of, true, row),
{
}

/// `require` fails a search that has no rows (`commands.toml`; Splunk: `| where
/// false() | require` gives nothing), and not one that has.
pub(in crate::spl) proof fn check_require(s: Searched, of: plain::Stage, before: Flow)
    requires
        of.name@ == "require"@,
        of.does is Unread,
        before.rows.len() == 0,
    ensures
        stops(s, of, false, before),
        shown_only(of.name@),
{
    reveal_strlit("require");
}

// ---- More of table, fields, tail, regex and nomv
/// `table id x*` keeps the columns a pattern matches, and so the rows may have others
/// than those known; `_time` goes (Splunk: "table: a wildcard" gives id, xa and xb).
pub(in crate::spl) proof fn check_table_pattern(cols: Layout)
    requires
        !cols.closed,
    ensures
        !table_layout(cols, seq!["id"@, "x*"@]).closed,
        table_layout(cols, seq!["id"@, "x*"@]).clock is Gone,
        listed_name(seq!["id"@, "x*"@], "xa"@),
{
    reveal_strlit("id");
    reveal_strlit("x*");
    reveal_strlit("xa");
    reveal_strlit("_time");
    let names = seq!["id"@, "x*"@];
    assert(names[1] == "x*"@);
    assert(starred(names[1])) by {
        assert("x*"@[1] == '*');
    }
    assert(opentide_semantics::nodes::fits_name("x*"@, "xa"@)) by {
        reveal_with_fuel(opentide_semantics::nodes::fits_name, 4);
        assert("x*"@.skip(1) =~= seq!['*']);
        assert("xa"@.skip(1) =~= seq!['a']);
        assert(seq!['*'].skip(1) =~= Seq::<char>::empty());
        assert(seq!['a'].skip(1) =~= Seq::<char>::empty());
    }
    if listed_name(names, "_time"@) {
        let i = choose|i: int|
            0 <= i < names.len() && opentide_semantics::nodes::fits_name(
                #[trigger] names[i],
                "_time"@,
            );
        reveal_with_fuel(opentide_semantics::nodes::fits_name, 2);
        assert(names[0] == "id"@);
    }
}

/// `fields - _indextime` takes `_indextime` away ("fields: a removed _indextime is
/// gone"), and `fields - u` keeps `index` (Splunk: "internal: fields - u").
pub(in crate::spl) proof fn check_fields_minus(cols: Layout)
    ensures
        !fields_layout(cols, true, seq!["_indextime"@]).arrival,
        fields_keeps(true, seq!["u"@], "index"@),
        !fields_keeps(true, seq!["u"@], "u"@),
{
    reveal_strlit("_indextime");
    reveal_strlit("u");
    reveal_strlit("index");
    assert(seq!["_indextime"@][0] == "_indextime"@);
    assert(seq!["u"@][0] == "u"@);
    assert(opentide_semantics::nodes::fits_name("_indextime"@, "_indextime"@)) by {
        reveal_with_fuel(opentide_semantics::nodes::fits_name, 11);
    }
    assert(opentide_semantics::nodes::fits_name("u"@, "u"@)) by {
        reveal_with_fuel(opentide_semantics::nodes::fits_name, 2);
        assert("u"@.skip(1) =~= Seq::<char>::empty());
    }
    if listed_name(seq!["u"@], "index"@) {
        assert(!opentide_semantics::nodes::fits_name("u"@, "index"@)) by {
            reveal_with_fuel(opentide_semantics::nodes::fits_name, 2);
        }
    }
}

/// `regex l="d"` of a field of ab, cd tests `ab\ncd` (Splunk: it is kept, and `b$`
/// drops it).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(in crate::spl) proof fn check_regex_joined()
    ensures
        tested_text(Value::List(seq![Value::Str(seq!['a', 'b']), Value::Str(seq!['c', 'd'])]))
            == Some(seq!['a', 'b', '\n', 'c', 'd']),
{
    hide(texts_held);
    let (x, y) = (seq!['a', 'b'], seq!['c', 'd']);
    let v = Value::List(seq![Value::Str(x), Value::Str(y)]);
    lemma_texts_of_two(x, y);
    let items = texts_held(v);
    assert(items[0] == Some(x) && items[1] == Some(y));
    assert(!exists|i: int| 0 <= i < items.len() && (#[trigger] items[i]) is None);
    assert(items.map_values(|t: Option<Text>| t->0) =~= seq![x, y]);
    reveal_with_fuel(opentide_semantics::text::joined, 2);
    assert(seq![x, y].drop_last() =~= seq![x]);
    assert(x + seq!['\n'] + y =~= seq!['a', 'b', '\n', 'c', 'd']);
}

/// `nomv a` of a list x, y that `split` made gives `x\ny` (Splunk: "nomv: of a split").
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn check_nomv_eval_list(row: Record)
    requires
        at(row, "a"@) == Value::List(seq![Value::Str(seq!['x']), Value::Str(seq!['y'])]),
    ensures
        nomv_row("a"@, row) == put(row, "a"@, Value::Str(seq!['x', '\n', 'y'])),
{
    reveal_strlit("a");
    let v = Value::List(seq![Value::Str(seq!['x']), Value::Str(seq!['y'])]);
    assert(one(v) == v);
    let texts = texts_held(v).map_values(
        |t: Option<Text>|
            match t {
                Some(t) => t,
                None => Seq::empty(),
            },
    );
    assert(texts =~= seq![seq!['x'], seq!['y']]);
    reveal_with_fuel(opentide_semantics::text::joined, 2);
    assert(seq![seq!['x'], seq!['y']].drop_last() =~= seq![seq!['x']]);
    assert(seq!['x'] + seq!['\n'] + seq!['y'] =~= seq!['x', '\n', 'y']);
}

/// `nomv a` of one value keeps it (Splunk: of 5, the number 5).
pub(in crate::spl) proof fn check_nomv_one(row: Record)
    requires
        at(row, "a"@) == Value::Int(5),
    ensures
        nomv_row("a"@, row) == row,
{
}

/// `nomv` of a list that `makemv` made is a box: Splunk puts the delimiter of `makemv`
/// between its values (`x,y`), which no layout says.
pub(in crate::spl) proof fn check_nomv_makemv_box(
    s: Searched,
    of: plain::Stage,
    name: String,
    before: Flow,
    after: Flow,
)
    requires
        before.cols.known.contains_key(name@),
        before.cols.known[name@].list,
        !before.cols.known[name@].evaluated,
        !before.cols.elements.contains_key(name@),
        !(name@ == "_time"@ && before.cols.clock is Own),
        !is_arrival(before.cols, name@),
    ensures
        nomv_command(s, of, Some(name), false, before, after),
{
    reveal_strlit("_time");
    reveal_strlit("_indextime");
}

/// `erex` may fail the search, as a box may.
pub(in crate::spl) proof fn check_erex_stops(
    s: Searched,
    of: plain::Stage,
    p: Option<String>,
    before: Flow,
)
    requires
        of.does == plain::Does::Rex(p),
        of.name@ == "erex"@,
    ensures
        stops(s, of, false, before),
{
    reveal_strlit("erex");
    reveal_strlit("rex");
    assert forall|after: Flow| #[trigger]
        super::super::a_table(after) implies super::super::command(s, of, false, before, after) by {
        assert(!is_box(of));
        assert(of.name@ != "rex"@);
    }
}

/// `erex` gives any columns: with x and without it are both allowed.
pub(in crate::spl) proof fn check_erex_any(
    s: Searched,
    of: plain::Stage,
    p: Option<String>,
    before: Flow,
    one_way: Flow,
    other_way: Flow,
)
    ensures
        erex_command(s, of, p, false, before, one_way),
        erex_command(s, of, p, false, before, other_way),
{
}

/// `spath` may fail the search, as a box may.
pub(in crate::spl) proof fn check_spath_stops(
    s: Searched,
    of: plain::Stage,
    p: Option<String>,
    before: Flow,
)
    requires
        of.does == plain::Does::Spath(p),
    ensures
        stops(s, of, false, before),
{
    assert forall|after: Flow| #[trigger]
        super::super::a_table(after) implies super::super::command(s, of, false, before, after) by {
        assert(!is_box(of));
    }
}

/// `spath` gives any columns: with a and without it are both allowed.
pub(in crate::spl) proof fn check_spath_any(
    s: Searched,
    of: plain::Stage,
    p: Option<String>,
    before: Flow,
    one_way: Flow,
    other_way: Flow,
)
    ensures
        spath_command(s, of, p, false, before, one_way),
        spath_command(s, of, p, false, before, other_way),
{
}

/// `noop` is no box: nothing but its name is read, and the table stays.
pub(in crate::spl) proof fn check_noop_said(of: plain::Stage)
    requires
        of.name@ == "noop"@,
        of.does is Unread,
    ensures
        !is_box(of),
        shown_only(of.name@),
{
    reveal_strlit("noop");
    reveal_strlit("reverse");
}

// ---- The window of a search
/// What a step of an offset comes to is the same on every row of a search.
proof fn lemma_moved_any_row(a: On, b: On, at: int, by: Unit, many: int)
    requires
        a.zone == b.zone,
        a.env == b.env,
    ensures
        moved(a, at, by, many) == moved(b, at, by, many),
{
    assert(zone_of(a) == zone_of(b));
    if by is Days {
        let to = at + many * by->Days_0 * 86400 * nanos();
        assert forall|x: int| #[trigger] ahead_at(a, x) == ahead_at(b, x) by {}
        assert forall|x: int| #[trigger] ahead_at(b, x) == ahead_at(a, x) by {}
        assert(steady(a, at, to) == steady(b, at, to));
    }
}

/// And so is what a whole offset comes to.
proof fn lemma_relative_any_row(a: On, b: On, t: Text, at: int)
    requires
        a.zone == b.zone,
        a.env == b.env,
    ensures
        relative(a, t, at) == relative(b, t, at),
    decreases t.len(),
{
    hide(moved);
    hide(snapped);
    hide(unit);
    assert(zone_of(a) == zone_of(b));
    if t.len() > 0 && (t[0] == '+' || t[0] == '-') {
        let body = t.skip(1);
        let digits = leading(body) as int;
        let many: int = if digits == 0 {
            1
        } else {
            digits_value(body.take(digits)) as int
        };
        let length = letters_run(body.skip(digits)) as int;
        let rest = body.skip(digits + length);
        let sign: int = if t[0] == '-' {
            -1
        } else {
            1
        };
        let named = unit(body.skip(digits).take(length));
        if named is Some {
            let by = named->0;
            let amount = if by == Unit::Fixed(nanos()) {
                wrapped(many as nat)
            } else {
                Some(many)
            };
            if amount is Some {
                lemma_moved_any_row(a, b, at, by, sign * amount->0);
                let next = moved(a, at, by, sign * amount->0);
                if next is Some && rest.len() < t.len() {
                    lemma_relative_any_row(a, b, rest, next->0);
                }
            }
        }
    } else if t.len() > 0 && t[0] == '@' {
        let body = t.skip(1);
        let length = letters_run(body) as int;
        let rest = body.skip(length);
        let next = snapped(zone_of(a), at, body.take(length));
        if next is Some && rest.len() < t.len() {
            lemma_relative_any_row(a, b, rest, next->0);
        }
    }
}

/// Whether Splunk refuses the window of a search does not depend on the row it is asked
/// of, so [`window_refused`] may ask it of none.
pub(in crate::spl) proof fn check_window_any_row(
    s: Searched,
    of: plain::Search,
    last: bool,
    cols: Layout,
    row: Record,
)
    ensures
        window_refused(s, of, last) == window_fails(on_row(s, cols, row), of, last),
{
    hide(relative);
    hide(window_setters);
    let (a, b) = (on_row(s, of_events(), Seq::empty()), on_row(s, cols, row));
    assert forall|t: Text, at: int| #[trigger] relative(a, t, at) == relative(b, t, at) by {
        lemma_relative_any_row(a, b, t, at);
    }
    assert forall|t: Text| #[trigger] written_at(a, t) == written_at(b, t) by {}
    assert forall|t: Text| #[trigger] refused_time(a, t) == refused_time(b, t) by {}
    assert(window_from(a, of, last) == window_from(b, of, last));
    assert(window_to(a, of, last) == window_to(b, of, last));
}

/// `earliest=-1h latest=-2h | stats count`: Splunk fails a search with such a window, so it
/// finds no event, may stop there, and gives no row at all: not the one row of a count of 0
/// either, nor any other.
pub(in crate::spl) proof fn check_window_refused(
    s: Searched,
    of: plain::Pipeline,
    search: plain::Search,
    cols: Layout,
    row: Record,
    before: Flow,
    none: Flow,
    one_row: Flow,
)
    requires
        of.stages@.len() > 0,
        of.stages@[0].does == plain::Does::Search(Some(search)),
        window_refused(s, search, false),
        none.rows.len() == 0,
        one_row.rows.len() == 1,
    ensures
        !finds(s, cols, search, true, row),
        stops(s, of.stages@[0], true, before),
        super::super::whole_search(s, of, none),
        !super::super::whole_search(s, of, one_row),
{
    hide(window_fails);
    check_window_any_row(s, search, false, cols, row);
}

/// A search whose window Splunk takes gives what its pipeline gives.
pub(in crate::spl) proof fn check_window_taken(
    s: Searched,
    of: plain::Pipeline,
    search: plain::Search,
    after: Flow,
)
    requires
        of.stages@.len() > 0,
        of.stages@[0].does == plain::Does::Search(Some(search)),
        !window_refused(s, search, false),
    ensures
        super::super::whole_search(s, of, after) == super::super::pipeline(s, of, after),
{
}

/// `index=main` over a run of `[10, 20)`: an event of time 10 is found and one of 20 is not;
/// over a run that holds both its ends, both are; without an end, 20 is.
pub(in crate::spl) proof fn check_search_in_run(
    s: Searched,
    cols: Layout,
    of: plain::Search,
    row: Record,
    t: int,
)
    requires
        of.times@.len() == 0,
        of.terms is None,
        at(row, "$source"@) == Value::Str("events"@),
        field(on_row(s, cols, row), "_time"@) == Value::Time(t),
        s.run.start == Some(10int),
    ensures
        t == 10 && s.run.end == Some(20int) && s.run.edges is RightOpen ==> finds(
            s,
            cols,
            of,
            true,
            row,
        ),
        t == 20 && s.run.end == Some(20int) && s.run.edges is RightOpen ==> !finds(
            s,
            cols,
            of,
            true,
            row,
        ),
        t == 20 && s.run.end == Some(20int) && s.run.edges is Closed ==> finds(
            s,
            cols,
            of,
            true,
            row,
        ),
        t == 20 && s.run.end is None ==> finds(s, cols, of, true, row),
        t == 9 ==> !finds(s, cols, of, true, row),
{
}

} // verus!

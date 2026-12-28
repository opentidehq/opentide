//! The rows of a whole file are rows of things that happened.
//!
//! What a correlation finds is only said for rows that have events behind them and times. A
//! correlation may name another one, so this has to hold for the rows that a correlation gives too.
//! It does: where every event in the data has a time, every rule of the file gives rows that have
//! theirs. So what a file says of a correlation asks nothing of the rows, only of the events.
//!
//! Not covered: aggregations of Sigma 1, correlations without a meaning, and correlations that are
//! named in a circle or by a chain of more than 16 rules.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{
    Crumb, Env, Event, Fate, Scope, Site, Stop, Table, Tuple, behind, each,
};
use opentide_semantics::equation::{ref_is, source_is, union_is};
use opentide_semantics::function::extreme;
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::keys::{first_in, last_in};
use opentide_semantics::lineage::each_same;
use opentide_semantics::meaning::{World, reached, table, tables, time_or_missing};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{event_row, source, stored};
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, with};
use opentide_semantics::words::Edges;
use opentide_sigma::rule::{Correlation, Detection, Document, Filter, What};
use vstd::prelude::*;

use super::book::{
    Named, are_lowered, correlation_at, deep, filters_among, find_from, is_a_question, is_lowered,
    is_of, is_path, names, reads_all, rules_of, stand_for, stands_for,
};
use super::correlated::{
    Hit, Rules, are_read, counted_for, has_meaning, inner, is_part, looks_near, occurs, once,
    same_hits, some_of, span, when,
};
use super::correlation::says::{
    Cut, all_happened, are_cut, are_tables, correlates, cut_hits, cut_rows, happened, has_found,
    has_table, hit_of, hits_of, is_counted, is_counted_in, is_cut, is_found, is_found_in,
    is_near_each_other, one_stops, rows_of, seen, times_of,
};
use super::detection;
use super::meaning::filters_for;
use crate::told::applied::lemma_event_row_in_order;
use crate::told::exact::{May, comes_to, heard, lemma_filter_comes, sifted};
use crate::told::lemma_each;
use crate::told::windowed::{input_at, lemma_union_rows};
use crate::words::{Clock, Dialect};

verus! {

// ---- what is asked of the data and of the file ----
/// Whether a value is a time, with room for a time frame of `s` before it.
pub(super) open spec fn timed(v: Value, s: int) -> bool {
    v matches Value::Time(t) && i64::MIN + s <= t <= i64::MAX
}

/// Whether every event in the data has such a time, and its field names in order.
pub(super) open spec fn events_happened(w: World, s: int) -> bool {
    forall|i: int|
        0 <= i < w.run.events.len() ==> {
            &&& in_order((#[trigger] w.run.events[i]).fields)
            &&& i64::MIN + s <= w.run.events[i].time <= i64::MAX
        }
}

/// Whether a row has events behind it, and its first and last time in these columns.
pub(super) open spec fn has_times(t: Tuple, first: Text, last: Text, s: int) -> bool {
    &&& in_order(t.row)
    &&& t.behind != Set::<Text>::empty()
    &&& timed(seen(t.row, first), s)
    &&& timed(seen(t.row, last), s)
}

/// Whether every row of a table has.
pub(super) open spec fn all_timed(rows: Table, first: Text, last: Text, s: int) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> has_times(#[trigger] rows[i], first, last, s)
}

/// Whether a rule is a correlation whose rows are what it finds.
pub(super) open spec fn is_summed(all: Seq<Document>, n: int) -> bool {
    all[n].action is None && correlation_at(all, n) is Some
}

/// The column with the first time of a row of the rule `n`.
pub(super) open spec fn first_column(all: Seq<Document>, n: int) -> Text {
    if is_summed(all, n) {
        "sigma::first"@
    } else {
        "$time"@
    }
}

/// The column with its last time.
pub(super) open spec fn last_column(all: Seq<Document>, n: int) -> Text {
    if is_summed(all, n) {
        "sigma::last"@
    } else {
        "$time"@
    }
}

/// Whether a table has rows of the rule `n` that happened.
pub(super) open spec fn gives_rows(all: Seq<Document>, n: int, rows: Table, s: int) -> bool {
    all_timed(rows, first_column(all, n), last_column(all, n), s)
}

/// `says::happened` with a margin that does not depend on the correlation that reads the row.
pub(super) open spec fn happened_by(
    rules: Rules,
    of: Correlation,
    n: int,
    t: Tuple,
    s: int,
) -> bool {
    let hit = hit_of(rules, of, n, t);
    &&& in_order(t.row)
    &&& t.behind != Set::<Text>::empty()
    &&& timed(hit.first, s)
    &&& timed(hit.last, s)
}

/// Whether all rows of the rules of a correlation have happened so.
pub(super) open spec fn all_happened_by(
    rules: Rules,
    of: Correlation,
    tabs: Seq<Table>,
    s: int,
) -> bool {
    forall|n: int, i: int|
        0 <= n < tabs.len() && 0 <= i < tabs[n].len() ==> happened_by(
            rules,
            of,
            n,
            #[trigger] tabs[n][i],
            s,
        )
}

/// Whether no condition of a rule has an aggregation of Sigma 1.
pub(super) open spec fn counts_nothing(of: Detection) -> bool {
    forall|i: int|
        0 <= i < of.conditions.of@.len() ==> (#[trigger] of.conditions.of@[i]).aggregation is None
}

/// The files that are covered. Every correlation has a meaning, and no detection rule counts. A
/// correlation that another one names is not a part of a collection of Sigma 1, and it is not
/// reached by a chain that has it already or is longer than 16: so no question stands for it.
pub(super) open spec fn plain(all: Seq<Document>) -> bool {
    &&& forall|n: int|
        0 <= n < all.len() && is_summed(all, n) ==> has_meaning(
            rules_of(all),
            (#[trigger] correlation_at(all, n))->0,
        )
    &&& forall|n: int|
        0 <= n < all.len() && (#[trigger] all[n]).action is None ==> (
        all[n].what matches What::Detection(of) ==> counts_nothing(of))
    &&& forall|path: Seq<int>, n: int|
        {
            &&& #[trigger] is_path(all, path)
            &&& path.len() > 0
            &&& #[trigger] names(all, path.last(), n)
            &&& correlation_at(all, n) is Some
        } ==> all[n].action is None && !path.contains(n) && path.len() <= deep()
}

/// Whether the margin is at least the time frame of every correlation.
pub(super) open spec fn covers(all: Seq<Document>, s: int) -> bool {
    forall|n: int|
        0 <= n < all.len() && is_summed(all, n) ==> (span(
            (#[trigger] correlation_at(all, n))->0,
        ) matches Some(frame) ==> frame <= s)
}

// ---- what a correlation finds happened ----
/// A row of the rules and the hit that it is: both have what is asked.
spec fn is_sound_at(rows: Table, hits: Seq<Hit>, i: int, s: int) -> bool {
    &&& in_order(rows[i].row)
    &&& rows[i].behind != Set::<Text>::empty()
    &&& timed(hits[i].first, s)
    &&& timed(hits[i].last, s)
}

/// The same of all.
spec fn are_sound(rows: Table, hits: Seq<Hit>, s: int) -> bool {
    &&& hits.len() == rows.len()
    &&& forall|i: int| 0 <= i < rows.len() ==> #[trigger] is_sound_at(rows, hits, i, s)
}

/// Two lists of rows and hits, each sound, are sound one after the other.
proof fn lemma_sound_add(a: Table, x: Seq<Hit>, b: Table, y: Seq<Hit>, s: int)
    requires
        are_sound(a, x, s),
        are_sound(b, y, s),
    ensures
        are_sound(a + b, x + y, s),
{
    assert forall|i: int| 0 <= i < (a + b).len() implies #[trigger] is_sound_at(
        a + b,
        x + y,
        i,
        s,
    ) by {
        if i < a.len() {
            assert(is_sound_at(a, x, i, s));
        } else {
            assert(is_sound_at(b, y, i - a.len(), s));
        }
    }
}

/// The rows of one rule, one for each hit that they are read as, are sound beside those.
proof fn lemma_sound_rule(
    e: Env,
    rules: Rules,
    of: Correlation,
    n: int,
    rows: Table,
    cut: Cut,
    s: int,
)
    requires
        forall|i: int| 0 <= i < rows.len() ==> happened_by(rules, of, n, #[trigger] rows[i], s),
        is_cut(e, rules, of, n, rows, cut),
    ensures
        are_sound(rows_of(rows, cut.from), cut.parts, s),
{
    let (some, hits) = (rows_of(rows, cut.from), hits_of(rules, of, n, rows));
    assert forall|j: int| 0 <= j < some.len() implies #[trigger] is_sound_at(
        some,
        cut.parts,
        j,
        s,
    ) by {
        let i = cut.from[j];
        assert(is_part(e, rules, of, hits[i], cut.parts[j]));
        assert(happened_by(rules, of, n, rows[i], s));
    }
}

/// The rows of all rules are sound beside the hits, which stand in the same order.
proof fn lemma_sound_hits(
    e: Env,
    rules: Rules,
    of: Correlation,
    tabs: Seq<Table>,
    cuts: Seq<Cut>,
    s: int,
)
    requires
        all_happened_by(rules, of, tabs, s),
        are_cut(e, rules, of, tabs, cuts),
    ensures
        are_sound(cut_rows(tabs, cuts).flatten(), cut_hits(cuts).flatten(), s),
    decreases tabs.len(),
{
    let (rows, by) = (cut_rows(tabs, cuts), cut_hits(cuts));
    if tabs.len() == 0 {
        assert(rows.flatten() =~= Seq::empty());
        assert(by.flatten() =~= Seq::empty());
    } else {
        let n = tabs.len() - 1;
        let (less, some) = (tabs.drop_last(), cuts.drop_last());
        assert(all_happened_by(rules, of, less, s)) by {
            assert forall|m: int, i: int|
                0 <= m < less.len() && 0 <= i < less[m].len() implies happened_by(
                rules,
                of,
                m,
                #[trigger] less[m][i],
                s,
            ) by {
                assert(less[m][i] == tabs[m][i]);
            }
        }
        assert forall|m: int| 0 <= m < less.len() implies is_cut(
            e,
            rules,
            of,
            m,
            less[m],
            #[trigger] some[m],
        ) by {
            assert(some[m] == cuts[m]);
        }
        lemma_sound_hits(e, rules, of, less, some, s);
        assert(is_cut(e, rules, of, n, tabs[n], cuts[n]));
        lemma_sound_rule(e, rules, of, n, tabs[n], cuts[n], s);
        assert(rows.drop_last() =~= cut_rows(less, some));
        assert(by.drop_last() =~= cut_hits(some));
        assert(rows =~= rows.drop_last().push(rows[n]));
        assert(by =~= by.drop_last().push(by[n]));
        rows.drop_last().lemma_flatten_push(rows[n]);
        by.drop_last().lemma_flatten_push(by[n]);
        lemma_sound_add(rows.drop_last().flatten(), by.drop_last().flatten(), rows[n], by[n], s);
    }
}

/// What a row has behind it, the rows together have.
proof fn lemma_behind_has(rows: Table, i: int, id: Text)
    requires
        0 <= i < rows.len(),
        rows[i].behind.contains(id),
    ensures
        behind(rows).contains(id),
    decreases rows.len(),
{
    if i < rows.len() - 1 {
        assert(rows.drop_last()[i] == rows[i]);
        lemma_behind_has(rows.drop_last(), i, id);
    }
}

/// Rows of which one has an event behind it have one.
proof fn lemma_behind_some(rows: Table, i: int)
    requires
        0 <= i < rows.len(),
        rows[i].behind != Set::<Text>::empty(),
    ensures
        behind(rows) != Set::<Text>::empty(),
{
    if !(exists|id: Text| rows[i].behind.contains(id)) {
        assert(rows[i].behind =~= Set::<Text>::empty());
    }
    let id = choose|id: Text| rows[i].behind.contains(id);
    lemma_behind_has(rows, i, id);
}

/// The earliest and the latest of some values are among them.
proof fn lemma_extreme_among(items: Seq<Value>, greatest: bool)
    requires
        items.len() > 0,
    ensures
        exists|i: int| 0 <= i < items.len() && extreme(items, greatest) == #[trigger] items[i],
    decreases items.len(),
{
    let n = items.len() - 1;
    if items.len() == 1 {
        assert(extreme(items, greatest) == items[0]);
    } else {
        let less = items.drop_last();
        lemma_extreme_among(less, greatest);
        let i = choose|i: int| 0 <= i < less.len() && extreme(less, greatest) == #[trigger] less[i];
        assert(less[i] == items[i]);
        assert(items.last() == items[n]);
    }
}

/// What a correlation that counts finds happened.
proof fn lemma_counted_happened(
    e: Env,
    rules: Rules,
    of: Correlation,
    rows: Table,
    hits: Seq<Hit>,
    out: Table,
    found: Seq<int>,
    s: int,
)
    requires
        is_counted(e, rules, of, true, rows, hits, out, found),
        are_sound(rows, hits, s),
    ensures
        all_timed(out, "sigma::first"@, "sigma::last"@, s),
{
    assert forall|k: int| 0 <= k < out.len() implies has_times(
        #[trigger] out[k],
        "sigma::first"@,
        "sigma::last"@,
        s,
    ) by {
        let i = found[k];
        assert(found.contains(i));
        assert(is_sound_at(rows, hits, i, s));
        assert(timed(when(e, hits[i]), s));
        let first = seen(out[k].row, "sigma::first"@);
        let j = choose|j: int| #[trigger]
            counted_for(e, rules, of, hits, i, j) && when(e, hits[j]) == first;
        assert(is_sound_at(rows, hits, j, s));
    }
}

/// The row of one occurrence has happened.
proof fn lemma_occurrence_happened(
    e: Env,
    rules: Rules,
    of: Correlation,
    rows: Table,
    hits: Seq<Hit>,
    at: Seq<int>,
    t: Tuple,
    s: int,
)
    requires
        occurs(e, rules, of, hits, at),
        of.rules@.len() > 0,
        are_sound(rows, hits, s),
        t.behind == behind(rows_of(rows, at)),
        in_order(t.row),
        seen(t.row, "sigma::first"@) == extreme(times_of(e, hits, at), false),
        seen(t.row, "sigma::last"@) == extreme(times_of(e, hits, at), true),
    ensures
        has_times(t, "sigma::first"@, "sigma::last"@, s),
{
    let some = rows_of(rows, at);
    let times = times_of(e, hits, at);
    assert forall|j: int| 0 <= j < times.len() implies timed(#[trigger] times[j], s) by {
        let i = at[j];
        assert(0 <= i < hits.len());
        assert(is_sound_at(rows, hits, i, s));
    }
    let i = at[0];
    assert(0 <= i < hits.len());
    assert(is_sound_at(rows, hits, i, s));
    assert(some[0] == rows[i]);
    lemma_behind_some(some, 0);
    lemma_extreme_among(times, false);
    lemma_extreme_among(times, true);
}

/// What a correlation that looks for events near each other finds happened.
proof fn lemma_near_happened(
    e: Env,
    rules: Rules,
    of: Correlation,
    rows: Table,
    hits: Seq<Hit>,
    out: Table,
    found: Seq<Seq<int>>,
    s: int,
)
    requires
        is_near_each_other(e, rules, of, true, rows, hits, out, found),
        of.rules@.len() > 0,
        are_sound(rows, hits, s),
    ensures
        all_timed(out, "sigma::first"@, "sigma::last"@, s),
{
    assert forall|k: int| 0 <= k < out.len() implies has_times(
        #[trigger] out[k],
        "sigma::first"@,
        "sigma::last"@,
        s,
    ) by {
        let at = found[k];
        assert(occurs(e, rules, of, hits, found[k]));
        lemma_occurrence_happened(e, rules, of, rows, hits, at, out[k], s);
    }
}

/// What a correlation finds in rows that are sound beside their hits happened.
proof fn lemma_found_in_happened(
    e: Env,
    rules: Rules,
    of: Correlation,
    rows: Table,
    all: Seq<Hit>,
    out: Table,
    s: int,
)
    requires
        is_found_in(e, rules, of, true, rows, all, out),
        of.rules@.len() > 0,
        are_sound(rows, all, s),
    ensures
        all_timed(out, "sigma::first"@, "sigma::last"@, s),
{
    if looks_near(of) {
        let found = choose|found: Seq<Seq<int>>| #[trigger]
            is_near_each_other(e, rules, of, true, rows, all, out, found);
        lemma_near_happened(e, rules, of, rows, all, out, found, s);
    } else {
        let left = choose|left: Seq<int>| #[trigger]
            are_read(once(e, of), all.len(), same_hits(e, rules, of, all), left) && is_counted_in(
                e,
                rules,
                of,
                true,
                rows_of(rows, left),
                some_of(all, left),
                out,
            );
        let (some, theirs) = (rows_of(rows, left), some_of(all, left));
        assert forall|k: int| 0 <= k < some.len() implies #[trigger] is_sound_at(
            some,
            theirs,
            k,
            s,
        ) by {
            assert(is_sound_at(rows, all, left[k], s));
        }
        let found = choose|found: Seq<int>| #[trigger]
            is_counted(e, rules, of, true, some, theirs, out, found);
        lemma_counted_happened(e, rules, of, some, theirs, out, found, s);
    }
}

/// What a correlation finds that another one names, in rows that happened, happened: the other
/// one reads its times from `sigma::first` and `sigma::last`.
pub(super) proof fn lemma_found_happened(
    e: Env,
    rules: Rules,
    of: Correlation,
    tabs: Seq<Table>,
    out: Table,
    s: int,
)
    requires
        is_found(e, rules, of, true, tabs, out),
        of.rules@.len() > 0,
        all_happened_by(rules, of, tabs, s),
    ensures
        all_timed(out, "sigma::first"@, "sigma::last"@, s),
{
    let cuts = choose|cuts: Seq<Cut>| #[trigger]
        are_cut(e, rules, of, tabs, cuts) && is_found_in(
            e,
            rules,
            of,
            true,
            cut_rows(tabs, cuts).flatten(),
            cut_hits(cuts).flatten(),
            out,
        );
    lemma_sound_hits(e, rules, of, tabs, cuts, s);
    lemma_found_in_happened(
        e,
        rules,
        of,
        cut_rows(tabs, cuts).flatten(),
        cut_hits(cuts).flatten(),
        out,
        s,
    );
}

// ---- rows of events ----
/// The row that a source gives of an event.
spec fn row_of(v: Event) -> Tuple {
    Tuple { row: event_row(v), behind: Set::empty().insert(v.id) }
}

/// The row of an event has its time.
proof fn lemma_event_time(v: Event)
    ensures
        seen(event_row(v), "$time"@) == Value::Time(v.time),
{
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$source");
    let name = "$time"@;
    assert(name.len() != "$arrived"@.len() && name.len() != "$id"@.len() && name.len()
        != "$source"@.len());
    let time = with(stored(v.fields), "$time"@, Value::Time(v.time));
    let arrived = with(time, "$arrived"@, Value::Time(v.arrived));
    let id = with(arrived, "$id"@, Value::Str(v.id));
    lemma_with(stored(v.fields), "$time"@, Value::Time(v.time), name);
    lemma_with(time, "$arrived"@, Value::Time(v.arrived), name);
    lemma_with(arrived, "$id"@, Value::Str(v.id), name);
    lemma_with(id, "$source"@, Value::Str(v.source), name);
    reveal(column);
}

/// The row of an event that happened has happened.
proof fn lemma_event_happened(v: Event, s: int)
    requires
        in_order(v.fields),
        i64::MIN + s <= v.time <= i64::MAX,
    ensures
        has_times(row_of(v), "$time"@, "$time"@, s),
{
    lemma_event_time(v);
    lemma_event_row_in_order(v);
    assert(row_of(v).behind.contains(v.id));
}

/// Each row of a source is that of one of the events.
proof fn lemma_source_row(
    events: Seq<Event>,
    names: Seq<Text>,
    from: Value,
    to: Value,
    edges: Edges,
    i: int,
)
    requires
        0 <= i < source(events, names, Clock::Time, from, to, edges).len(),
    ensures
        exists|q: int|
            0 <= q < events.len() && source(events, names, Clock::Time, from, to, edges)[i]
                == row_of(#[trigger] events[q]),
{
    let clock = Clock::Time;
    let out = source(events, names, clock, from, to, edges);
    let read = |v: Event|
        {
            let at = if clock is Time {
                v.time
            } else {
                v.arrived
            };
            &&& opentide_semantics::nodes::named(names, v.source)
            &&& match one(from) {
                Value::Time(t) => t < at || (t == at && first_in(edges)),
                _ => true,
            }
            &&& match one(to) {
                Value::Time(t) => at < t || (t == at && last_in(edges)),
                _ => true,
            }
        };
    let those = events.filter(read);
    assert(out == those.map_values(|v: Event| row_of(v)));
    assert(those.contains(those[i]));
    events.lemma_filter_contains_rev(read, those[i]);
    let q = choose|q: int| 0 <= q < events.len() && events[q] == those[i];
    assert(out[i] == row_of(events[q]));
}

/// A source that reads by `$time` in the run's window gives rows that happened.
proof fn lemma_source_rows(w: World, p: means::Plan, at: Scope, s: int)
    requires
        events_happened(w, s),
        p matches means::Plan::Source { clock, window, .. } && clock == means::Choice::Set(
            Clock::Time,
        ) && window is Run,
    ensures
        table(w, p, at) matches Ok(rows) && all_timed(rows, "$time"@, "$time"@, s),
{
    source_is(w, p, at);
    reveal(reached);
    if let means::Plan::Source { names, clock, window } = p {
        let (from, to) = (time_or_missing(w.run.start), time_or_missing(w.run.end));
        let time = Clock::Time;
        let rows = source(w.run.events, names, time, from, to, w.run.edges);
        assert(table(w, p, at) == Ok::<Table, Stop>(rows));
        assert forall|i: int| 0 <= i < rows.len() implies has_times(
            #[trigger] rows[i],
            "$time"@,
            "$time"@,
            s,
        ) by {
            lemma_source_row(w.run.events, names, from, to, w.run.edges, i);
            let q = choose|q: int|
                0 <= q < w.run.events.len() && rows[i] == row_of(#[trigger] w.run.events[q]);
            lemma_event_happened(w.run.events[q], s);
        }
    }
}

/// What a filter leaves of rows that happened happened.
proof fn lemma_sifted_timed(rows: Table, said: Seq<Fate<Truth>>, first: Text, last: Text, s: int)
    requires
        all_timed(rows, first, last, s),
    ensures
        sifted(rows, said) matches Ok(out) ==> all_timed(out, first, last, s),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let less = rows.drop_last();
        assert(all_timed(less, first, last, s)) by {
            assert forall|i: int| 0 <= i < less.len() implies has_times(
                #[trigger] less[i],
                first,
                last,
                s,
            ) by {
                assert(less[i] == rows[i]);
            }
        }
        lemma_sifted_timed(less, said.drop_last(), first, last, s);
        assert(rows.last() == rows[rows.len() - 1]);
    }
}

/// Any outcome at all.
spec fn any_outcome() -> May {
    |f: Fate<Truth>| true
}

/// A filter over a source by `$time` gives rows that happened, whatever its predicate.
proof fn lemma_filtered_source(w: World, p: means::Plan, at: Scope, s: int)
    requires
        events_happened(w, s),
        p matches means::Plan::Filter { input, .. } && (*input matches means::Plan::Source {
            clock,
            window,
            ..
        } && clock == means::Choice::Set(Clock::Time) && window is Run),
    ensures
        table(w, p, at) matches Ok(rows) ==> all_timed(rows, "$time"@, "$time"@, s),
{
    if let means::Plan::Filter { input, condition } = p {
        let may = |row: Record| any_outcome();
        assert forall|here: Scope| #[trigger] comes_to(w, condition, here, may(here.row)) by {
            reveal(comes_to);
        }
        lemma_filter_comes(w, p, at, may);
        lemma_source_rows(w, *input, at.part(0), s);
        let rows = table(w, *input, at.part(0))->Ok_0;
        let said = heard(w, condition, at.part(9), rows);
        lemma_sifted_timed(rows, said, "$time"@, "$time"@, s);
    }
}

/// What a question to the product finds happened.
proof fn lemma_question_rows(w: World, p: means::Plan, at: Scope, s: int)
    requires
        events_happened(w, s),
        is_a_question(p),
    ensures
        table(w, p, at) matches Ok(rows) ==> all_timed(rows, "$time"@, "$time"@, s),
{
    lemma_filtered_source(w, p, at, s);
}

/// What a condition of a rule finds happened, where it does not count.
proof fn lemma_condition_rows(
    w: World,
    p: means::Plan,
    at: Scope,
    dialect: Dialect,
    of: Detection,
    filters: Seq<Filter>,
    i: int,
    s: int,
)
    requires
        events_happened(w, s),
        counts_nothing(of),
        detection::is_found(p, dialect, of, filters, i),
        0 <= i,
    ensures
        table(w, p, at) matches Ok(rows) ==> all_timed(rows, "$time"@, "$time"@, s),
{
    if i < of.conditions.of@.len() {
        assert(of.conditions.of@[i].aggregation is None);
    }
    assert(detection::sifts(p, dialect, of, filters, i));
    lemma_filtered_source(w, p, at, s);
}

/// Tables of rows that happened, one after the other, have rows that happened.
proof fn lemma_flatten_timed(of: Seq<Table>, first: Text, last: Text, s: int)
    requires
        forall|n: int| 0 <= n < of.len() ==> all_timed(#[trigger] of[n], first, last, s),
    ensures
        all_timed(of.flatten(), first, last, s),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(of.flatten() =~= Seq::empty());
    } else {
        let less = of.drop_last();
        assert forall|n: int| 0 <= n < less.len() implies all_timed(
            #[trigger] less[n],
            first,
            last,
            s,
        ) by {
            assert(less[n] == of[n]);
        }
        lemma_flatten_timed(less, first, last, s);
        assert(of =~= less.push(of.last()));
        less.lemma_flatten_push(of.last());
        assert(of.last() == of[of.len() - 1]);
        let (a, b) = (less.flatten(), of.last());
        assert forall|i: int| 0 <= i < (a + b).len() implies has_times(
            #[trigger] (a + b)[i],
            first,
            last,
            s,
        ) by {
            if i < a.len() {
                assert((a + b)[i] == a[i]);
            } else {
                assert((a + b)[i] == b[i - a.len()]);
            }
        }
    }
}

/// The tables of the inputs of a union, where none of them stops.
proof fn lemma_inputs_tables(w: World, inputs: Seq<means::Plan>, at: Scope) -> (of: Seq<Table>)
    requires
        tables(w, inputs, at) is Ok,
    ensures
        of.len() == inputs.len(),
        forall|i: int|
            0 <= i < inputs.len() ==> #[trigger] table(w, inputs[i], at.part(i as nat)) == Ok::<
                Table,
                Stop,
            >(of[i]),
{
    reveal(tables);
    let f = |i: int|
        if 0 <= i < inputs.len() {
            table(w, inputs[i], at.part(i as nat))
        } else {
            Ok(Seq::empty())
        };
    lemma_each(inputs.len(), f);
    broadcast use each_same;

    let of = each(inputs.len(), f)->Ok_0;
    assert forall|i: int| 0 <= i < inputs.len() implies #[trigger] table(
        w,
        inputs[i],
        at.part(i as nat),
    ) == Ok::<Table, Stop>(of[i]) by {
        assert(f(i) == Ok::<Table, Stop>(of[i]));
    }
    of
}

/// A union without a tag gives rows that happened where each of its inputs does.
proof fn lemma_union_timed(w: World, p: means::Plan, at: Scope, first: Text, last: Text, s: int)
    requires
        p matches means::Plan::Union { inputs, tag } && tag is None && forall|i: int|
            0 <= i < inputs.len() ==> (#[trigger] table(w, inputs[i], at.part(i as nat)) matches Ok(
                rows,
            ) ==> all_timed(rows, first, last, s)),
    ensures
        table(w, p, at) matches Ok(rows) ==> all_timed(rows, first, last, s),
{
    union_is(w, p, at);
    if let means::Plan::Union { inputs, tag } = p {
        if tables(w, inputs, at) is Ok {
            let of = lemma_inputs_tables(w, inputs, at);
            assert forall|i: int| 0 <= i < inputs.len() implies #[trigger] table(
                w,
                inputs[i],
                input_at(at, i as nat),
            ) == Ok::<Table, Stop>(of[i]) by {
                assert(table(w, inputs[i], at.part(i as nat)) == Ok::<Table, Stop>(of[i]));
            }
            lemma_union_rows(w, p, at, of);
            assert forall|n: int| 0 <= n < of.len() implies all_timed(
                #[trigger] of[n],
                first,
                last,
                s,
            ) by {
                assert(table(w, inputs[n], at.part(n as nat)) == Ok::<Table, Stop>(of[n]));
            }
            lemma_flatten_timed(of, first, last, s);
        }
    }
}

/// What a detection rule finds happened.
proof fn lemma_rule_rows(
    w: World,
    p: means::Plan,
    at: Scope,
    dialect: Dialect,
    document: Document,
    of: Detection,
    filters: Seq<Filter>,
    s: int,
)
    requires
        events_happened(w, s),
        counts_nothing(of),
        detection::is_rule(p, dialect, document, of, filters),
    ensures
        table(w, p, at) matches Ok(rows) ==> all_timed(rows, "$time"@, "$time"@, s),
{
    let some = filters_for(filters, document, of.logsource);
    let many = detection::asks_many(of);
    if many == 1 {
        assert(detection::is_found(p, dialect, of, some, 0));
        lemma_condition_rows(w, p, at, dialect, of, some, 0, s);
    } else {
        if let means::Plan::Union { inputs, tag } = p {
            let found = |i: int, one: means::Plan| detection::is_found(one, dialect, of, some, i);
            assert forall|i: int| 0 <= i < inputs.len() implies (#[trigger] table(
                w,
                inputs[i],
                at.part(i as nat),
            ) matches Ok(rows) ==> all_timed(rows, "$time"@, "$time"@, s)) by {
                assert(found(i, inputs[i]));
                lemma_condition_rows(w, inputs[i], at.part(i as nat), dialect, of, some, i, s);
            }
            lemma_union_timed(w, p, at, "$time"@, "$time"@, s);
        }
    }
}

// ---- the file, rule by rule ----
/// A chain of names goes to a correlation only where that one is not in it yet, so the plan that
/// stands for a rule of a correlation gives rows of it that happened.
proof fn lemma_step_rows(
    w: World,
    dialect: Dialect,
    all: Seq<Document>,
    named: Named,
    k: int,
    path: Seq<int>,
    n: int,
    of: Correlation,
    m: int,
    q: means::Plan,
    at: Scope,
    s: int,
)
    requires
        plain(all),
        covers(all, s),
        events_happened(w, s),
        are_lowered(all, dialect, named, w.module.plans),
        0 <= k <= named.len(),
        is_path(all, path),
        path.len() > 0,
        path.last() == n,
        all[n].action is None,
        correlation_at(all, n) == Some(of),
        0 <= m < of.rules@.len(),
        stands_for(all, named.take(k), path, of.rules@[m].text@, q),
    ensures
        table(w, q, at) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> happened_by(rules_of(all), of, m, #[trigger] rows[i], s),
    decreases k, 0nat,
{
    let rules = rules_of(all);
    let word = of.rules@[m].text@;
    assert((rules.find)(word) == find_from(all, word, 0));
    match find_from(all, word, 0) {
        None => {
            assert(inner(rules, of, m) is None);
            lemma_question_rows(w, q, at, s);
            if let Ok(rows) = table(w, q, at) {
                assert forall|i: int| 0 <= i < rows.len() implies happened_by(
                    rules,
                    of,
                    m,
                    #[trigger] rows[i],
                    s,
                ) by {
                    assert(has_times(rows[i], "$time"@, "$time"@, s));
                }
            }
        },
        Some(t) => {
            assert((rules.correlation)(t) == correlation_at(all, t));
            assert(inner(rules, of, m) == correlation_at(all, t));
            assert(names(all, n, t));
            assert(correlation_at(all, t) is Some ==> all[t].action is None && !path.contains(t)
                && path.len() <= deep()) by {
                assert(names(all, path.last(), t));
            }
            let before = named.take(k);
            if exists|j: int|
                0 <= j < before.len() && (#[trigger] before[j]).1 == t && q == (means::Plan::Ref {
                    plan: before[j].0,
                }) {
                let j = choose|j: int|
                    0 <= j < before.len() && (#[trigger] before[j]).1 == t && q == (
                    means::Plan::Ref { plan: before[j].0 });
                assert(before[j] == named[j]);
                lemma_ref_rows(w, dialect, all, named, j, q, at, s);
            } else {
                // The rule is on the path or too deep, so in these files it is no correlation,
                // and no question for the rows of one stands for it.
                assert(correlation_at(all, t) is None);
                assert(is_a_question(q));
                lemma_question_rows(w, q, at, s);
            }
            if let Ok(rows) = table(w, q, at) {
                assert(gives_rows(all, t, rows, s));
                assert forall|i: int| 0 <= i < rows.len() implies happened_by(
                    rules,
                    of,
                    m,
                    #[trigger] rows[i],
                    s,
                ) by {
                    assert(has_times(rows[i], first_column(all, t), last_column(all, t), s));
                }
            }
        },
    }
}

/// A reference to the plan with a name gives the rows of its rule.
proof fn lemma_ref_rows(
    w: World,
    dialect: Dialect,
    all: Seq<Document>,
    named: Named,
    j: int,
    q: means::Plan,
    at: Scope,
    s: int,
)
    requires
        plain(all),
        covers(all, s),
        events_happened(w, s),
        are_lowered(all, dialect, named, w.module.plans),
        0 <= j < named.len(),
        q == (means::Plan::Ref { plan: named[j].0 }),
    ensures
        table(w, q, at) matches Ok(rows) ==> gives_rows(all, named[j].1, rows, s),
    decreases j, 4nat,
{
    ref_is(w, q, at);
    let name = named[j].0;
    assert(w.module.plans.contains_key(name));
    if w.left > 0 {
        let deeper = w.deeper();
        assert(deeper.module == w.module && deeper.run == w.run);
        let below = if w.module.once.contains(name) {
            Scope::empty(Site { run: at.site.run, way: seq![Crumb::Plan(name)] })
        } else {
            Scope { site: at.site.at(Crumb::Plan(name)), ..at }
        };
        lemma_named_rows(deeper, dialect, all, named, j, below, s);
    }
}

/// What a correlation finds in the plans of its rules, with nothing asked of their rows: they all
/// happened.
proof fn lemma_correlation_rows(
    w: World,
    dialect: Dialect,
    all: Seq<Document>,
    named: Named,
    k: int,
    path: Seq<int>,
    n: int,
    of: Correlation,
    is_inner: bool,
    qs: Seq<means::Plan>,
    p: means::Plan,
    at: Scope,
    s: int,
)
    requires
        plain(all),
        covers(all, s),
        events_happened(w, s),
        are_lowered(all, dialect, named, w.module.plans),
        0 <= k <= named.len(),
        is_path(all, path),
        path.len() > 0,
        path.last() == n,
        all[n].action is None,
        correlation_at(all, n) == Some(of),
        span(of) matches Some(frame) && frame <= s,
        stand_for(all, named.take(k), path, of, qs),
        correlates(rules_of(all), of, is_inner, qs, p),
    ensures
        match table(w, p, at) {
            Err(stop) => one_stops(w, qs, stop),
            Ok(out) => exists|tabs: Seq<Table>| #[trigger]
                are_tables(w, qs, tabs) && is_found(w.env, rules_of(all), of, is_inner, tabs, out)
                    && all_happened_by(rules_of(all), of, tabs, s),
        },
    decreases k, 1nat,
{
    let rules = rules_of(all);
    assert forall|tabs: Seq<Table>| #[trigger] are_tables(w, qs, tabs) implies all_happened_by(
        rules,
        of,
        tabs,
        s,
    ) && all_happened(rules, of, tabs) by {
        assert forall|m: int, i: int| 0 <= m < tabs.len() && 0 <= i < tabs[m].len() implies {
            &&& happened_by(rules, of, m, #[trigger] tabs[m][i], s)
            &&& happened(rules, of, m, tabs[m][i])
        } by {
            assert(has_table(w, qs[m], tabs[m]));
            let below = choose|below: Scope| #[trigger]
                table(w, qs[m], below) == Ok::<Table, Stop>(tabs[m]);
            assert(stands_for(all, named.take(k), path, of.rules@[m].text@, qs[m]));
            lemma_step_rows(w, dialect, all, named, k, path, n, of, m, qs[m], below, s);
            assert(table(w, qs[m], below)->Ok_0 == tabs[m]);
            assert(happened_by(rules, of, m, tabs[m][i], s));
        }
    }
    assert(has_found(rules, of, is_inner, w, qs, table(w, p, at)));
}

/// What the plan of a rule finds happened.
proof fn lemma_lowered_rows(
    w: World,
    dialect: Dialect,
    all: Seq<Document>,
    named: Named,
    k: int,
    path: Seq<int>,
    n: int,
    is_inner: bool,
    p: means::Plan,
    at: Scope,
    s: int,
)
    requires
        plain(all),
        covers(all, s),
        events_happened(w, s),
        are_lowered(all, dialect, named, w.module.plans),
        0 <= k <= named.len(),
        is_lowered(all, dialect, named.take(k), path, n, is_inner, p),
        is_inner || !is_summed(all, n),
    ensures
        table(w, p, at) matches Ok(rows) ==> gives_rows(all, n, rows, s),
    decreases k, 2nat,
{
    assert(path[path.len() - 1] == n);
    if all[n].action is Some {
        lemma_question_rows(w, p, at, s);
    } else {
        match all[n].what {
            What::Detection(of) => {
                let filters = filters_among(all);
                lemma_rule_rows(w, p, at, dialect, all[n], of, filters, s);
            },
            What::Correlation(of) => {
                assert(correlation_at(all, n) == Some(of));
                let rules = rules_of(all);
                assert(has_meaning(rules, of));
                let before = named.take(k);
                let qs = choose|qs: Seq<means::Plan>| #[trigger]
                    stand_for(all, before, path, of, qs) && correlates(rules, of, is_inner, qs, p);
                lemma_correlation_rows(
                    w,
                    dialect,
                    all,
                    named,
                    k,
                    path,
                    n,
                    of,
                    is_inner,
                    qs,
                    p,
                    at,
                    s,
                );
                if let Ok(out) = table(w, p, at) {
                    let tabs = choose|tabs: Seq<Table>| #[trigger]
                        are_tables(w, qs, tabs) && is_found(w.env, rules, of, is_inner, tabs, out)
                            && all_happened_by(rules, of, tabs, s);
                    lemma_found_happened(w.env, rules, of, tabs, out, s);
                }
            },
            What::Filter(_) => {},
        }
    }
}

/// By strong induction: a plan with a name reads only the plans with names before it.
proof fn lemma_named_rows(
    w: World,
    dialect: Dialect,
    all: Seq<Document>,
    named: Named,
    k: int,
    at: Scope,
    s: int,
)
    requires
        plain(all),
        covers(all, s),
        events_happened(w, s),
        are_lowered(all, dialect, named, w.module.plans),
        0 <= k < named.len(),
    ensures
        table(w, w.module.plans[named[k].0], at) matches Ok(rows) ==> gives_rows(
            all,
            named[k].1,
            rows,
            s,
        ),
    decreases k, 3nat,
{
    let (name, n) = named[k];
    let p = w.module.plans[name];
    let path = choose|path: Seq<int>| #[trigger]
        is_lowered(all, dialect, named.take(k), path, n, true, p);
    lemma_lowered_rows(w, dialect, all, named, k, path, n, true, p, at, s);
}

// ---- the two theorems ----
/// In a file that is covered, over data whose events happened, every plan with a name gives rows
/// that happened, wherever it stands: a correlation's in `sigma::first` and `sigma::last`, any
/// other rule's in `$time`.
pub(super) proof fn theorem_rows(
    w: World,
    dialect: Dialect,
    all: Seq<Document>,
    named: Named,
    s: int,
)
    requires
        plain(all),
        covers(all, s),
        events_happened(w, s),
        are_lowered(all, dialect, named, w.module.plans),
    ensures
        forall|k: int, at: Scope|
            0 <= k < named.len() ==> (#[trigger] table(
                w,
                w.module.plans[named[k].0],
                at,
            ) matches Ok(rows) ==> gives_rows(all, named[k].1, rows, s)),
{
    assert forall|k: int, at: Scope| 0 <= k < named.len() implies (#[trigger] table(
        w,
        w.module.plans[named[k].0],
        at,
    ) matches Ok(rows) ==> gives_rows(all, named[k].1, rows, s)) by {
        lemma_named_rows(w, dialect, all, named, k, at, s);
    }
}

/// So what a correlation's plan has is what the correlation finds in the rows of its rules'
/// plans, with nothing asked of those rows; where it stops, one of those plans does. This is for
/// every correlation's plan that is made of the first `k` plans with names, or of all of them.
pub(super) proof fn theorem_found(
    w: World,
    dialect: Dialect,
    all: Seq<Document>,
    named: Named,
    k: int,
    path: Seq<int>,
    n: int,
    of: Correlation,
    is_inner: bool,
    p: means::Plan,
    at: Scope,
    s: int,
)
    requires
        plain(all),
        covers(all, s),
        events_happened(w, s),
        are_lowered(all, dialect, named, w.module.plans),
        0 <= k <= named.len(),
        is_lowered(all, dialect, named.take(k), path, n, is_inner, p),
        all[n].action is None,
        all[n].what == What::Correlation(of),
    ensures
        exists|qs: Seq<means::Plan>| #[trigger]
            stand_for(all, named.take(k), path, of, qs) && match table(w, p, at) {
                Err(stop) => one_stops(w, qs, stop),
                Ok(out) => exists|tabs: Seq<Table>| #[trigger]
                    are_tables(w, qs, tabs) && is_found(
                        w.env,
                        rules_of(all),
                        of,
                        is_inner,
                        tabs,
                        out,
                    ),
            },
{
    let rules = rules_of(all);
    assert(path[path.len() - 1] == n);
    assert(correlation_at(all, n) == Some(of));
    assert(has_meaning(rules, of));
    let before = named.take(k);
    assert(is_of(all, before, path, of, is_inner, p));
    let qs = choose|qs: Seq<means::Plan>| #[trigger]
        stand_for(all, before, path, of, qs) && correlates(rules, of, is_inner, qs, p);
    lemma_correlation_rows(w, dialect, all, named, k, path, n, of, is_inner, qs, p, at, s);
}

} // verus!

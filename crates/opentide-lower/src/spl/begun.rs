//! The first stage of a search: the events of the index in its window that its terms hold of.
//!
//! What is proved ([`begun`]): the table of a `search` at the start of a pipeline gives rows that
//! the written meaning (`rows::search_command`) allows, newest first, for a run within what its
//! window and its terms are proved for ([`first_ready`]). A run whose window Splunk refuses is
//! none of those: for it the plan stops the run ([`refused`]).
//!
//! Left out of what is said, by name ([`told_first`]): a search with a subsearch among its terms.
#[cfg(verus_keep_ghost)]
use opentide_semantics::algebra::seqs;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Event, Scope, Stop, Table as Tuples, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::source_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::lemma_with;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{
    World, reached as reads_source, table as gives_table, time_or_missing,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{event_row, fits_name, named, stored};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one, with};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Clock as Read, Edges};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::asked::{asked_holds, heard_asked, lemma_smaller, no_rows, part_said};
#[cfg(verus_keep_ghost)]
use super::cells::{cell, lemma_reads_itself};
#[cfg(verus_keep_ghost)]
use super::expression::cut_free;
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_splunk, as_told, asks_of, cols_of, flow_in, flowing, flows, goes_on, grown, is_row,
    keys_known, lemma_asked, lemma_asked_before, lemma_declared, lemma_goes_on_after,
    lemma_goes_on_same, lemma_grown_flags, lemma_grown_goes_on, lemma_noted_goes_on, may_run,
    names, order_known, ways,
};
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    at as one_at, events_found, finds, instant_of, newest_first, picks, same_row, search_command,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, of_events, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::{On, field, terms};
use super::plain::{Asked, Asks, Search};
use super::read::is_when;
#[cfg(verus_keep_ghost)]
use super::sorted::{keys_read, lemma_keys_read, read_at};
#[cfg(verus_keep_ghost)]
use super::table::Running;
use super::table::Table;
#[cfg(verus_keep_ghost)]
use super::windowed::{
    answers_bound, fails, has_index, index_bounds, inside_values, lemma_filter_fails, noted,
    reader_marks, source_in, window_asked, window_is,
};
#[cfg(verus_keep_ghost)]
use super::words::spelled;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Predicate};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, lemma_table_of, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{is_sorted, lemma_filter_on, within};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, kept, tells, true_when};
use crate::words::Truth;

verus! {

// ---- What is said
/// Whether something is said of the first search: none of its terms is a subsearch, and the
/// reader has marked those that set the window.
pub(in crate::spl) open spec fn told_first(of: Search) -> bool {
    of.terms matches Some(terms) ==> no_rows(terms) && reader_marks(terms)
}

/// Whether the window of a search, asked of a row, is within what it is proved for: the run
/// starts at a whole second and has its start and not its end, each word of the window is one
/// that is read, Splunk's own answers for one are times or nothing, and it refuses none.
pub(in crate::spl) open spec fn window_ready(g: Ground, on: On, of: Search) -> bool {
    &&& terms::whole_run(on)
    &&& forall|i: int|
        0 <= i < of.times@.len() ==> super::times::reachable(on, (#[trigger] of.times@[i]).value@)
    &&& answers_bound(on, of, false)
    &&& index_bounds(on, of)
    &&& !terms::window_fails(on, of, false)
}

/// Whether the terms of a search are, asked of an event (`asked::heard_asked`), whatever module
/// of this run the search is asked in.
pub(in crate::spl) open spec fn terms_ready(g: Ground, on: On, of: Search) -> bool {
    of.terms matches Some(asked) ==> forall|cuts: Map<Text, Text>, w: World|
        ground(w) == g && admits(w.module, w.env) && spelled(cuts, g.own)
            ==> #[trigger] heard_asked(cuts, on, w, asked, false)
}

/// Whether a run is one that the first search is proved for: its window, and its terms of each
/// event.
pub(in crate::spl) open spec fn first_ready(g: Ground, whole: Whole, of: Search) -> bool {
    let s = asks_of(g, whole);
    &&& g.run.edges is RightOpen
    &&& window_ready(g, on_row(s, of_events(), Seq::empty()), of)
    &&& forall|i: int|
        0 <= i < g.run.events.len() ==> {
            let on = on_row(s, of_events(), event_row(#[trigger] g.run.events[i]));
            window_ready(g, on, of) && terms_ready(g, on, of)
        }
}

/// The tables that a first search may give.
pub(in crate::spl) open spec fn searches(whole: Whole, of: Search) -> spec_fn(
    Ground,
    Flow,
) -> bool {
    |g: Ground, f: Flow|
        {
            &&& f.cols == of_events()
            &&& newest_first(f.rows)
            &&& exists|places: Seq<int>| #[trigger]
                events_found(asks_of(g, whole), of_events(), of, f.rows, places)
        }
}

/// Whether a run is one whose window Splunk refuses, and within what the window is proved for.
pub(in crate::spl) open spec fn refuses(g: Ground, whole: Whole, of: Search) -> bool {
    let on = on_row(asks_of(g, whole), of_events(), Seq::empty());
    &&& as_splunk(g)
    &&& g.run.edges is RightOpen
    &&& terms::whole_run(on)
    &&& forall|i: int|
        0 <= i < of.times@.len() ==> super::times::reachable(on, (#[trigger] of.times@[i]).value@)
    &&& answers_bound(on, of, false)
    &&& terms::window_fails(on, of, false)
}

/// Whether the plan of a table stops each run whose window Splunk refuses, as Splunk fails the
/// search there.
pub(in crate::spl) open spec fn refused(whole: Whole, to: Table, of: Search) -> bool {
    forall|w: World, p: means::Plan|
        admits(w.module, w.env) && refuses(ground(w), whole, of) && #[trigger] says_plan(
            to.plan.formal(),
            p,
        ) ==> #[trigger] fails(w, p)
}

/// What the first stage promises: from a lowering that has noted nothing, where the runs of which
/// something is said are within what the search is proved for, its table gives what the meaning
/// allows.
pub(in crate::spl) open spec fn begun(was: Lowering, me: Lowering, to: Table, of: Search) -> bool {
    starts(was) && told_first(of) ==> {
        &&& goes_on(me, was)
        &&& cut_free(me, was)
        &&& cols_of(to) == of_events()
        &&& to.order is By && super::laid::order_kind(to.order) == 2
        &&& was.speaks_spl() ==> refused(was.whole(), to, of)
        &&& (forall|g: Ground| #[trigger] (was.whole().runs)(g) ==> first_ready(g, was.whole(), of))
            ==> flows(me, to, searches(was.whole(), of))
    }
}

// ---- The source
/// What is known of a source with one name: it is read.
proof fn lemma_source_read(j: opentide_semantics::json::Json, name: Text) -> (p: means::Plan)
    requires
        is_node(j, "source"@, seq![("name"@, opentide_semantics::json::Json::Str(name))]),
        name.len() > 0,
    ensures
        says_plan(j, p),
{
    crate::made::nodes::lemma_source_is_read(j, name)
}

/// A name without a `*` fits itself alone.
proof fn lemma_fits_itself(name: Text, of: Text)
    requires
        !name.contains('*'),
    ensures
        fits_name(name, of) == (name == of),
    decreases name.len(),
{
    if name.len() == 0 {
        assert(name == of <==> of.len() == 0) by {
            if of.len() == 0 {
                assert(name =~= of);
            }
        }
    } else {
        assert(name[0] != '*') by {
            assert(name.contains(name[0]));
        }
        if of.len() > 0 {
            assert forall|i: int| 0 <= i < name.skip(1).len() implies name.skip(1)[i] != '*' by {
                assert(name.contains(name[i + 1]));
            }
            lemma_fits_itself(name.skip(1), of.skip(1));
            assert(name == of <==> name[0] == of[0] && name.skip(1) == of.skip(1)) by {
                if name[0] == of[0] && name.skip(1) == of.skip(1) {
                    assert(name =~= seq![name[0]] + name.skip(1));
                    assert(of =~= seq![of[0]] + of.skip(1));
                }
            }
        }
    }
}

/// The source that a search reads is `events` alone.
proof fn lemma_named_events(source: Text)
    ensures
        named(seq!["events"@], source) == (source == "events"@),
{
    reveal_strlit("events");
    let names = seq!["events"@];
    assert(names[0] == "events"@ && names[0][0] == 'e');
    lemma_fits_itself("events"@, source);
}

/// The row of an event has its time and its source.
proof fn lemma_event_cells(v: Event)
    ensures
        one_at(event_row(v), "$time"@) == Value::Time(v.time),
        one_at(event_row(v), "$source"@) == Value::Str(v.source),
{
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$source");
    assert("$time"@.len() == 5 && "$arrived"@.len() == 8 && "$id"@.len() == 3 && "$source"@.len()
        == 7);
    let bare = stored(v.fields);
    let time = with(bare, "$time"@, Value::Time(v.time));
    let arrived = with(time, "$arrived"@, Value::Time(v.arrived));
    let id = with(arrived, "$id"@, Value::Str(v.id));
    lemma_with(bare, "$time"@, Value::Time(v.time), "$time"@);
    lemma_with(time, "$arrived"@, Value::Time(v.arrived), "$time"@);
    lemma_with(arrived, "$id"@, Value::Str(v.id), "$time"@);
    lemma_with(id, "$source"@, Value::Str(v.source), "$time"@);
    lemma_with(id, "$source"@, Value::Str(v.source), "$source"@);
    reveal(column);
}

/// The row of an event as a tuple.
spec fn tuple_of(v: Event) -> Tuple {
    Tuple { row: event_row(v), behind: Set::empty().insert(v.id) }
}

/// The events of which something holds, as rows.
spec fn events_kept(events: Seq<Event>, keep: spec_fn(Record) -> bool) -> Tuples {
    events.filter(|v: Event| keep(event_row(v))).map_values(|v: Event| tuple_of(v))
}

/// Those of them of which something else holds too.
proof fn lemma_kept_events(
    events: Seq<Event>,
    a: spec_fn(Record) -> bool,
    b: spec_fn(Record) -> bool,
    both: spec_fn(Record) -> bool,
)
    requires
        forall|i: int|
            0 <= i < events.len() ==> {
                let row = event_row(#[trigger] events[i]);
                both(row) == (a(row) && b(row))
            },
    ensures
        kept(events_kept(events, a), b) == events_kept(events, both),
    decreases events.len(),
{
    reveal(Seq::filter);
    if events.len() > 0 {
        let rest = events.drop_last();
        let v = events.last();
        assert(events[events.len() - 1] == v);
        assert forall|i: int| 0 <= i < rest.len() implies {
            let row = event_row(#[trigger] rest[i]);
            both(row) == (a(row) && b(row))
        } by {
            assert(rest[i] == events[i]);
        }
        lemma_kept_events(rest, a, b, both);
        let of = |v: Event| tuple_of(v);
        let f = |v: Event| a(event_row(v));
        let g = |v: Event| both(event_row(v));
        assert(rest.filter(f).push(v).map_values(of) =~= rest.filter(f).map_values(of).push(
            tuple_of(v),
        ));
        assert(rest.filter(g).push(v).map_values(of) =~= rest.filter(g).map_values(of).push(
            tuple_of(v),
        ));
        let had = events_kept(rest, a);
        assert(had.push(tuple_of(v)).drop_last() =~= had);
        assert(had.push(tuple_of(v)).last() == tuple_of(v));
    }
}

/// The same events for what says the same of each.
proof fn lemma_same_events(events: Seq<Event>, a: spec_fn(Event) -> bool, b: spec_fn(Event) -> bool)
    requires
        forall|i: int| 0 <= i < events.len() ==> a(#[trigger] events[i]) == b(events[i]),
    ensures
        events.filter(a) == events.filter(b),
    decreases events.len(),
{
    reveal(Seq::filter);
    if events.len() > 0 {
        let rest = events.drop_last();
        assert(events[events.len() - 1] == events.last());
        assert forall|i: int| 0 <= i < rest.len() implies a(#[trigger] rest[i]) == b(rest[i]) by {
            assert(rest[i] == events[i]);
        }
        lemma_same_events(rest, a, b);
    }
}

/// The events of a search's window, by their time.
spec fn in_ends(s: Searched, of: Search) -> spec_fn(Record) -> bool {
    |row: Record|
        {
            let on = on_row(s, of_events(), row);
            let (from, to, edges) = terms::time_ends(on, s.run, of, false);
            one_at(row, "$source"@) == Value::Str("events"@) && terms::between_ends(
                terms::instant(field(on, "_time"@)),
                from,
                to,
                edges,
            )
        }
}

/// What a field of an event has for `_time`.
proof fn lemma_event_instant(s: Searched, v: Event)
    ensures
        terms::instant(field(on_row(s, of_events(), event_row(v)), "_time"@)) == Some(v.time),
{
    lemma_event_cells(v);
    let on = on_row(s, of_events(), event_row(v));
    assert(field(on, "_time"@) == one_at(event_row(v), "$time"@));
}

/// The source in the window of a search gives the events of that window.
#[verifier::spinoff_prover]
proof fn lemma_source_rows(w: World, whole: Whole, of: Search, p: means::Plan, at: Scope)
    requires
        p matches means::Plan::Source { names, clock, window } && names == seq!["events"@] && clock
            == means::Choice::Set(Read::Time),
        ({
            let s = asks_of(ground(w), whole);
            &&& window_is(w, on_row(s, of_events(), Seq::empty()), of, false, p->Source_window)
            &&& forall|i: int|
                0 <= i < w.run.events.len() ==> window_is(
                    w,
                    on_row(s, of_events(), event_row(#[trigger] w.run.events[i])),
                    of,
                    false,
                    p->Source_window,
                )
        }),
    ensures
        gives_table(w, p, at) == Ok::<Tuples, Stop>(
            events_kept(w.run.events, in_ends(asks_of(ground(w), whole), of)),
        ),
{
    let s = asks_of(ground(w), whole);
    source_is(w, p, at);
    reveal(reads_source);
    reveal(gives);
    if let means::Plan::Source { names, clock, window } = p {
        assert(opentide_semantics::env::taken(w.env, clock) == Read::Time) by {
            reveal(opentide_semantics::env::taken);
        }
        let own = at.part(9);
        let none = on_row(s, of_events(), Seq::empty());
        let (from, to, edges) = match window {
            means::Reach::Between(a, b) => {
                let (x, y, _) = terms::time_ends(none, w.run, of, false);
                assert(gives(w, a, own.part(0), x) && gives(w, b, own.part(0), y));
                assert(gives(w, a, own.part(1), x) && gives(w, b, own.part(1), y));
                assert(crate::told::alike(own.part(0), own.part(0)));
                assert(crate::told::alike(own.part(1), own.part(1)));
                (x, y, Edges::RightOpen)
            },
            _ => (time_or_missing(w.run.start), time_or_missing(w.run.end), w.run.edges),
        };
        let read = |v: Event|
            {
                let at = if Read::Time is Time {
                    v.time
                } else {
                    v.arrived
                };
                &&& named(names, v.source)
                &&& match one(from) {
                    Value::Time(t) => t < at || (t == at && opentide_semantics::keys::first_in(
                        edges,
                    )),
                    _ => true,
                }
                &&& match one(to) {
                    Value::Time(t) => at < t || (t == at && opentide_semantics::keys::last_in(
                        edges,
                    )),
                    _ => true,
                }
            };
        let keep = in_ends(s, of);
        assert forall|i: int| 0 <= i < w.run.events.len() implies read(#[trigger] w.run.events[i])
            == keep(event_row(w.run.events[i])) by {
            let v = w.run.events[i];
            let on = on_row(s, of_events(), event_row(v));
            lemma_named_events(v.source);
            lemma_event_cells(v);
            lemma_event_instant(s, v);
            assert(window_is(w, on, of, false, window));
            if let means::Reach::Between(a, b) = window {
                let (x, y, _) = terms::time_ends(on, w.run, of, false);
                assert(gives(w, a, own.part(0), x) && gives(w, b, own.part(0), y));
                assert(from == x && to == y);
            }
        }
        lemma_same_events(w.run.events, read, |v: Event| keep(event_row(v)));
        assert(gives_table(w, p, at)->Ok_0 =~= events_kept(w.run.events, keep));
    }
}

// ---- The order
/// The events that are kept, in an order, are events that the search finds, each once.
#[verifier::spinoff_prover]
proof fn lemma_events_found(
    s: Searched,
    events: Seq<Event>,
    of: Search,
    rows: Tuples,
    found: Seq<int>,
)
    requires
        s.events == events.map_values(|e: Event| event_row(e)),
        rows == events_kept(events, |row: Record| finds(s, of_events(), of, true, row)),
        is_order(found, rows.len()),
    ensures
        exists|places: Seq<int>| #[trigger]
            events_found(s, of_events(), of, flow_in(of_events(), rows, found).rows, places),
{
    let n = events.len();
    let numbers = Seq::new(n, |i: int| i);
    let read = |i: int| events[i];
    let keep = |v: Event| finds(s, of_events(), of, true, event_row(v));
    assert(numbers.map_values(read) =~= events);
    seqs::lemma_filter_map(numbers, read, keep);
    let g = |i: int| keep(read(i));
    let chosen = numbers.filter(g);
    crate::told::arranged::lemma_numbers_kept(n, g);
    lemma_same_events(
        events,
        |v: Event| (|row: Record| finds(s, of_events(), of, true, row))(event_row(v)),
        keep,
    );
    assert(events.filter(keep) == chosen.map_values(read));
    assert(rows =~= chosen.map_values(|i: int| tuple_of(events[i])));
    let places = found.map_values(|i: int| chosen[i]);
    let out = flow_in(of_events(), rows, found).rows;
    assert forall|i: int| 0 <= i < places.len() implies chosen.contains(#[trigger] places[i])
        && out[i] == s.events[places[i]] && 0 <= places[i] < n by {
        assert(0 <= found[i] < chosen.len());
        assert(chosen.contains(chosen[found[i]]));
    }
    assert forall|i: int, j: int| 0 <= i < j < places.len() implies places[i] != places[j] by {
        assert(found[i] != found[j]);
    }
    assert(picks(of_events(), s.events, out, places));
    assert forall|k: int| 0 <= k < s.events.len() implies (places.contains(k) <==> finds(
        s,
        of_events(),
        of,
        true,
        #[trigger] s.events[k],
    )) by {
        assert(s.events[k] == event_row(events[k]));
        assert(chosen.contains(k) <==> g(k));
        if places.contains(k) {
            let i = choose|i: int| 0 <= i < places.len() && places[i] == k;
            assert(chosen.contains(places[i]));
        }
        if chosen.contains(k) {
            let i = choose|i: int| 0 <= i < chosen.len() && chosen[i] == k;
            crate::told::arranged::lemma_order_has(found, rows.len(), i);
            let j = choose|j: int| 0 <= j < found.len() && found[j] == i;
            assert(places[j] == k);
        }
    }
    assert(events_found(s, of_events(), of, out, places));
}

/// The key of the events' order.
spec fn by_time() -> Seq<(Text, bool)> {
    seq![("_time"@, true)]
}

/// Rows in the order of their time, the latest first, run newest first.
#[verifier::spinoff_prover]
proof fn lemma_newest_first(
    g: Ground,
    whole: Whole,
    keys: Seq<(crate::form::Term, bool)>,
    rows: Tuples,
    found: Seq<int>,
)
    requires
        keys.len() == 1 && keys[0].1,
        is_order(found, rows.len()),
        forall|i: int|
            0 <= i < rows.len() ==> is_row(g, whole, of_events(), (#[trigger] rows[i]).row),
        forall|i: int| 0 <= i < rows.len() ==> one_at((#[trigger] rows[i]).row, "$time"@) is Time,
        is_sorted(rows, found, ways(keys), |row: Record| read_at(of_events(), by_time())(g, row)),
    ensures
        newest_first(flow_in(of_events(), rows, found).rows),
{
    let out = flow_in(of_events(), rows, found).rows;
    let read = |row: Record| read_at(of_events(), by_time())(g, row);
    let by = ways(keys);
    assert(by.len() == 1 && by[0].0 is Desc);
    assert forall|i: int, j: int| 0 <= i < j < out.len() implies instant_of(#[trigger] out[i])
        >= instant_of(#[trigger] out[j]) by {
        let (a, b) = (rows[found[i]].row, rows[found[j]].row);
        assert(out[i] == a && out[j] == b);
        lemma_time_key(g, whole, a);
        lemma_time_key(g, whole, b);
        let (x, y) = (
            opentide_semantics::keys::as_keys(read(a)),
            opentide_semantics::keys::as_keys(read(b)),
        );
        assert(!(crate::told::rows::stands(by, x, y, by.len()) is After));
        reveal_with_fuel(crate::told::rows::stands, 2);
        assert(x[0] == opentide_semantics::value::Key::Time(instant_of(a)));
        assert(y[0] == opentide_semantics::value::Key::Time(instant_of(b)));
    }
}

/// The key of a row that has a time.
proof fn lemma_time_key(g: Ground, whole: Whole, row: Record)
    requires
        is_row(g, whole, of_events(), row),
        one_at(row, "$time"@) is Time,
    ensures
        read_at(of_events(), by_time())(g, row).len() == 1,
        read_at(of_events(), by_time())(g, row)[0] == Value::Time(instant_of(row)),
{
    lemma_reads_itself(row, "$time"@);
    assert(super::sorted::places(of_events(), by_time())[0] == "$time"@);
}

// ---- The table
/// The events of a search's window, by their time and by when they came.
spec fn in_window(s: Searched, of: Search) -> spec_fn(Record) -> bool {
    |row: Record|
        in_ends(s, of)(row) && terms::indexed_within(on_row(s, of_events(), row), of.times@)
}

/// What the window leaves of the events.
#[verifier::spinoff_prover]
proof fn lemma_window_rows(
    was: Lowering,
    base: Table,
    of: Search,
    w: World,
    p: means::Plan,
    at: Scope,
)
    requires
        cols_of(base) == of_events(),
        was.elements() == Map::<Text, Text>::empty(),
        has_plans(w, names(was)),
        first_ready(ground(w), was.whole(), of),
        source_in(p) matches means::Plan::Source { names, clock, window } && names == seq![
            "events"@,
        ] && clock == means::Choice::Set(Read::Time),
        forall|on: On| #[trigger]
            window_asked(was, on, w, of) && answers_bound(on, of, false) && !terms::window_fails(
                on,
                of,
                false,
            ) ==> window_is(w, on, of, false, source_in(p)->Source_window),
        has_index(of) ==> p is Filter && forall|on: On, here: Scope| #[trigger]
            was.fits(base, on, w, here) && window_asked(was, on, w, of) && index_bounds(on, of)
                ==> tells(w, p->Filter_condition, here, terms::indexed_within(on, of.times@)),
        !has_index(of) ==> p is Source,
    ensures
        gives_table(w, p, at) == Ok::<Tuples, Stop>(
            events_kept(w.run.events, in_window(asks_of(ground(w), was.whole()), of)),
        ),
{
    let g = ground(w);
    let whole = was.whole();
    let s = asks_of(g, whole);
    let source = source_in(p);
    lemma_declared(was, w);
    assert forall|row: Record|
        window_ready(g, #[trigger] on_row(s, of_events(), row), of) implies window_asked(
        was,
        on_row(s, of_events(), row),
        w,
        of,
    ) by {}
    let none = on_row(s, of_events(), Seq::empty());
    assert(window_asked(was, none, w, of));
    assert forall|i: int| 0 <= i < w.run.events.len() implies window_is(
        w,
        on_row(s, of_events(), event_row(#[trigger] w.run.events[i])),
        of,
        false,
        source->Source_window,
    ) by {
        let on = on_row(s, of_events(), event_row(g.run.events[i]));
        assert(window_ready(g, on, of));
        assert(window_asked(was, on, w, of));
    }
    let events = w.run.events;
    let (early, all) = (in_ends(s, of), in_window(s, of));
    if has_index(of) {
        let keep = |row: Record| terms::indexed_within(on_row(s, of_events(), row), of.times@);
        let good = |row: Record|
            exists|i: int| 0 <= i < events.len() && event_row(#[trigger] events[i]) == row;
        lemma_source_rows(w, whole, of, source, at.part(0));
        let rows = gives_table(w, source, at.part(0))->Ok_0;
        assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
            lemma_one_kept(events, early, i);
        }
        assert forall|here: Scope| within(here, at) && good(here.row) implies #[trigger] tells(
            w,
            p->Filter_condition,
            here,
            keep(here.row),
        ) by {
            let i = choose|i: int|
                0 <= i < events.len() && event_row(#[trigger] events[i]) == here.row;
            let on = on_row(s, of_events(), here.row);
            assert(window_ready(g, on_row(s, of_events(), event_row(g.run.events[i])), of));
            assert(window_asked(was, on, w, of));
            assert(is_row(g, whole, of_events(), event_row(g.run.events[i])));
            lemma_asked(was, base, w, here);
            assert(was.fits(base, on, w, here));
        }
        lemma_filter_on(w, p, at, keep, good);
        lemma_kept_events(events, early, keep, all);
    } else {
        lemma_source_rows(w, whole, of, source, at);
        assert forall|i: int| 0 <= i < events.len() implies early(event_row(#[trigger] events[i]))
            == all(event_row(events[i])) by {
            lemma_no_index(on_row(s, of_events(), event_row(events[i])), of);
        }
        lemma_same_events(events, |v: Event| early(event_row(v)), |v: Event| all(event_row(v)));
    }
}

/// A search with no term of the time of indexing asks nothing of it.
proof fn lemma_no_index(on: On, of: Search)
    requires
        !has_index(of),
    ensures
        terms::indexed_within(on, of.times@),
{
    assert forall|i: int| 0 <= i < of.times@.len() implies !terms::by_index(
        (#[trigger] of.times@[i]).word@,
    ) by {}
}

/// A row that is kept is an event's.
proof fn lemma_one_kept(events: Seq<Event>, keep: spec_fn(Record) -> bool, i: int)
    requires
        0 <= i < events_kept(events, keep).len(),
    ensures
        exists|k: int|
            0 <= k < events.len() && event_row(#[trigger] events[k]) == events_kept(
                events,
                keep,
            )[i].row && keep(event_row(events[k])),
{
    let f = |v: Event| keep(event_row(v));
    let those = events.filter(f);
    assert(those.contains(those[i]));
    events.lemma_filter_contains_rev(f, those[i]);
    let k = choose|k: int| 0 <= k < events.len() && events[k] == those[i];
    seqs::lemma_filter_has(events, f, those[i]);
    assert(event_row(events[k]) == events_kept(events, keep)[i].row);
}

/// What the first search finds.
#[verifier::spinoff_prover]
proof fn lemma_found(
    was: Lowering,
    base: Table,
    of: Search,
    test: Predicate,
    cuts: Map<Text, Text>,
    w: World,
    p: means::Plan,
    at: Scope,
)
    requires
        cols_of(base) == of_events(),
        was.elements() == Map::<Text, Text>::empty(),
        !was.negated,
        !was.loose,
        has_plans(w, names(was)),
        spelled(cuts, ground(w).own),
        told_first(of),
        first_ready(ground(w), was.whole(), of),
        match of.terms {
            Some(asked) => part_said(was, cuts, base, test, asked),
            None => forall|w: World, here: Scope| #[trigger] true_when(w, test, here, true),
        },
        p matches means::Plan::Filter { input, condition } && says(test.formal(), condition)
            && gives_table(w, *input, at.part(0)) == Ok::<Tuples, Stop>(
            events_kept(w.run.events, in_window(asks_of(ground(w), was.whole()), of)),
        ),
    ensures
        gives_table(w, p, at) == Ok::<Tuples, Stop>(
            events_kept(
                w.run.events,
                |row: Record| finds(asks_of(ground(w), was.whole()), of_events(), of, true, row),
            ),
        ),
{
    let g = ground(w);
    let whole = was.whole();
    let s = asks_of(g, whole);
    let events = w.run.events;
    lemma_declared(was, w);
    let keep = |row: Record|
        of.terms matches Some(asked) ==> terms::holds(on_row(s, of_events(), row), asked);
    let all = |row: Record| finds(s, of_events(), of, true, row);
    let early = in_window(s, of);
    let good = |row: Record|
        exists|i: int| 0 <= i < events.len() && event_row(#[trigger] events[i]) == row;
    let rows = gives_table(w, *p->Filter_input, at.part(0))->Ok_0;
    assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
        lemma_one_kept(events, early, i);
    }
    assert forall|here: Scope| within(here, at) && good(here.row) implies #[trigger] tells(
        w,
        p->Filter_condition,
        here,
        keep(here.row),
    ) by {
        let i = choose|i: int| 0 <= i < events.len() && event_row(#[trigger] events[i]) == here.row;
        let on = on_row(s, of_events(), here.row);
        assert(is_row(g, whole, of_events(), event_row(g.run.events[i])));
        assert(terms_ready(g, on_row(s, of_events(), event_row(g.run.events[i])), of));
        lemma_asked(was, base, w, here);
        assert(was.fits(base, on, w, here));
        if let Some(asked) = of.terms {
            assert(heard_asked(cuts, on, w, asked, false));
            assert(true_when(w, test, here, asked_holds(on, asked, false, false)));
        } else {
            assert(true_when(w, test, here, true));
        }
    }
    lemma_filter_on(w, p, at, keep, good);
    assert forall|i: int| 0 <= i < events.len() implies {
        let row = event_row(#[trigger] events[i]);
        all(row) == (early(row) && keep(row))
    } by {
        assert(window_ready(g, on_row(s, of_events(), event_row(g.run.events[i])), of));
    }
    lemma_kept_events(events, early, keep, all);
}

/// The table of the first search is one that the meaning allows.
#[verifier::spinoff_prover]
proof fn lemma_begun_flow(me: Lowering, whole: Whole, to: Table, of: Search)
    requires
        me.whole() == whole,
        me.elements() == Map::<Text, Text>::empty(),
        cols_of(to) == of_events(),
        to.order matches Running::By(keys) && keys_read(of_events(), keys@, by_time()),
        forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, names(me)) && #[trigger] says_plan(to.plan.formal(), p)
                ==> #[trigger] gives_table(w, p, at) == Ok::<Tuples, Stop>(
                events_kept(
                    w.run.events,
                    |row: Record| finds(asks_of(ground(w), whole), of_events(), of, true, row),
                ),
            ),
    ensures
        flows(me, to, searches(whole, of)),
{
    reveal(flows);
    let all = names(me);
    let cols = of_events();
    let values = read_at(cols, by_time());
    let may = searches(whole, of);
    if let Running::By(keys) = to.order {
        lemma_keys_read(me, cols, keys@, by_time());
        assert(order_known(all, to.order, values));
        let told = as_told(whole, cols, to.order, values, may);
        assert(table_of(to.plan.formal(), all, told)) by {
            reveal(table_of);
            assert forall|w: World, p: means::Plan, at: Scope|
                has_plans(w, all) && #[trigger] says_plan(to.plan.formal(), p) implies (
            #[trigger] gives_table(w, p, at) matches Ok(rows) && told(ground(w), rows)) by {
                let g = ground(w);
                let s = asks_of(g, whole);
                let rows = gives_table(w, p, at)->Ok_0;
                let keep = |row: Record| finds(s, cols, of, true, row);
                lemma_declared(me, w);
                assert forall|i: int| 0 <= i < rows.len() implies is_row(
                    g,
                    whole,
                    cols,
                    (#[trigger] rows[i]).row,
                ) && one_at(rows[i].row, "$time"@) is Time by {
                    lemma_one_kept(w.run.events, keep, i);
                    let k = choose|k: int|
                        0 <= k < w.run.events.len() && event_row(#[trigger] w.run.events[k])
                            == rows[i].row && keep(event_row(w.run.events[k]));
                    lemma_event_cells(w.run.events[k]);
                    assert(is_row(g, whole, cols, event_row(g.run.events[k])));
                }
                assert forall|found: Seq<int>| #[trigger]
                    may_run(g, to.order, values, rows, found) implies may(
                    g,
                    flow_in(cols, rows, found),
                ) by {
                    lemma_events_found(s, w.run.events, of, rows, found);
                    lemma_newest_first(g, whole, keys@, rows, found);
                }
            }
        }
        assert(order_known(names(me), to.order, values) && table_of(
            to.plan.formal(),
            names(me),
            as_told(me.whole(), cols_of(to), to.order, values, may),
        ));
    }
}

/// What `Lowering::events` makes of a first search.
#[verifier::spinoff_prover]
proof fn lemma_begun(
    was: Lowering,
    asked: Lowering,
    mid: Lowering,
    me: Lowering,
    base: Table,
    read: Table,
    to: Table,
    of: Search,
    test: Predicate,
)
    requires
        starts(was),
        told_first(of),
        asked == (Lowering { timed: asked.timed, loose: asked.loose, ..was }),
        !asked.loose,
        grown(mid, asked),
        mid.negated == asked.negated,
        me.stays(mid),
        cols_of(base) == of_events(),
        base.order matches Running::By(keys) && keys@.len() == 1 && keys@[0].1
            && super::table::reads(keys@[0].0, "$time"@) && keys@[0].0.formal()
            == super::pins::field_json("$time"@),
        is_node(
            base.plan.formal(),
            "source"@,
            seq![("name"@, opentide_semantics::json::Json::Str("events"@))],
        ),
        forall|q: means::Plan| #[trigger]
            says_plan(base.plan.formal(), q) ==> (q matches means::Plan::Source {
                names,
                clock,
                window,
            } && names == seq!["events"@]),
        match of.terms {
            Some(terms) => part_said(asked, mid.session.cuts(), base, test, terms),
            None => forall|w: World, here: Scope| #[trigger] true_when(w, test, here, true),
        },
        read == (Table { plan: read.plan, listed: read.listed, ..base }),
        forall|p: means::Plan, q: means::Plan|
            #![trigger says_plan(read.plan.formal(), p), says_plan(base.plan.formal(), q)]
            says_plan(read.plan.formal(), p) && says_plan(base.plan.formal(), q)
                ==> super::windowed::source_alike(source_in(p), q),
        forall|on: On, w: World, p: means::Plan, q: means::Plan|
            #![trigger says_plan(read.plan.formal(), p), says_plan(base.plan.formal(), q), window_asked(mid, on, w, of)]
            window_asked(mid, on, w, of) && answers_bound(on, of, false) && w.run.edges
                == Edges::RightOpen && says_plan(read.plan.formal(), p) && says_plan(
                base.plan.formal(),
                q,
            ) ==> if terms::window_fails(on, of, false) {
                fails(w, p)
            } else {
                window_is(w, on, of, false, source_in(p)->Source_window)
            },
        !has_index(of) ==> forall|p: means::Plan, q: means::Plan|
            #![trigger says_plan(read.plan.formal(), p), says_plan(base.plan.formal(), q)]
            says_plan(read.plan.formal(), p) && says_plan(base.plan.formal(), q) ==> p is Source,
        has_index(of) ==> forall|p: means::Plan| #[trigger]
            says_plan(read.plan.formal(), p) ==> {
                &&& p is Filter
                &&& forall|on: On, w: World, at: Scope| #[trigger]
                    mid.fits(base, on, w, at) && window_asked(mid, on, w, of) && index_bounds(
                        on,
                        of,
                    ) ==> tells(w, p->Filter_condition, at, terms::indexed_within(on, of.times@))
            },
        to == (Table { plan: to.plan, ..read }),
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> (p matches means::Plan::Filter { input, condition }
                && says_plan(read.plan.formal(), *input) && says(test.formal(), condition)),
    ensures
        begun(was, me, to, of),
{
    let whole = was.whole();
    lemma_grown_goes_on(mid, asked);
    lemma_noted_goes_on(me, mid);
    lemma_goes_on_after(me, mid, asked);
    lemma_grown_flags(asked, was);
    lemma_grown_goes_on(asked, was);
    lemma_goes_on_after(me, asked, was);
    lemma_goes_on_same(me, was);
    lemma_goes_on_same(mid, asked);
    lemma_goes_on_same(asked, was);
    reveal_strlit("events");
    let q = lemma_source_read(base.plan.formal(), "events"@);
    if was.speaks_spl() {
        assert forall|w: World, p: means::Plan|
            admits(w.module, w.env) && refuses(ground(w), whole, of) && #[trigger] says_plan(
                to.plan.formal(),
                p,
            ) implies #[trigger] fails(w, p) by {
            let on = on_row(asks_of(ground(w), whole), of_events(), Seq::empty());
            let input = *p->Filter_input;
            assert(says_plan(read.plan.formal(), input));
            assert(mid.speaks_spl());
            assert(window_asked(mid, on, w, of));
            assert(fails(w, input));
            lemma_filter_fails(w, p);
        }
    }
    if forall|g: Ground| #[trigger] (whole.runs)(g) ==> first_ready(g, whole, of) {
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, names(me)) && #[trigger] says_plan(
                to.plan.formal(),
                p,
            ) implies #[trigger] gives_table(w, p, at) == Ok::<Tuples, Stop>(
            events_kept(
                w.run.events,
                |row: Record| finds(asks_of(ground(w), whole), of_events(), of, true, row),
            ),
        ) by {
            let g = ground(w);
            lemma_declared(me, w);
            lemma_asked_before(me, mid, w);
            lemma_asked_before(mid, asked, w);
            lemma_declared(mid, w);
            assert(first_ready(g, whole, of));
            let input = *p->Filter_input;
            assert(says_plan(read.plan.formal(), input));
            assert(super::windowed::source_alike(source_in(input), q));
            lemma_window_rows(mid, base, of, w, input, at.part(0));
            lemma_found(asked, base, of, test, mid.session.cuts(), w, p, at);
        }
        if let Running::By(keys) = to.order {
            assert(super::meaning::place_of(of_events(), "_time"@) == "$time"@);
            assert(keys_read(of_events(), keys@, by_time()));
        }
        lemma_begun_flow(me, whole, to, of);
    }
}

/// Whether a lowering is as it is before the first stage of a pipeline.
pub(in crate::spl) closed spec fn starts(me: Lowering) -> bool {
    &&& me.elements() == Map::<Text, Text>::empty()
    &&& !me.negated
    &&& !me.loose
    &&& me.timed@.len() == 0
}

/// So a `tstats` may be the first stage there.
pub(in crate::spl) proof fn lemma_starts_out(me: Lowering)
    requires
        starts(me),
    ensures
        super::tallied::sets_out(me),
{
    super::tallied::lemma_sets_out(me);
}

/// No list function is being looked into there.
pub(in crate::spl) proof fn lemma_starts_alone(me: Lowering)
    requires
        starts(me),
    ensures
        me.elements() == Map::<Text, Text>::empty(),
{
}

/// A lowering that has read nothing is one.
pub(in crate::spl) proof fn lemma_begins_empty(me: Lowering)
    requires
        me.element is None,
        !me.negated,
        !me.loose,
        me.timed@.len() == 0,
    ensures
        starts(me),
{
    assert(me.elements() =~= Map::<Text, Text>::empty());
}

/// So is one that differs in what it has put aside.
pub(in crate::spl) proof fn lemma_starts(me: Lowering, of: Lowering)
    requires
        starts(me),
        of == (Lowering { negated: false, loose: false, timed: of.timed, ..me }),
        of.timed@.len() == 0,
    ensures
        starts(of),
        of.whole() == me.whole(),
        !me.negated && !me.loose,
{
}

/// What the terms within a condition note is what they set of the window.
proof fn lemma_noted_all(of: Search, had: Seq<(String, bool)>, now: Seq<(String, bool)>)
    requires
        had.len() == 0,
        match of.terms {
            Some(asked) => noted(now) == noted(had) + terms::inside_setters(asked),
            None => now == had,
        },
    ensures
        noted(now) == inside_values(of),
{
    assert(noted(now) =~= inside_values(of));
}

} // verus!

/// Whether a condition holds no subsearch, and each of its comparisons with a word of the window
/// is marked as one.
#[verus_spec(r =>
    ensures
        r == (no_rows(*of) && reader_marks(*of)),
    decreases *of,
)]
fn sets_known(of: &Asked) -> bool {
    match &of.asks {
        Asks::All(parts) | Asks::Any(parts) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= parts@.len(),
                    of.asks == Asks::All(*parts) || of.asks == Asks::Any(*parts),
                    forall|k: int| 0 <= k < i ==> no_rows(#[trigger] parts@[k]) && reader_marks(parts@[k]),
                decreases parts@.len() - i,
            ))]
            while i < parts.len() {
                proof! { lemma_smaller(*of, i as int); }
                if !sets_known(&parts[i]) {
                    return false;
                }
                i += 1;
            }
            true
        }
        Asks::Not(part) => sets_known(part),
        Asks::Compare(c) => match &c.field {
            Some(name) => !is_when(name) || c.is_time,
            None => true,
        },
        Asks::Rows(..) => false,
        _ => true,
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// The events, which `index=` and the other terms narrow.
    #[verus_spec(r =>
        ensures
            begun(*old(self), *final(self), r, *search),
    )]
    pub(super) fn events(&mut self, search: &Search) -> Table {
        let known = match &search.terms {
            Some(terms) => sets_known(terms),
            None => true,
        };
        if !known || self.element.is_some() {
            proof! {
                if let Some(pair) = &self.element {
                    assert(self.elements().contains_key(pair.0@));
                }
            }
            return self.events_unsaid(search);
        }
        proof_decl! { let ghost was = *self; }
        self.timed.clear();
        self.loose = false;
        let names = ["events".to_owned()];
        let table = Table::events(Plan::source(&names));
        proof! {
            let of = names@.map_values(|n: String| n@);
            assert(of[0] == "events"@);
            assert(of =~= seq!["events"@]);
        }
        proof_decl! { let ghost (base, asked) = (table, *self); }
        let test = match &search.terms {
            Some(terms) => self.search_test(terms, &table),
            None => Predicate::literal(Truth::True),
        };
        proof_decl! { let ghost (told, mid) = (test, *self); }
        proof! {
            lemma_grown_flags(asked, asked);
            if search.terms is None {
                super::asked::lemma_nothing_asked(told);
            }
            lemma_grown_goes_on(mid, asked);
            lemma_goes_on_same(mid, asked);
            lemma_noted_all(*search, asked.timed@, mid.timed@);
        }
        let table = self.window(table, search, false);
        proof_decl! { let ghost read = table; }
        let to = table.filtered(test);
        proof! {
            if starts(was) {
                lemma_begun(was, asked, mid, *self, base, read, to, *search, told);
            }
        }
        to
    }

    /// The same where nothing is said of it: a subsearch is among its terms.
    // unproved(pending #5244): what a subsearch gives a condition is proved
    // (`nested_said`), and not yet put in the whole.
    #[verus_verify(external_body)]
    fn events_unsaid(&mut self, search: &Search) -> Table {
        #[cfg(test)]
        super::untold::note("first search", "a subsearch");
        let table = Table::events(Plan::source(&["events".to_owned()]));
        self.loose = false;
        let test = search.terms.as_ref().map(|t| self.search_test(t, &table));
        let test = test.unwrap_or_else(|| Predicate::literal(Truth::True));
        let table = self.window(table, search, false);
        self.timed.clear();
        table.filtered(test)
    }
}

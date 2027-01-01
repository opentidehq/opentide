//! What is said of a whole search is said of some run: the premises of [`whole`](super::whole)
//! hold together for `index=main a=b | where x=1`, one event that the search finds, and any
//! module that spells its tokenizers.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Event, Pick, Run, RunId, as_map};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Module;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{event_row, stored};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{leading, read_number, unsigned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, in_order, listed, one, with};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Edges;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::asked::{heard_asked, no_rows};
#[cfg(verus_keep_ghost)]
use super::begun::{first_ready, terms_ready, told_first, window_ready};
#[cfg(verus_keep_ghost)]
use super::cells::{cell, is_plain_row, lemma_column_of, lemma_reads_itself};
#[cfg(verus_keep_ghost)]
use super::compared::{bare_free, code_said, heard_value, inside, read_word};
#[cfg(verus_keep_ghost)]
use super::expression::covers::check_some_environment;
#[cfg(verus_keep_ghost)]
use super::expression::reach::told_reach;
#[cfg(verus_keep_ghost)]
use super::expression::{fields_as_splunk, number_of, told_covered};
#[cfg(verus_keep_ghost)]
use super::flows::{as_splunk, asks_of, is_row};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat, laid_out};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{fails, of_events, on_row, run};
#[cfg(verus_keep_ghost)]
use super::meaning::values::typing::checked;
#[cfg(verus_keep_ghost)]
use super::meaning::{On, column_of, field, open_name, place_of, read, terms};
#[cfg(verus_keep_ghost)]
use super::plain::{Asked, Asks, Compare, Does, Expr, Given, Pipeline, Says, Search};
#[cfg(verus_keep_ghost)]
use super::staged::{in_reach, table_in_reach};
#[cfg(verus_keep_ghost)]
use super::whole::{
    first_within, follows, fresh, later_within, ready, told_any, told_at, told_walk, told_whole,
};
#[cfg(verus_keep_ghost)]
use super::windowed::reader_marks;
#[cfg(verus_keep_ghost)]
use super::words::spelled;
#[cfg(verus_keep_ghost)]
use crate::told::applied::{lemma_with_in_order, lemma_with_map};
#[cfg(verus_keep_ghost)]
use crate::told::plans::ground;

verus! {

// ---- The search
/// Whether a term is this `field=value`.
pub(in crate::spl) open spec fn compares(of: Asked, name: Text, value: Text) -> bool {
    of.asks matches Asks::Compare(c) && {
        &&& !c.is_time
        &&& c.field matches Some(field) && field@ == name
        &&& c.value matches Some(Given::Written(written)) && written@ == value
    }
}

/// Whether the terms are `index=main a=b`.
spec fn is_first(of: Search) -> bool {
    &&& of.times@.len() == 0
    &&& has_its_terms(of)
}

/// Whether the terms of a search, beside those of its window, are `index=main a=b`.
pub(in crate::spl) open spec fn has_its_terms(of: Search) -> bool {
    of.terms matches Some(terms) && {
        terms.asks matches Asks::All(parts) && {
            &&& parts@.len() == 2
            &&& compares(parts@[0], "index"@, "main"@)
            &&& compares(parts@[1], "a"@, "b"@)
        }
    }
}

/// Whether a condition is `x=1`.
pub(in crate::spl) open spec fn is_second(of: Expr) -> bool {
    of.says matches Says::Compare(_, _, a, b) && {
        &&& a.says matches Says::Name(name) && name@ == "x"@
        &&& b.says matches Says::Number(number) && number@ == "1"@
    }
}

/// Whether a search is that one, whatever the window of its first stage.
pub(in crate::spl) open spec fn is_it_within(of: Pipeline) -> bool {
    &&& of.stages@.len() == 2
    &&& of.stages@[0].does matches Does::Search(Some(search)) && has_its_terms(search)
    &&& of.stages@[1].does matches Does::Where(Some(condition)) && is_second(condition)
}

/// Whether a search is `index=main a=b | where x=1`.
spec fn is_it(of: Pipeline) -> bool {
    &&& of.stages@.len() == 2
    &&& of.stages@[0].does matches Does::Search(Some(search)) && is_first(search)
    &&& of.stages@[1].does matches Does::Where(Some(condition)) && is_second(condition)
}

// ---- The run
/// The fields of the event.
pub(in crate::spl) open spec fn its_fields() -> Record {
    with(
        with(with(Seq::empty(), "index"@, Value::Str("main"@)), "a"@, Value::Str("b"@)),
        "x"@,
        Value::Str("1"@),
    )
}

/// When the search runs: a whole second.
pub(in crate::spl) open spec fn its_now() -> int {
    1_700_000_000 * terms::nanos()
}

/// The event, a minute old.
pub(in crate::spl) open spec fn its_event() -> Event {
    Event {
        id: "1"@,
        source: "events"@,
        time: its_now() - 60 * terms::nanos(),
        arrived: its_now() - 59 * terms::nanos(),
        fields: its_fields(),
    }
}

/// The run: the last hour.
pub(in crate::spl) open spec fn its_run() -> Run {
    Run {
        id: RunId::Nth(0),
        now: its_now(),
        start: Some(its_now() - 3600 * terms::nanos()),
        end: Some(its_now()),
        edges: Edges::RightOpen,
        events: seq![its_event()],
        started_by: None,
    }
}

/// What Splunk does by itself: what some environment does, in the zone UTC and with no file.
pub(in crate::spl) open spec fn its_env(of: Env) -> Env {
    Env {
        opened: |name: Text| Pick { nth: 0, value: Value::Str("UTC"@) },
        references: |name: Text| Seq::empty(),
        ..of
    }
}

// ---- The event's row
/// A record of texts is one after one more text.
proof fn lemma_texts_alone(r: Record, name: Text, v: Value)
    requires
        forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i]).1 is Str,
        v is Str,
    ensures
        forall|i: int|
            0 <= i < with(r, name, v).len() ==> (#[trigger] with(r, name, v)[i]).1 is Str,
    decreases r.len(),
{
    if r.len() > 0 {
        let rest = r.drop_last();
        assert(r.last() == r[r.len() - 1]);
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).1 is Str by {
            assert(rest[i] == r[i]);
        }
        lemma_texts_alone(rest, name, v);
    }
}

/// An event has every field that it has a text for.
proof fn lemma_all_stored(r: Record)
    requires
        forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i]).1 is Str,
    ensures
        stored(r) == r,
    decreases r.len(),
{
    reveal(Seq::filter);
    if r.len() > 0 {
        let rest = r.drop_last();
        assert(r.last() == r[r.len() - 1]);
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).1 is Str by {
            assert(rest[i] == r[i]);
        }
        lemma_all_stored(rest);
        assert(rest.push(r.last()) =~= r);
    } else {
        assert(stored(r) =~= r);
    }
}

/// What the row of the event has.
spec fn its_cells() -> Map<Text, Value> {
    let v = its_event();
    Map::<Text, Value>::empty().insert("index"@, Value::Str("main"@)).insert(
        "a"@,
        Value::Str("b"@),
    ).insert("x"@, Value::Str("1"@)).insert("$time"@, Value::Time(v.time)).insert(
        "$arrived"@,
        Value::Time(v.arrived),
    ).insert("$id"@, Value::Str(v.id)).insert("$source"@, Value::Str(v.source))
}

proof fn lemma_its_cells()
    ensures
        as_map(event_row(its_event())) == its_cells(),
        in_order(event_row(its_event())),
{
    let v = its_event();
    let none: Record = Seq::empty();
    let one = with(none, "index"@, Value::Str("main"@));
    let two = with(one, "a"@, Value::Str("b"@));
    let all = with(two, "x"@, Value::Str("1"@));
    lemma_texts_alone(none, "index"@, Value::Str("main"@));
    lemma_texts_alone(one, "a"@, Value::Str("b"@));
    lemma_texts_alone(two, "x"@, Value::Str("1"@));
    lemma_all_stored(all);
    lemma_with_map(none, "index"@, Value::Str("main"@));
    lemma_with_map(one, "a"@, Value::Str("b"@));
    lemma_with_map(two, "x"@, Value::Str("1"@));
    lemma_with_in_order(none, "index"@, Value::Str("main"@));
    lemma_with_in_order(one, "a"@, Value::Str("b"@));
    lemma_with_in_order(two, "x"@, Value::Str("1"@));
    let time = with(all, "$time"@, Value::Time(v.time));
    let arrived = with(time, "$arrived"@, Value::Time(v.arrived));
    let id = with(arrived, "$id"@, Value::Str(v.id));
    lemma_with_map(all, "$time"@, Value::Time(v.time));
    lemma_with_map(time, "$arrived"@, Value::Time(v.arrived));
    lemma_with_map(arrived, "$id"@, Value::Str(v.id));
    lemma_with_map(id, "$source"@, Value::Str(v.source));
    lemma_with_in_order(all, "$time"@, Value::Time(v.time));
    lemma_with_in_order(time, "$arrived"@, Value::Time(v.arrived));
    lemma_with_in_order(arrived, "$id"@, Value::Str(v.id));
    lemma_with_in_order(id, "$source"@, Value::Str(v.source));
}

/// What each name of the event's row has: a text, or its two times.
#[verifier::spinoff_prover]
proof fn lemma_its_columns()
    ensures
        ({
            let row = event_row(its_event());
            &&& is_plain_row(row)
            &&& cell(row, "$time"@) == Value::Time(its_event().time)
            &&& cell(row, "$arrived"@) == Value::Time(its_event().arrived)
            &&& cell(row, "_time"@) is Missing
            &&& cell(row, "_indextime"@) is Missing
            &&& forall|name: Text|
                name != "$time"@ && name != "$arrived"@ ==> (#[trigger] cell(row, name)) is Str
                    || cell(row, name) is Missing
        }),
{
    lemma_its_cells();
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$source");
    reveal_strlit("index");
    reveal_strlit("a");
    reveal_strlit("x");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    assert("$time"@[0] == '$' && "$arrived"@[0] == '$' && "$id"@[0] == '$' && "$source"@[0] == '$');
    assert("$time"@.len() == 5 && "$arrived"@.len() == 8 && "$id"@.len() == 3 && "$source"@.len()
        == 7 && "index"@.len() == 5 && "a"@.len() == 1 && "x"@.len() == 1 && "_time"@.len() == 5
        && "_indextime"@.len() == 10);
    assert("_time"@[0] == '_' && "index"@[0] == 'i');
    let row = event_row(its_event());
    assert forall|name: Text| #[trigger] as_map(row).contains_key(name) implies is_flat(
        one(as_map(row)[name]),
    ) by {
        let v = as_map(row)[name];
        assert(v is Str || v is Time);
        assert(listed(one(v)) == seq![v]);
    }
}

/// The row of the event is one of Splunk's, whatever is asked of it.
#[verifier::spinoff_prover]
proof fn lemma_its_row(w: World, of: Whole)
    requires
        w.run == its_run(),
    ensures
        is_row(ground(w), of, of_events(), event_row(its_event())),
{
    lemma_its_columns();
    let row = event_row(its_event());
    let on = on_row(asks_of(ground(w), of), of_events(), row);
    assert forall|at: Text| #[trigger]
        read(on, at) == one(cell(row, at)) && is_flat(read(on, at)) by {
        lemma_reads_itself(row, at);
    }
    assert forall|name: Text| true implies !(#[trigger] read(on, column_of(name)) is Time) && !(
    read(on, column_of(name)) is List) by {
        lemma_column_of(name, name);
    }
    assert(laid_out(on)) by {
        assert forall|name: Text|
            !on.cols.known.contains_key(name) implies super::meaning::can_hold(
            super::table::Column { kind: super::table::Kind::Text, list: true, evaluated: false },
            #[trigger] read(on, column_of(name)),
        ) by {
            let v = read(on, column_of(name));
            assert(listed(v) == seq![v]);
        }
    }
    assert(fields_as_splunk(on)) by {
        assert forall|name: Text|
            super::expression::as_splunk_holds(#[trigger] field(on, name)) by {
            let at = place_of(on.cols, name);
            assert(field(on, name) == read(on, at));
            assert(read(on, at) == one(cell(row, at)));
        }
    }
}

// ---- The premises
/// A text that begins with a letter is no number.
#[verifier::spinoff_prover]
proof fn lemma_a_word(s: Text)
    requires
        s.len() > 0,
        'a' <= s[0] <= 'z',
    ensures
        number_of(s) is None,
{
    assert(unsigned(s) == s);
    assert(leading(s) == 0);
    assert(s.skip(0) =~= s);
}

/// A word of small letters is heard of any field.
proof fn lemma_heard_word(on: On, name: Text, s: Text)
    requires
        s == "main"@ || s == "b"@,
    ensures
        heard_value(on, name, s),
{
    reveal_strlit("main");
    reveal_strlit("b");
    reveal_with_fuel(bare_free, 6);
    reveal_with_fuel(read_word, 2);
    assert(inside(s) == s);
    assert(s.len() > 0 && (s[0] == 'm' || s[0] == 'b'));
    assert(code_said(s)[0] == s[0]);
    lemma_a_word(code_said(s));
}

/// Neither field is a word of the window.
#[verifier::spinoff_prover]
proof fn lemma_no_window()
    ensures
        !terms::window_word("index"@),
        !terms::window_word("a"@),
{
    reveal_strlit("index");
    reveal_strlit("a");
    assert("index"@.len() == 5 && "a"@.len() == 1);
    reveal_strlit("earliest");
    reveal_strlit("latest");
    reveal_strlit("_index_earliest");
    reveal_strlit("_index_latest");
    reveal_strlit("starttime");
    reveal_strlit("endtime");
    reveal_strlit("timeformat");
    reveal_strlit("starttimeu");
    reveal_strlit("endtimeu");
    reveal_strlit("daysago");
    reveal_strlit("hoursago");
    reveal_strlit("minutesago");
    reveal_strlit("monthsago");
    reveal_strlit("startdaysago");
    reveal_strlit("starthoursago");
    reveal_strlit("startminutesago");
    reveal_strlit("startmonthsago");
    reveal_strlit("enddaysago");
    reveal_strlit("endhoursago");
    reveal_strlit("endminutesago");
    reveal_strlit("endmonthsago");
    reveal_strlit("searchtimespandays");
    reveal_strlit("searchtimespanhours");
    reveal_strlit("searchtimespanminutes");
    reveal_strlit("searchtimespanmonths");
}

/// Something is said of the first stage, whatever its window, and only the words of a window
/// that stand beside its terms set one.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_its_terms(of: Search)
    requires
        has_its_terms(of),
    ensures
        told_first(of),
        (forall|i: int|
            0 <= i < of.times@.len() ==> terms::known_word((#[trigger] of.times@[i]).word@))
            ==> !terms::window_replaced(of),
{
    lemma_no_window();
    let asked = of.terms->0;
    let parts = match asked.asks {
        Asks::All(parts) => parts,
        _ => arbitrary(),
    };
    assert forall|i: int| 0 <= i < parts@.len() implies no_rows(#[trigger] parts@[i])
        && reader_marks(parts@[i]) by {
        assert(i == 0 || i == 1);
    }
    assert forall|i: int| 0 <= i < parts@.len() implies !terms::somewhere(
        #[trigger] parts@[i],
        |part: Asked| terms::sets_window(part),
    ) by {
        assert(i == 0 || i == 1);
    }
    assert(!terms::sets_window(asked));
}

/// The first stage sets no window, and its terms are heard of every row.
#[verifier::spinoff_prover]
proof fn lemma_first_heard(on: On, of: Search)
    requires
        is_first(of),
        on.now == its_now(),
    ensures
        told_first(of),
        !terms::window_fails(on, of, false),
        forall|g: crate::told::plans::Ground| #[trigger] window_ready(g, on, of),
        forall|g: crate::told::plans::Ground| #[trigger] terms_ready(g, on, of),
{
    lemma_no_window();
    lemma_heard_word(on, "index"@, "main"@);
    lemma_heard_word(on, "a"@, "b"@);
    let asked = of.terms->0;
    let parts = match asked.asks {
        Asks::All(parts) => parts,
        _ => arbitrary(),
    };
    lemma_its_terms(of);
    reveal_with_fuel(terms::counting, 1);
    assert(terms::window_from(on, of, false) is None);
    assert(terms::window_to(on, of, false) is None);
    assert forall|cuts: Map<Text, Text>, w: World| #[trigger]
        heard_asked(cuts, on, w, asked, false) by {
        assert forall|i: int| 0 <= i < parts@.len() implies heard_asked(
            cuts,
            on,
            w,
            #[trigger] parts@[i],
            false,
        ) by {
            assert(i == 0 || i == 1);
        }
    }
}

/// The second stage is told of, whatever is known of the columns.
#[verifier::spinoff_prover]
proof fn lemma_second_told(cols: super::meaning::Layout, of: Expr)
    requires
        is_second(of),
    ensures
        super::staged::told_where(cols, of),
{
    reveal(told_covered);
    reveal_strlit("x");
    reveal_with_fuel(checked, 2);
    reveal_with_fuel(super::expression::is_covered, 2);
    assert(!"x"@.contains('.'));
}

/// It looks at nothing that is out of reach.
#[verifier::spinoff_prover]
proof fn lemma_second_reached(of: Expr)
    requires
        is_second(of),
    ensures
        forall|on: On| #[trigger] told_reach(on, of),
{
    reveal(told_reach);
    reveal_with_fuel(super::expression::reach::in_reach, 2);
}

/// Something is said of each stage, whatever the lowering and its tables are.
proof fn check_told(was: Lowering, of: Pipeline)
    requires
        is_it_within(of),
    ensures
        told_whole(was, of),
{
    assert forall|walk: Seq<(Lowering, super::table::Table)>|
        walk.len() == of.stages@.len() && #[trigger] follows(was, of, walk) implies told_walk(
        of,
        walk,
    ) by {
        assert forall|i: int| 0 <= i < walk.len() implies told_at(
            (#[trigger] walk[i]).0,
            walk[i].1,
            of.stages@[i],
            i == 0,
        ) by {
            if i == 0 {
                if let Does::Search(Some(search)) = of.stages@[0].does {
                    lemma_its_terms(search);
                }
            } else {
                assert(i == 1);
                if let Does::Where(Some(c)) = of.stages@[1].does {
                    lemma_second_told(super::flows::cols_of(walk[i].1), c);
                }
            }
        }
    }
}

/// So it is whatever it begins with.
pub(in crate::spl) proof fn check_told_any(of: Pipeline)
    requires
        is_it_within(of),
    ensures
        told_any(of),
{
    assert forall|was: Lowering| #[trigger] fresh(was, of) implies told_whole(was, of) by {
        check_told(was, of);
    }
}

/// The second stage looks at nothing out of reach, whatever rows it is given.
#[verifier::spinoff_prover]
proof fn lemma_stage_reached(
    s: super::meaning::stages::Searched,
    cols: super::meaning::Layout,
    of: super::plain::Stage,
    rows: Seq<Record>,
)
    requires
        of.does matches Does::Where(Some(condition)) && is_second(condition),
    ensures
        forall|i: int| 0 <= i < rows.len() ==> in_reach(s, cols, of, #[trigger] rows[i]),
        table_in_reach(s, cols, of, rows),
{
    if let Does::Where(Some(condition)) = of.does {
        lemma_second_reached(condition);
    }
}

/// The run is within what the first stage is proved for.
#[verifier::spinoff_prover]
proof fn lemma_first_ready(g: crate::told::plans::Ground, whole: Whole, of: Search)
    requires
        is_first(of),
        g.run == its_run(),
    ensures
        first_ready(g, whole, of),
        !terms::window_fails(on_row(asks_of(g, whole), of_events(), Seq::empty()), of, false),
{
    hide(window_ready);
    hide(terms_ready);
    hide(terms::window_fails);
    let s = asks_of(g, whole);
    lemma_first_heard(on_row(s, of_events(), Seq::empty()), of);
    lemma_first_heard(on_row(s, of_events(), event_row(its_event())), of);
}

/// The window is none that Splunk refuses.
#[verifier::spinoff_prover]
proof fn lemma_its_window(s: super::meaning::stages::Searched, of: Pipeline)
    requires
        of.stages@.len() > 0,
        of.stages@[0].does matches Does::Search(Some(search)) && !terms::window_fails(
            on_row(s, of_events(), Seq::empty()),
            search,
            false,
        ),
    ensures
        !fails(s, of),
{
    hide(terms::window_fails);
}

/// The rows that the first stage gives are within reach of the second.
#[verifier::spinoff_prover]
proof fn lemma_its_rows(
    s: super::meaning::stages::Searched,
    of: Pipeline,
    n: nat,
    f: super::meaning::stages::Flow,
)
    requires
        of.stages@.len() == 2,
        of.stages@[1].does matches Does::Where(Some(condition)) && is_second(condition),
        0 < n < 2,
    ensures
        forall|i: int|
            0 <= i < f.rows.len() ==> in_reach(
                s,
                f.cols,
                of.stages@[n as int],
                #[trigger] f.rows[i],
            ),
        table_in_reach(s, f.cols, of.stages@[n as int], f.rows),
{
    hide(in_reach);
    hide(table_in_reach);
    hide(is_second);
    assert(n == 1);
    lemma_stage_reached(s, f.cols, of.stages@[1], f.rows);
}

/// The run is within what the first stage is proved for.
#[verifier::spinoff_prover]
proof fn lemma_its_first(g: crate::told::plans::Ground, whole: Whole, of: Pipeline)
    requires
        is_it(of),
        g.run == its_run(),
    ensures
        first_within(g, whole, of.stages@[0]),
        !fails(asks_of(g, whole), of),
{
    hide(fails);
    hide(is_first);
    hide(is_second);
    hide(first_ready);
    hide(asks_of);
    hide(terms::window_fails);
    hide(its_run);
    if let Does::Search(Some(search)) = of.stages@[0].does {
        lemma_first_ready(g, whole, search);
        lemma_its_window(asks_of(g, whole), of);
    }
}

/// The run is within what the second stage is proved for.
#[verifier::spinoff_prover]
proof fn lemma_its_later(g: crate::told::plans::Ground, whole: Whole, of: Pipeline)
    requires
        is_it(of),
    ensures
        later_within(g, whole, of),
{
    hide(run);
    hide(in_reach);
    hide(table_in_reach);
    hide(is_first);
    hide(is_second);
    hide(asks_of);
    hide(super::flows::rows_in);
    let s = asks_of(g, whole);
    assert forall|n: nat, f: super::meaning::stages::Flow| #[trigger]
        run(s, of, n, f) && 0 < n < of.stages@.len() && super::flows::rows_in(g, whole, f) implies {
        &&& forall|i: int|
            0 <= i < f.rows.len() ==> in_reach(
                s,
                f.cols,
                of.stages@[n as int],
                #[trigger] f.rows[i],
            )
        &&& table_in_reach(s, f.cols, of.stages@[n as int], f.rows)
    } by {
        lemma_its_rows(s, of, n, f);
    }
}

/// The run is within what each stage is proved for, and its window is none that Splunk refuses.
#[verifier::spinoff_prover]
proof fn lemma_its_ready(g: crate::told::plans::Ground, whole: Whole, of: Pipeline)
    requires
        is_it(of),
        g.run == its_run(),
    ensures
        ready(g, whole, of),
        !fails(asks_of(g, whole), of),
{
    hide(first_within);
    hide(later_within);
    hide(fails);
    hide(asks_of);
    hide(is_it);
    hide(its_run);
    lemma_its_first(g, whole, of);
    lemma_its_later(g, whole, of);
}

/// Some environment answers as Splunk does, in the zone UTC and with no file.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_some_env(m: Module) -> (e: Env)
    ensures
        admits(m, its_env(e)),
        super::meaning::values::known::answers_as_splunk(its_env(e)),
        super::expression::answers_no_span(its_env(e)),
{
    check_some_environment(m);
    choose|e: Env|
        admits(m, e) && #[trigger] super::meaning::values::known::answers_as_splunk(e)
            && super::expression::answers_no_span(e)
}

/// The run is one of Splunk's.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_its_splunk(w: World, e: Env)
    requires
        w.run == its_run(),
        w.env == its_env(e),
        super::meaning::values::known::answers_as_splunk(w.env),
        super::expression::answers_no_span(w.env),
    ensures
        as_splunk(ground(w)),
{
    hide(is_row);
    hide(super::meaning::values::known::answers_as_splunk);
    hide(super::expression::answers_no_span);
    let g = ground(w);
    assert forall|i: int, of: Whole| 0 <= i < g.run.events.len() implies #[trigger] is_row(
        g,
        of,
        of_events(),
        event_row(g.run.events[i]),
    ) by {
        lemma_its_row(w, of);
    }
}

/// What is known of the run is so of its ground.
#[verifier::spinoff_prover]
proof fn lemma_its_ground(w: World, whole: Whole, of: Pipeline)
    requires
        is_it(of),
        w.run == its_run(),
    ensures
        ready(ground(w), whole, of),
        !fails(asks_of(ground(w), whole), of),
{
    hide(ready);
    hide(fails);
    hide(asks_of);
    hide(is_it);
    hide(its_run);
    let g = ground(w);
    assert(g.run == its_run());
    lemma_its_ready(g, whole, of);
}

/// Some run meets what the theorem takes for granted, for any module that spells its
/// tokenizers: it is one of Splunk's, within what each stage is proved for, with the event in
/// its window.
#[verifier::spinoff_prover]
proof fn check_some_run(m: Module, whole: Whole, of: Pipeline)
    requires
        is_it(of),
    ensures
        exists|w: World|
            {
                &&& w.module == m
                &&& w.left >= m.plans.dom().len()
                &&& w.run == its_run()
                &&& admits(m, w.env)
                &&& as_splunk(ground(w))
                &&& #[trigger] ready(ground(w), whole, of)
                &&& !fails(asks_of(ground(w), whole), of)
            },
{
    hide(ready);
    hide(fails);
    hide(is_row);
    hide(is_it);
    hide(asks_of);
    hide(admits);
    hide(as_splunk);
    hide(ground);
    hide(its_run);
    hide(its_env);
    hide(super::meaning::values::known::answers_as_splunk);
    hide(super::expression::answers_no_span);
    let e = lemma_some_env(m);
    let w = World { module: m, env: its_env(e), run: its_run(), left: m.plans.dom().len() };
    assert(admits(m, w.env));
    lemma_its_splunk(w, e);
    lemma_its_ground(w, whole, of);
}

} // verus!

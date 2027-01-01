//! What is said of a `tstats` is said of some: `told_tstats` has `tstats count where index=main
//! a=b by x`, with `fillnull_value="N/A"` or without, and `tstats count min(_time) as firstTime
//! max(_time) as lastTime where index=main a=b by x`, and the run of [`covers_whole`](super::covers_whole), with its one event, is within
//! what that is proved for.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Reply};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{admits, may_answer, must_agree};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Module;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::event_row;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::begun::{first_ready, terms_ready};
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::counted::is_plain_item;
#[cfg(verus_keep_ghost)]
use super::counted_said::{most_values, texts_found, told_groups};
#[cfg(verus_keep_ghost)]
use super::counted_table::{all_ready, few_texts};
#[cfg(verus_keep_ghost)]
use super::counted_tests::rows_reached;
#[cfg(verus_keep_ghost)]
use super::covers_stats::{is_count, lemma_its_count};
#[cfg(verus_keep_ghost)]
use super::covers_whole::{
    is_first, its_event, its_now, its_run, lemma_first_ready, lemma_its_terms,
};
#[cfg(verus_keep_ghost)]
use super::flows::asks_of;
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{at, option_says};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    Asked, Function, Of, all_asked, asked, function, held_in, names_of, read_of, said_again,
    texts_in, tstats_has, tstats_reads, values_of,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Searched, of_events, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::values::known;
#[cfg(verus_keep_ghost)]
use super::meaning::{On, known_of, terms};
#[cfg(verus_keep_ghost)]
use super::plain::{Item, Reads, Search, Stage, Tstats};
#[cfg(verus_keep_ghost)]
use super::tallied::{
    events_ready, filling, is_answered, is_one, lemma_event_cells, quiet, says_summarised,
    source_of, tally_ready, told_tstats, window_ready,
};
#[cfg(verus_keep_ghost)]
use super::tallied_fill::{fill_ready, reads_no_key};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

verus! {

/// Whether an item is this function of `_time` under a name.
pub(in crate::spl) open spec fn is_of_time(item: Item, word: Text, name: Text) -> bool {
    &&& item.same is Some
    &&& item.asks matches Some(a) && {
        &&& a.function@ == word
        &&& a.of matches Some(Reads::Name(_, field)) && field@ == "_time"@
        &&& a.alias matches Some(alias) && alias@ == name
    }
}

/// `count min(_time) as firstTime max(_time) as lastTime`.
pub(in crate::spl) open spec fn with_times(items: Seq<Item>) -> bool {
    &&& items.len() == 3
    &&& is_count(items[0])
    &&& is_of_time(items[1], "min"@, "firstTime"@)
    &&& is_of_time(items[2], "max"@, "lastTime"@)
}

/// What is asked there: each of the rows or of their times, and none a sum.
spec fn asks_times(asks: Seq<Asked>) -> bool {
    forall|j: int|
        0 <= j < asks.len() ==> !((#[trigger] asks[j]).function is Sum) && (asks[j].of is Rows
            || asks[j].of == Of::Field("_time"@))
}

/// Whether a stage is `tstats count where index=main a=b by x`, or that with the first and the
/// last time, of a data model or not, with `summariesonly=t` or without, and with a text in
/// `fillnull_value` or without.
pub(in crate::spl) open spec fn is_it(of: Stage, tstats: Tstats) -> bool {
    &&& quiet(of)
    &&& !tstats.has_macro && !(tstats.source is Other) && is_one(source_of(tstats))
    &&& tstats.terms matches Some(search) && is_first(search)
    &&& tstats.items@.len() == 1 && is_count(tstats.items@[0]) || with_times(tstats.items@)
    &&& filling(of) matches Some(v) ==> v.len() > 0
    &&& tstats.by matches Some(by) && texts_of(by@) == seq!["x"@]
}

/// What a function of `_time` asks.
#[verifier::spinoff_prover]
proof fn lemma_a_time(item: Item, word: Text, name: Text)
    requires
        is_of_time(item, word, name),
        word == "min"@ || word == "max"@,
        name == "firstTime"@ || name == "lastTime"@,
    ensures
        is_plain_item(item),
        ({
            let a = asked(item)->0;
            &&& a.name == name && a.of == Of::Field("_time"@)
            &&& a.function == if word == "min"@ {
                Function::Least
            } else {
                Function::Greatest
            }
        }),
{
    hide(function);
    reveal_strlit("_time");
    reveal_strlit("min");
    reveal_strlit("max");
    reveal_strlit("firstTime");
    reveal_strlit("lastTime");
    assert("min"@[1] != "max"@[1]);
    super::counted::lemma_words();
}

/// What the items ask.
#[verifier::spinoff_prover]
proof fn lemma_its_asks(items: Seq<Item>)
    requires
        items.len() == 1 && is_count(items[0]) || with_times(items),
    ensures
        forall|i: int| 0 <= i < items.len() ==> is_plain_item(#[trigger] items[i]),
        ({
            let all = all_asked(items);
            &&& all.len() == items.len()
            &&& all[0].name == "count"@ && all[0].function is Count && all[0].of is Rows
            &&& all.len() == 3 || all.len() == 1
            &&& all.len() == 3 ==> {
                &&& all[1].name == "firstTime"@ && all[1].function is Least
                &&& all[2].name == "lastTime"@ && all[2].function is Greatest
                &&& all[1].of == Of::Field("_time"@) && all[2].of == Of::Field("_time"@)
            }
        }),
{
    hide(is_plain_item);
    hide(is_count);
    hide(is_of_time);
    hide(asked);
    lemma_its_count(items.take(1));
    assert(items.take(1)[0] == items[0]);
    assert(all_asked(items)[0] == all_asked(items.take(1))[0]);
    if items.len() == 3 {
        reveal_strlit("min");
        reveal_strlit("max");
        assert("min"@[1] != "max"@[1]);
        lemma_a_time(items[1], "min"@, "firstTime"@);
        lemma_a_time(items[2], "max"@, "lastTime"@);
        assert(all_asked(items)[1] == asked(items[1])->0);
        assert(all_asked(items)[2] == asked(items[2])->0);
    }
}

/// They are such as the command is proved of.
#[verifier::spinoff_prover]
proof fn lemma_its_items(items: Seq<Item>)
    requires
        items.len() == 1 && is_count(items[0]) || with_times(items),
    ensures
        ({
            let (by, all) = (seq!["x"@], all_asked(items));
            &&& told_groups(of_events(), by, all)
            &&& asks_times(all) && reads_no_key(by, all)
            &&& forall|i: int| 0 <= i < items.len() ==> is_plain_item(#[trigger] items[i])
            &&& forall|i: int| 0 <= i < all.len() ==> !#[trigger] said_again(all, i)
            &&& forall|i: int| 0 <= i < all.len() ==> tstats_has(#[trigger] all[i])
        }),
{
    hide(known);
    hide(is_plain_item);
    hide(all_asked);
    lemma_its_asks(items);
    lemma_told_asks(all_asked(items));
}

#[verifier::spinoff_prover]
proof fn lemma_told_asks(all: Seq<Asked>)
    requires
        all.len() == 3 || all.len() == 1,
        all[0].name == "count"@ && all[0].function is Count && all[0].of is Rows,
        all.len() == 3 ==> {
            &&& all[1].name == "firstTime"@ && all[1].function is Least
            &&& all[2].name == "lastTime"@ && all[2].function is Greatest
            &&& all[1].of == Of::Field("_time"@) && all[2].of == Of::Field("_time"@)
        },
    ensures
        told_groups(of_events(), seq!["x"@], all),
        asks_times(all),
        reads_no_key(seq!["x"@], all),
        forall|i: int| 0 <= i < all.len() ==> !#[trigger] said_again(all, i),
        forall|i: int| 0 <= i < all.len() ==> tstats_has(#[trigger] all[i]),
{
    hide(known);
    reveal_strlit("x");
    reveal_strlit("count");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    reveal_strlit("firstTime");
    reveal_strlit("lastTime");
    let (cols, by) = (of_events(), seq!["x"@]);
    assert("x"@.len() == 1 && "_time"@.len() == 5 && "_indextime"@.len() == 10);
    assert("firstTime"@.len() == 9 && "lastTime"@.len() == 8 && "count"@.len() == 5);
    assert(by[0] == "x"@ && by.no_duplicates());
    assert(!(known_of(cols, by[0]).kind is Time));
    if all.len() == 1 {
        assert(names_of(all) =~= seq!["count"@]);
    } else {
        assert(names_of(all) =~= seq!["count"@, "firstTime"@, "lastTime"@]);
    }
}

/// Something is said of it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn check_told(of: Stage, tstats: Tstats)
    requires
        is_it(of, tstats),
    ensures
        told_tstats(of, tstats),
{
    hide(known);
    hide(is_plain_item);
    hide(is_count);
    hide(super::meaning::stages::statistics::asked);
    hide(super::begun::told_first);
    hide(told_groups);
    hide(tstats_has);
    hide(said_again);
    hide(reads_no_key);
    reveal(told_tstats);
    lemma_its_items(tstats.items@);
    lemma_its_terms(tstats.terms->0);
}

/// Its window is the run's.
#[verifier::spinoff_prover]
proof fn lemma_its_window(on: On, of: Search)
    requires
        is_first(of),
        on.now == its_now(),
    ensures
        window_ready(on, of),
{
    lemma_its_terms(of);
    reveal_with_fuel(terms::counting, 1);
    assert(!terms::window_replaced(of));
    assert(terms::window_from(on, of, true) is None);
    assert(terms::window_to(on, of, true) is None);
}

/// Of one row or none there is no more than what a module holds.
#[verifier::spinoff_prover]
proof fn lemma_few_rows(s: Searched, asks: Seq<Asked>, rows: Seq<Record>, j: int)
    requires
        asks_times(asks),
        0 <= j < asks.len(),
        rows.len() <= 1,
        rows.len() == 1 ==> at(rows[0], "$time"@) is Time,
    ensures
        texts_found(s, of_events(), rows, asks[j].of).len() <= most_values(),
{
    let of = asks[j].of;
    let items = held_in(s, of_events(), rows, of);
    reveal_with_fuel(held_in, 2);
    if rows.len() == 1 {
        let v = read_of(s, of_events(), rows.last(), of);
        assert(rows.drop_last() =~= Seq::empty());
        if of is Field {
            assert(v == at(rows[0], "$time"@));
            assert(v is Time);
            assert(values_of(v).len() == 1);
        }
    }
    assert(items.len() <= 1);
    let some = |x: Value| super::meaning::terms::text_of(x) is Some;
    reveal_with_fuel(Seq::filter, 2);
    assert(items.filter(some).len() <= 1) by {
        if items.len() == 1 {
            assert(items.drop_last() =~= Seq::empty());
        }
    }
    let texts = texts_in(items);
    assert(texts.len() <= 1);
    texts.lemma_cardinality_of_set();
}

/// Nor is anything summed, so that all is ready, filled or not.
#[verifier::spinoff_prover]
proof fn lemma_reads_times(s: Searched, by: Seq<Text>, asks: Seq<Asked>, rows: Seq<Record>)
    requires
        asks_times(asks),
        rows.len() <= 1,
        rows.len() == 1 ==> at(rows[0], "$time"@) is Time,
    ensures
        few_texts(s, of_events(), asks, rows),
        all_ready(s, of_events(), by, asks, rows),
        rows_reached(s, of_events(), asks, rows),
        forall|v: Text| #[trigger] fill_ready(s, by, asks, rows, v),
{
    hide(held_in);
    hide(texts_found);
    hide(super::counted_sums::sum_fits);
    assert forall|j: int| 0 <= j < asks.len() implies texts_found(
        s,
        of_events(),
        rows,
        (#[trigger] asks[j]).of,
    ).len() <= most_values() by {
        lemma_few_rows(s, asks, rows, j);
    }
}

/// The run has one event, which has a time.
#[verifier::spinoff_prover]
proof fn lemma_one_event(
    g: Ground,
    whole: Whole,
    tstats: Tstats,
    some: bool,
    rows: Seq<Record>,
    places: Seq<int>,
)
    requires
        g.run == its_run(),
        tstats_reads(asks_of(g, whole), tstats, some, rows, places),
    ensures
        rows.len() <= 1,
        rows.len() == 1 ==> at(rows[0], "$time"@) is Time,
{
    let s = asks_of(g, whole);
    assert(s.events.len() == 1);
    if places.len() > 1 {
        assert(places[0] == places[1]);
    }
    if rows.len() == 1 {
        lemma_event_cells(its_event());
        assert(s.events[places[0]] == event_row(its_event()));
    }
}

/// The run is within what it is proved for.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn check_ready(g: Ground, whole: Whole, of: Stage, tstats: Tstats)
    requires
        is_it(of, tstats),
        g.run == its_run(),
        option_says(of, "summariesonly"@) ==> is_answered(g.env, event_row(its_event())),
    ensures
        tally_ready(g, whole, of, tstats),
{
    hide(few_texts);
    hide(all_ready);
    hide(rows_reached);
    hide(terms_ready);
    hide(window_ready);
    hide(is_first);
    hide(is_count);
    hide(super::meaning::stages::statistics::asked);
    hide(tstats_reads);
    hide(quiet);
    hide(is_answered);
    hide(told_groups);
    hide(asks_times);
    hide(reads_no_key);
    hide(tstats_has);
    hide(said_again);
    hide(fill_ready);
    hide(with_times);
    let s = asks_of(g, whole);
    let search = tstats.terms->0;
    lemma_first_ready(g, whole, search);
    lemma_its_window(on_row(s, of_events(), Seq::empty()), search);
    lemma_its_window(on_row(s, of_events(), event_row(its_event())), search);
    assert(events_ready(g, whole, search)) by {
        assert forall|i: int| 0 <= i < g.run.events.len() implies {
            let on = on_row(s, of_events(), event_row(#[trigger] g.run.events[i]));
            window_ready(on, search) && terms_ready(g, on, search)
        } by {
            assert(g.run.events[i] == its_event());
        }
    }
    let some = option_says(of, "summariesonly"@);
    let asks = all_asked(tstats.items@);
    lemma_its_items(tstats.items@);
    assert(texts_of(tstats.by->0@) == seq!["x"@]);
    assert forall|rows: Seq<Record>, places: Seq<int>| #[trigger]
        tstats_reads(s, tstats, some, rows, places) implies few_texts(s, of_events(), asks, rows)
        && rows_reached(s, of_events(), asks, rows) && match filling(of) {
        None => all_ready(s, of_events(), texts_of(tstats.by->0@), asks, rows),
        Some(v) => fill_ready(s, texts_of(tstats.by->0@), asks, rows, v),
    } by {
        lemma_one_event(g, whole, tstats, some, rows, places);
        lemma_reads_times(s, texts_of(tstats.by->0@), asks, rows);
    }
}

/// A stage without an option is one of them, and reads the events.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn check_bare(of: Stage, tstats: Tstats)
    requires
        of.options@.len() == 0,
        tstats.source is Events,
    ensures
        quiet(of),
        is_one(source_of(tstats)),
        !option_says(of, "summariesonly"@),
        filling(of) is None,
{
    reveal_strlit("events");
}

/// So is one with `fillnull_value="N/A"` alone.
#[verifier::spinoff_prover]
proof fn check_filled(of: Stage)
    requires
        of.options@.len() == 1,
        !of.options@[0].joins,
        of.options@[0].name@ == "fillnull_value"@,
        of.options@[0].value@ == "N/A"@,
    ensures
        quiet(of),
        filling(of) == Some("N/A"@),
        "N/A"@.len() > 0,
        !option_says(of, "summariesonly"@),
{
    reveal_strlit("N/A");
    reveal_strlit("fillnull_value");
    reveal_strlit("summariesonly");
    let few = seq![
        "summariesonly"@,
        "allow_old_summaries"@,
        "local"@,
        "include_reduced_buckets"@,
        "chunk_size"@,
        "fillnull_value"@,
    ];
    assert(few[5] == "fillnull_value"@);
    assert(few.contains(of.options@[0].name@));
}

/// What a host does by itself, where it says of each event the same of its summary.
spec fn with_summaries(e: Env, v: Value) -> Env {
    Env {
        boxes: |ask: Ask|
            if ask.call.name == "summariesonly"@ && ask.call.holds is None {
                Reply::Gives(v)
            } else {
                (e.boxes)(ask)
            },
        ..e
    }
}

/// A host that answers for a module may say so of every event.
#[verifier::spinoff_prover]
proof fn check_answered(m: Module, e: Env, v: Value, row: Record)
    requires
        admits(m, e),
    ensures
        admits(m, with_summaries(e, v)),
        is_answered(with_summaries(e, v), row),
{
    let to = with_summaries(e, v);
    assert forall|a: Ask, b: Ask|
        #![trigger (to.boxes)(a), (to.boxes)(b)]
        must_agree(a, b) implies (to.boxes)(a) == (to.boxes)(b) by {
        assert((e.boxes)(a) == (e.boxes)(b));
    }
    assert forall|a: Ask| #[trigger] (to.boxes)(a) matches Reply::Gives(u) implies may_answer(
        m,
        a.call.holds,
        (to.boxes)(a)->Gives_0,
    ) by {
        let had = (e.boxes)(a);
    }
    assert(says_summarised(to, row, v));
}

} // verus!

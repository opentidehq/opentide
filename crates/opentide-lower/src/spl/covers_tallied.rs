//! What is said of a `tstats` is said of some: `told_tstats` has `tstats count where index=main
//! a=b by h`, and the run of [`covers_whole`](super::covers_whole), with its one event, is within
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
use super::counted_said::told_groups;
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
use super::meaning::stages::rows::option_says;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    Asked, Of, all_asked, held_in, names_of, said_again, texts_in, tstats_reads,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Searched, of_events, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::values::known;
#[cfg(verus_keep_ghost)]
use super::meaning::{On, known_of, terms};
#[cfg(verus_keep_ghost)]
use super::plain::{Search, Stage, Tstats};
#[cfg(verus_keep_ghost)]
use super::tallied::{
    events_ready, is_answered, is_one, quiet, says_summarised, source_of, tally_ready, told_tstats,
    window_ready,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

verus! {

/// Whether a stage is `tstats count where index=main a=b by h`, of a data model or not, and with
/// `summariesonly=t` or without.
pub(in crate::spl) open spec fn is_it(of: Stage, tstats: Tstats) -> bool {
    &&& quiet(of)
    &&& !tstats.has_macro && !(tstats.source is Other) && is_one(source_of(tstats))
    &&& tstats.terms matches Some(search) && is_first(search)
    &&& tstats.items@.len() == 1 && is_count(tstats.items@[0])
    &&& tstats.by matches Some(by) && texts_of(by@) == seq!["h"@]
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
    reveal(told_tstats);
    reveal_strlit("h");
    reveal_strlit("count");
    reveal_strlit("_time");
    reveal_strlit("_indextime");
    let (items, by) = (tstats.items@, seq!["h"@]);
    lemma_its_count(items);
    lemma_its_terms(tstats.terms->0);
    let all = all_asked(items);
    let cols = of_events();
    assert(names_of(all) =~= seq!["count"@]);
    assert(by[0] == "h"@ && by.no_duplicates());
    assert(!(known_of(cols, by[0]).kind is Time));
    assert(!said_again(all, 0));
    assert(told_groups(cols, by, all));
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

/// A count of the rows reads no value of them.
proof fn lemma_holds_none(s: Searched, rows: Seq<Record>)
    ensures
        held_in(s, of_events(), rows, Of::Rows) == Seq::<opentide_semantics::value::Value>::empty(),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_holds_none(s, rows.drop_last());
    }
}

/// Nor is there more in the rows than one count can hold.
#[verifier::spinoff_prover]
proof fn lemma_few_rows(s: Searched, asks: Seq<Asked>, rows: Seq<Record>)
    requires
        asks.len() == 1,
        asks[0].of is Rows,
    ensures
        few_texts(s, of_events(), asks, rows),
        rows_reached(s, of_events(), asks, rows),
{
    hide(held_in);
    lemma_holds_none(s, rows);
    assert(texts_in(Seq::empty()) =~= Seq::empty());
    assert(Seq::<Text>::empty().to_set() =~= Set::empty());
}

/// Nor is it summed.
#[verifier::spinoff_prover]
proof fn lemma_counts_rows(s: Searched, by: Seq<Text>, asks: Seq<Asked>, rows: Seq<Record>)
    requires
        asks.len() == 1,
        asks[0].of is Rows,
        asks[0].function is Count,
    ensures
        few_texts(s, of_events(), asks, rows),
        all_ready(s, of_events(), by, asks, rows),
        rows_reached(s, of_events(), asks, rows),
{
    hide(held_in);
    hide(few_texts);
    hide(rows_reached);
    hide(super::counted_sums::sum_fits);
    lemma_few_rows(s, asks, rows);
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
    lemma_its_count(tstats.items@);
    assert forall|rows: Seq<Record>, places: Seq<int>| #[trigger]
        tstats_reads(s, tstats, some, rows, places) implies few_texts(s, of_events(), asks, rows)
        && all_ready(s, of_events(), texts_of(tstats.by->0@), asks, rows) && rows_reached(
        s,
        of_events(),
        asks,
        rows,
    ) by {
        lemma_counts_rows(s, texts_of(tstats.by->0@), asks, rows);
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
{
    reveal_strlit("events");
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

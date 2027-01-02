//! That the theorem of [`super::whole`] is of searches with more than two stages: it asks of each
//! one what the stages before it make of the columns.
//!
//! The search is `index=main a=b | eval a=b | where x=1 | stats count by x`.
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Module;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::counted::stats_in_reach;
#[cfg(verus_keep_ghost)]
use super::counted_table::{all_ready, few_texts};
#[cfg(verus_keep_ghost)]
use super::counted_tests::rows_reached;
#[cfg(verus_keep_ghost)]
use super::covers_commands::check_eval;
#[cfg(verus_keep_ghost)]
use super::covers_stats::{check_count, is_count};
#[cfg(verus_keep_ghost)]
use super::covers_whole::{
    is_first, is_second, its_env, its_run, lemma_first_ready, lemma_its_splunk, lemma_its_terms,
    lemma_second_told, lemma_some_env, lemma_stage_reached,
};
#[cfg(verus_keep_ghost)]
use super::expression::reach::told_reach;
#[cfg(verus_keep_ghost)]
use super::flows::{as_splunk, asks_of, rows_in};
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::laid::{cols_at, lays_out};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::eval_layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{Asked, Of, all_asked, held_in, texts_in};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, of_events, run};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, On};
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Expr, Pipeline, Says, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::{in_reach, table_in_reach};
#[cfg(verus_keep_ghost)]
use super::whole::{
    asks_no_list, first_within, later_within, lemma_no_list, lemma_no_stream, lists_within, ready,
    stages_stop, streams, told_at, told_whole, untied_within,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground};

verus! {

// ---- The search
/// Whether a stage is `eval a=b`.
spec fn is_eval(of: Stage) -> bool {
    of.does matches Does::Eval(Some(all)) && {
        &&& all@.len() == 1
        &&& all@[0].name@ == "a"@ && !all@[0].minus
        &&& all@[0].value matches Some(x) && x.says is Field
    }
}

/// Whether a stage is `stats count by x`.
spec fn is_stats(of: Stage) -> bool {
    &&& of.name@ == "stats"@ && of.options@.len() == 0
    &&& of.does matches Does::Counts(counts) && {
        &&& !counts.has_where && counts.over@.len() == 0
        &&& counts.by matches Some(by) && texts_of(by@) == seq!["x"@]
        &&& counts.items@.len() == 1 && is_count(counts.items@[0])
    }
}

/// Whether a search is `index=main a=b | eval a=b | where x=1 | stats count by x`.
spec fn is_chain(of: Pipeline) -> bool {
    &&& of.stages@.len() == 4
    &&& of.stages@[0].does matches Does::Search(Some(search)) && is_first(search)
    &&& is_eval(of.stages@[1])
    &&& of.stages@[2].does matches Does::Where(Some(c)) && is_second(c)
    &&& is_stats(of.stages@[3])
}

/// The columns before the last stage: the one that the `eval` wrote.
#[verifier::spinoff_prover]
proof fn lemma_its_cols(of: Pipeline)
    requires
        is_chain(of),
    ensures
        cols_at(of, 1) == of_events(),
        !cols_at(of, 3).known.contains_key("x"@),
        cols_at(of, 3).elements == of_events().elements,
{
    reveal_with_fuel(cols_at, 3);
    reveal_with_fuel(eval_layout, 2);
    reveal_strlit("a");
    reveal_strlit("x");
    assert("a"@[0] != "x"@[0]);
}

/// Something is said of it, and each of its stages stops where the one before does.
#[verifier::spinoff_prover]
proof fn check_chain(of: Pipeline)
    requires
        is_chain(of),
    ensures
        told_whole(of),
        stages_stop(of, of.stages@.len()),
{
    hide(cols_at);
    hide(super::staged::told_stage);
    lemma_its_cols(of);
    assert forall|i: int| 0 <= i < of.stages@.len() implies #[trigger] told_at(of, i) by {
        if i == 0 {
            if let Does::Search(Some(search)) = of.stages@[0].does {
                lemma_its_terms(search);
            }
        } else if i == 1 {
            if let Does::Eval(Some(all)) = of.stages@[1].does {
                check_eval(cols_at(of, 1), of.stages@[1], all@);
            }
        } else if i == 2 {
            if let Does::Where(Some(c)) = of.stages@[2].does {
                lemma_second_told(cols_at(of, 2), c);
                assert(super::staged::told_stage(cols_at(of, 2), of.stages@[2])) by {
                    reveal(super::staged::told_stage);
                }
            }
        } else if let Does::Counts(counts) = of.stages@[3].does {
            check_count(cols_at(of, 3), of.stages@[3], counts.items@);
        }
    }
    assert forall|i: int| 0 < i < 3 implies lays_out(#[trigger] of.stages@[i]) by {
        assert(i == 1 || i == 2);
    }
}

// ---- The run
/// A field looks at nothing that is out of reach.
#[verifier::spinoff_prover]
proof fn lemma_field_reached(of: Expr)
    requires
        of.says is Field,
    ensures
        forall|on: On| #[trigger] told_reach(on, of),
{
    reveal(told_reach);
    reveal_with_fuel(super::expression::reach::in_reach, 2);
}

/// Nor does the `eval`, whatever rows it is given.
#[verifier::spinoff_prover]
proof fn lemma_eval_reached(s: Searched, cols: Layout, of: Stage, rows: Seq<Record>)
    requires
        is_eval(of),
    ensures
        forall|i: int| 0 <= i < rows.len() ==> in_reach(s, cols, of, #[trigger] rows[i]),
        table_in_reach(s, cols, of, rows),
{
    if let Does::Eval(Some(all)) = of.does {
        lemma_field_reached(all@[0].value->0);
        assert forall|i: int| 0 <= i < rows.len() implies in_reach(
            s,
            cols,
            of,
            #[trigger] rows[i],
        ) by {
            reveal(super::assigned::eval_in_reach);
            assert(super::assigned::eval_in_reach(s, cols, all@, rows[i]));
        }
    }
}

/// A count of the rows reads no value of them.
proof fn lemma_rows_hold_none(s: Searched, cols: Layout, rows: Seq<Record>)
    ensures
        held_in(s, cols, rows, Of::Rows) == Seq::<opentide_semantics::value::Value>::empty(),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_rows_hold_none(s, cols, rows.drop_last());
    }
}

/// Nor is there more in the rows than one count can hold.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_count_reached(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    rows: Seq<Record>,
)
    requires
        asks.len() == 1,
        asks[0].function is Count,
        asks[0].of is Rows,
    ensures
        few_texts(s, cols, asks, rows),
        rows_reached(s, cols, asks, rows),
        all_ready(s, cols, by, asks, rows),
{
    hide(held_in);
    lemma_rows_hold_none(s, cols, rows);
    assert(texts_in(Seq::empty()) =~= Seq::empty());
    assert(Seq::<Text>::empty().to_set() =~= Set::empty());
}

/// Nor does the `stats`, which counts rows alone.
#[verifier::spinoff_prover]
proof fn lemma_stats_reached(s: Searched, cols: Layout, of: Stage, rows: Seq<Record>)
    requires
        is_stats(of),
        !cols.known.contains_key("x"@),
    ensures
        forall|i: int| 0 <= i < rows.len() ==> in_reach(s, cols, of, #[trigger] rows[i]),
        table_in_reach(s, cols, of, rows),
{
    hide(few_texts);
    hide(rows_reached);
    hide(all_ready);
    hide(super::staged::told_stage);
    hide(super::meaning::stages::statistics::asked);
    hide(super::counted_hours::times_stand);
    if let Does::Counts(counts) = of.does {
        check_count(of_events(), of, counts.items@);
        assert("stats"@ != "eventstats"@) by {
            reveal_strlit("stats");
            reveal_strlit("eventstats");
            assert("stats"@.len() == 5 && "eventstats"@.len() == 10);
        }
        let all = all_asked(counts.items@);
        lemma_count_reached(s, cols, texts_of(counts.by->0@), all, rows);
        assert(super::counted_hours::times_stand(s, cols, texts_of(counts.by->0@), rows)) by {
            reveal(super::counted_hours::times_stand);
            assert("x"@ != "_time"@) by {
                reveal_strlit("x");
                reveal_strlit("_time");
                assert("x"@.len() == 1 && "_time"@.len() == 5);
            }
            assert(texts_of(counts.by->0@) == seq!["x"@]);
            assert(!(super::meaning::known_of(cols, "x"@).kind is Time));
        }
        assert(stats_in_reach(s, cols, counts, rows));
    }
}

/// What a later stage is given is within what it is proved for.
#[verifier::spinoff_prover]
proof fn lemma_chain_rows(s: Searched, of: Pipeline, n: nat, f: Flow)
    requires
        is_chain(of),
        0 < n < 4,
        f.cols == cols_at(of, n),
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
    hide(is_first);
    hide(is_second);
    hide(is_eval);
    hide(is_stats);
    hide(cols_at);
    let stage = of.stages@[n as int];
    if n == 1 {
        lemma_eval_reached(s, f.cols, stage, f.rows);
    } else if n == 2 {
        lemma_stage_reached(s, f.cols, stage, f.rows);
    } else {
        lemma_its_cols(of);
        lemma_stats_reached(s, f.cols, stage, f.rows);
    }
}

/// The run is within what the later stages are proved for.
#[verifier::spinoff_prover]
proof fn lemma_chain_later(g: Ground, whole: Whole, of: Pipeline)
    requires
        is_chain(of),
    ensures
        later_within(g, whole, of),
{
    hide(run);
    hide(in_reach);
    hide(table_in_reach);
    hide(asks_of);
    hide(rows_in);
    hide(is_first);
    hide(is_second);
    hide(is_eval);
    hide(is_stats);
    let s = asks_of(g, whole);
    assert forall|n: nat, f: Flow| #[trigger]
        run(s, of, n, f) && 0 < n < of.stages@.len() && rows_in(g, whole, f) && f.cols == cols_at(
            of,
            n,
        ) implies {
        &&& forall|i: int|
            0 <= i < f.rows.len() ==> in_reach(
                s,
                f.cols,
                of.stages@[n as int],
                #[trigger] f.rows[i],
            )
        &&& table_in_reach(s, f.cols, of.stages@[n as int], f.rows)
    } by {
        lemma_chain_rows(s, of, n, f);
    }
}

/// It asks for no `list`.
#[verifier::spinoff_prover]
proof fn lemma_chain_no_list(g: Ground, whole: Whole, of: Pipeline)
    requires
        is_chain(of),
    ensures
        lists_within(g, whole, of),
{
    hide(super::meaning::stages::statistics::asked);
    hide(is_count);
    hide(is_first);
    hide(is_second);
    hide(super::staged::told_stage);
    assert forall|n: nat| 0 < n < of.stages@.len() implies #[trigger] asks_no_list(
        of.stages@[n as int],
    ) by {
        assert(n == 1 || n == 2 || n == 3);
        if let Does::Counts(counts) = of.stages@[3].does {
            check_count(of_events(), of.stages@[3], counts.items@);
        }
    }
    lemma_no_list(g, whole, of);
}

/// It has no `streamstats`.
#[verifier::spinoff_prover]
proof fn lemma_chain_no_stream(g: Ground, whole: Whole, of: Pipeline)
    requires
        is_chain(of),
    ensures
        untied_within(g, whole, of),
{
    hide(is_first);
    hide(is_second);
    hide(is_count);
    assert("stats"@ != "streamstats"@) by {
        reveal_strlit("stats");
        reveal_strlit("streamstats");
    }
    assert forall|n: nat| 0 < n < of.stages@.len() implies !streams(
        #[trigger] of.stages@[n as int],
    ) by {
        assert(n == 1 || n == 2 || n == 3);
    }
    lemma_no_stream(g, whole, of);
}

/// The run is within what every stage is proved for.
#[verifier::spinoff_prover]
proof fn lemma_chain_ready(g: Ground, whole: Whole, of: Pipeline)
    requires
        is_chain(of),
        g.run == its_run(),
    ensures
        ready(g, whole, of),
{
    hide(later_within);
    hide(its_run);
    hide(is_first);
    hide(is_second);
    hide(is_eval);
    hide(is_stats);
    hide(super::begun::first_ready);
    if let Does::Search(Some(search)) = of.stages@[0].does {
        lemma_first_ready(g, whole, search);
    }
    lemma_chain_later(g, whole, of);
    lemma_chain_no_list(g, whole, of);
    lemma_chain_no_stream(g, whole, of);
    assert(!super::whole::has_box(of)) by {
        reveal(is_eval);
        reveal(is_stats);
        assert forall|i: int| 0 <= i < of.stages@.len() implies !super::boxed::is_boxed(
            #[trigger] of.stages@[i],
        ) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3);
        }
    }
}

/// Some run meets what the theorem takes for granted of this search, for any module.
#[verifier::spinoff_prover]
proof fn check_chain_run(m: Module, whole: Whole, of: Pipeline)
    requires
        is_chain(of),
    ensures
        exists|w: World|
            {
                &&& w.module == m
                &&& w.left >= m.plans.dom().len()
                &&& admits(m, w.env)
                &&& as_splunk(ground(w))
                &&& #[trigger] ready(ground(w), whole, of)
            },
{
    hide(ready);
    hide(admits);
    hide(as_splunk);
    hide(its_run);
    hide(its_env);
    hide(is_chain);
    let e = lemma_some_env(m);
    let w = World { module: m, env: its_env(e), run: its_run(), left: m.plans.dom().len() };
    lemma_its_splunk(w, e);
    let g = ground(w);
    assert(g.run == its_run());
    lemma_chain_ready(g, whole, of);
}

} // verus!

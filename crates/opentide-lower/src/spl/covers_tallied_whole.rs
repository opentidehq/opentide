//! That the theorem of [`super::whole`] is of searches that begin with `tstats`: its premises hold
//! together for `| tstats count where index=main a=b by x | where count>5`, one event that the
//! first stage counts, and any module that spells its tokenizers.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Module;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::covers_tallied::{check_bare, check_ready, check_told, is_it};
#[cfg(verus_keep_ghost)]
use super::covers_whole::{its_env, its_run, lemma_its_splunk, lemma_some_env};
#[cfg(verus_keep_ghost)]
use super::expression::reach::told_reach;
#[cfg(verus_keep_ghost)]
use super::expression::told_covered;
#[cfg(verus_keep_ghost)]
use super::flows::{as_splunk, asks_of, rows_in};
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::laid::cols_at;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, run};
#[cfg(verus_keep_ghost)]
use super::meaning::values::typing::checked;
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, On};
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Expr, Pipeline, Says, Sign, Source, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::{in_reach, table_in_reach};
#[cfg(verus_keep_ghost)]
use super::whole::{
    asks_no_list, later_within, lemma_no_list, lemma_no_stream, lists_within, ready, streams,
    told_at, told_whole, untied_within,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground};

verus! {

// ---- The search
/// Whether a condition is `count>5`.
spec fn is_over(of: Expr) -> bool {
    of.says matches Says::Compare(op, _, a, b) && {
        &&& op == Sign::Gt
        &&& a.says matches Says::Name(name) && name@ == "count"@
        &&& b.says matches Says::Number(number) && number@ == "5"@
    }
}

/// Whether a stage is `tstats count where index=main a=b by x`, over the events.
spec fn is_tally(of: Stage) -> bool {
    of.does matches Does::Tstats(tstats) && is_it(of, tstats) && of.options@.len() == 0
        && tstats.source is Events
}

/// Whether a search is `| tstats count where index=main a=b by x | where count>5`.
spec fn is_counted(of: Pipeline) -> bool {
    &&& of.stages@.len() == 2
    &&& is_tally(of.stages@[0])
    &&& of.stages@[1].does matches Does::Where(Some(condition)) && is_over(condition)
}

// ---- What is said of it
/// The second stage is told of, whatever is known of the columns.
#[verifier::spinoff_prover]
proof fn lemma_over_told(cols: Layout, of: Expr)
    requires
        is_over(of),
    ensures
        super::staged::told_where(cols, of),
        forall|on: On| #[trigger] told_reach(on, of),
{
    reveal(told_covered);
    reveal(told_reach);
    reveal_strlit("count");
    reveal_with_fuel(checked, 2);
    reveal_with_fuel(super::expression::is_covered, 2);
    reveal_with_fuel(super::expression::reach::in_reach, 2);
    assert(!"count"@.contains('.'));
}

/// Something is said of each stage.
#[verifier::spinoff_prover]
proof fn check_counted(of: Pipeline)
    requires
        is_counted(of),
    ensures
        told_whole(of),
{
    hide(cols_at);
    hide(is_it);
    hide(is_over);
    hide(super::staged::told_where);
    assert forall|i: int| 0 <= i < of.stages@.len() implies #[trigger] told_at(of, i) by {
        if i == 0 {
            if let Does::Tstats(tstats) = of.stages@[0].does {
                check_told(of.stages@[0], tstats);
            }
        } else {
            assert(i == 1);
            if let Does::Where(Some(condition)) = of.stages@[1].does {
                lemma_over_told(cols_at(of, 1), condition);
            }
        }
    }
}

/// It looks at nothing out of reach, whatever rows it is given.
#[verifier::spinoff_prover]
proof fn lemma_over_reached(s: Searched, cols: Layout, of: Stage, rows: Seq<Record>)
    requires
        of.does matches Does::Where(Some(condition)) && is_over(condition),
    ensures
        forall|i: int| 0 <= i < rows.len() ==> in_reach(s, cols, of, #[trigger] rows[i]),
        table_in_reach(s, cols, of, rows),
{
    if let Does::Where(Some(condition)) = of.does {
        lemma_over_told(cols, condition);
    }
}

// ---- The premises
/// The run is within what the second stage is proved for.
#[verifier::spinoff_prover]
proof fn lemma_counted_later(g: Ground, whole: Whole, of: Pipeline)
    requires
        is_counted(of),
    ensures
        later_within(g, whole, of),
        lists_within(g, whole, of),
        untied_within(g, whole, of),
{
    hide(run);
    hide(in_reach);
    hide(table_in_reach);
    hide(is_tally);
    hide(is_over);
    hide(asks_of);
    hide(rows_in);
    let s = asks_of(g, whole);
    assert forall|n: nat, f: Flow| #[trigger]
        run(s, of, n, f) && 0 < n < of.stages@.len() && rows_in(g, whole, f) implies {
        &&& forall|i: int|
            0 <= i < f.rows.len() ==> in_reach(
                s,
                f.cols,
                of.stages@[n as int],
                #[trigger] f.rows[i],
            )
        &&& table_in_reach(s, f.cols, of.stages@[n as int], f.rows)
    } by {
        assert(n == 1);
        lemma_over_reached(s, f.cols, of.stages@[1], f.rows);
    }
    assert forall|n: nat| 0 < n < of.stages@.len() implies #[trigger] asks_no_list(
        of.stages@[n as int],
    ) by {
        assert(n == 1);
    }
    lemma_no_list(g, whole, of);
    assert forall|n: nat| 0 < n < of.stages@.len() implies !streams(
        #[trigger] of.stages@[n as int],
    ) by {
        assert(n == 1);
    }
    lemma_no_stream(g, whole, of);
}

/// The run is within what each stage is proved for.
#[verifier::spinoff_prover]
proof fn lemma_counted_ready(g: Ground, whole: Whole, of: Pipeline)
    requires
        is_counted(of),
        g.run == its_run(),
    ensures
        ready(g, whole, of),
{
    hide(later_within);
    hide(is_it);
    hide(is_over);
    hide(its_run);
    hide(super::tallied::tally_ready);
    lemma_counted_later(g, whole, of);
    if let Does::Tstats(tstats) = of.stages@[0].does {
        // No option says a span, so the search is a tally.
        assert(!super::tallied::told_spans(of.stages@[0], tstats)) by {
            reveal(super::tallied::told_spans);
        }
        check_bare(of.stages@[0], tstats);
        check_ready(g, whole, of.stages@[0], tstats);
    }
    assert(!super::whole::has_box(of)) by {
        assert forall|i: int| 0 <= i < of.stages@.len() implies !super::boxed::is_boxed(
            #[trigger] of.stages@[i],
        ) by {
            assert(i == 0 || i == 1);
        }
    }
}

/// What is known of the run is so of its ground.
#[verifier::spinoff_prover]
proof fn lemma_counted_ground(w: World, whole: Whole, of: Pipeline)
    requires
        is_counted(of),
        w.run == its_run(),
    ensures
        ready(ground(w), whole, of),
{
    hide(ready);
    hide(is_counted);
    hide(its_run);
    assert(ground(w).run == its_run());
    lemma_counted_ready(ground(w), whole, of);
}

/// Some run meets what the theorem takes for granted of it, for any module that spells its
/// tokenizers: it is one of Splunk's, within what each stage is proved for, with the event in its
/// window.
#[verifier::spinoff_prover]
proof fn check_counted_run(m: Module, whole: Whole, of: Pipeline)
    requires
        is_counted(of),
    ensures
        exists|w: World|
            {
                &&& w.module == m
                &&& w.left >= m.plans.dom().len()
                &&& w.run == its_run()
                &&& admits(m, w.env)
                &&& as_splunk(ground(w))
                &&& #[trigger] ready(ground(w), whole, of)
            },
{
    hide(ready);
    hide(super::flows::is_row);
    hide(asks_of);
    hide(is_counted);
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
    lemma_counted_ground(w, whole, of);
}

} // verus!

//! What is said of a first stage that reads no event is said of some: a condition of `started`
//! or of `filed` that nothing meets fails this. Of `inputlookup f.csv | where x=1`, with a file of
//! one row that has `x=1`, some run of Splunk's meets all that the theorem of
//! [`super::whole`] takes for granted.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Run};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Module;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, with};

#[cfg(verus_keep_ghost)]
use super::cells::cell;
#[cfg(verus_keep_ghost)]
use super::covers_whole::{
    is_second, its_env, its_run, lemma_second_reached, lemma_second_told, lemma_some_env,
    lemma_stage_reached,
};
#[cfg(verus_keep_ghost)]
use super::filed::{file_in_reach, is_text_row, no_text, told_file};
#[cfg(verus_keep_ghost)]
use super::flows::{as_splunk, asks_of, rows_in};
#[cfg(verus_keep_ghost)]
use super::held::Whole;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::is_file;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, run};
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Inputlookup, Pipeline, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::{in_reach, table_in_reach};
#[cfg(verus_keep_ghost)]
use super::started::{told_made, whole_second};
#[cfg(verus_keep_ghost)]
use super::whole::{
    asks_no_list, first_within, has_box, later_within, lemma_no_list, lemma_no_stream, ready,
    streams, told_at, told_whole,
};
#[cfg(verus_keep_ghost)]
use crate::told::applied::{lemma_with_in_order, lemma_with_map};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground};
use vstd::prelude::*;

verus! {

/// `makeresults`, in a run that starts at a whole second.
proof fn check_makeresults_is_told(of: Stage, g: Ground)
    requires
        of.name@ == "makeresults"@,
        of.options@.len() == 0,
        of.does == Does::Makeresults(false),
        g.run.now == 1_700_000_000_000_000_000,
    ensures
        told_made(of),
        whole_second(g),
{
}

/// `inputlookup f.csv`, in a run whose file has no row.
proof fn check_inputlookup_is_told(of: Stage, asks: Inputlookup, s: Searched)
    requires
        of.options@.len() == 0,
        asks.terms is None,
        asks.name@ == "f.csv"@,
        (s.env.references)(asks.name@).len() == 0,
    ensures
        told_file(of, asks),
        file_in_reach(s, asks),
{
    reveal_strlit("f.csv");
    reveal_strlit(".csv");
    assert(asks.name@.subrange(1, 5) =~= ".csv"@);
    assert(is_file(asks.name@));
}

/// A file of one row, which has `x=1`.
spec fn its_file() -> Seq<Record> {
    seq![with(Seq::empty(), "x"@, Value::Str("1"@))]
}

/// `inputlookup f.csv`, in a run whose file has that row: its cells are texts, and it is in reach.
#[verifier::spinoff_prover]
proof fn check_file_of_a_row(of: Stage, asks: Inputlookup, s: Searched)
    requires
        of.options@.len() == 0,
        asks.terms is None,
        asks.name@ == "f.csv"@,
        (s.env.references)(asks.name@) == its_file(),
    ensures
        told_file(of, asks),
        file_in_reach(s, asks),
        its_file().len() == 1,
        cell(its_file()[0], "x"@) == Value::Str("1"@),
        is_text_row(its_file()[0]),
{
    reveal_strlit("f.csv");
    reveal_strlit(".csv");
    reveal_strlit("1");
    assert(asks.name@.subrange(1, 5) =~= ".csv"@);
    assert(is_file(asks.name@));
    let (none, v) = (Seq::<(Text, Value)>::empty(), Value::Str("1"@));
    let row = with(none, "x"@, v);
    lemma_with_map(none, "x"@, v);
    lemma_with_in_order(none, "x"@, v);
    assert(row =~= seq![("x"@, v)]);
    assert("1"@.len() == 1);
    assert forall|i: int, n: Text| 0 <= i < its_file().len() implies #[trigger] cell(
        its_file()[i],
        n,
    ) != no_text() by {
        assert(its_file()[i] == row);
    }
}

// ---- A whole search over a file
/// Whether a search is `| inputlookup f.csv | where x=1`.
spec fn is_looked_up(of: Pipeline) -> bool {
    &&& of.stages@.len() == 2
    &&& of.stages@[0].options@.len() == 0
    &&& of.stages@[0].does matches Does::Inputlookup(Some(asks)) && asks.terms is None && asks.name@
        == "f.csv"@
    &&& of.stages@[1].does matches Does::Where(Some(condition)) && is_second(condition)
}

/// Something is said of each of its stages.
#[verifier::spinoff_prover]
proof fn check_file_told(of: Pipeline)
    requires
        is_looked_up(of),
    ensures
        told_whole(of),
{
    assert forall|i: int| 0 <= i < of.stages@.len() implies #[trigger] told_at(of, i) by {
        if i == 0 {
            reveal_strlit("f.csv");
            reveal_strlit(".csv");
            if let Does::Inputlookup(Some(asks)) = of.stages@[0].does {
                assert(asks.name@.subrange(1, 5) =~= ".csv"@);
                assert(is_file(asks.name@));
            }
        } else {
            assert(i == 1);
            assert(!super::whole::follows_box(of, 1));
            if let Does::Where(Some(c)) = of.stages@[1].does {
                lemma_second_told(super::laid::cols_at(of, 1), c);
            }
        }
    }
}

/// A run in which the file has that row is within what each stage is proved for.
#[verifier::spinoff_prover]
proof fn lemma_file_ready(g: Ground, whole: Whole, of: Pipeline)
    requires
        is_looked_up(of),
        (g.env.references)("f.csv"@) == its_file(),
    ensures
        ready(g, whole, of),
{
    hide(run);
    hide(rows_in);
    hide(in_reach);
    hide(table_in_reach);
    hide(file_in_reach);
    hide(is_second);
    let s = asks_of(g, whole);
    assert(first_within(g, whole, of.stages@[0])) by {
        if let Does::Inputlookup(Some(asks)) = of.stages@[0].does {
            check_file_of_a_row(of.stages@[0], asks, s);
        }
    }
    assert(later_within(g, whole, of)) by {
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
            lemma_stage_reached(s, f.cols, of.stages@[1], f.rows);
        }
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
    assert(!has_box(of)) by {
        assert forall|i: int| 0 <= i < of.stages@.len() implies !super::boxed::is_boxed(
            #[trigger] of.stages@[i],
        ) by {
            assert(i == 0 || i == 1);
        }
    }
}

/// Something is said of `| inputlookup f.csv | where x=1`, and some run of Splunk's whose file has
/// one row, with `x=1`, is within what it is proved for.
#[verifier::spinoff_prover]
proof fn check_some_run_of_a_file(m: Module, whole: Whole, of: Pipeline)
    requires
        is_looked_up(of),
    ensures
        told_whole(of),
        exists|w: World|
            {
                &&& w.module == m
                &&& w.left >= m.plans.dom().len()
                &&& (w.env.references)("f.csv"@) == its_file()
                &&& admits(m, w.env)
                &&& as_splunk(ground(w))
                &&& #[trigger] ready(ground(w), whole, of)
            },
{
    hide(ready);
    hide(told_whole);
    hide(is_looked_up);
    hide(super::meaning::values::known::answers_as_splunk);
    hide(super::expression::answers_no_span);
    hide(super::flows::is_row);
    check_file_told(of);
    let e = lemma_some_env(m);
    let env = Env { references: |name: Text| its_file(), ..its_env(e) };
    let w = World {
        module: m,
        env,
        run: Run { events: Seq::empty(), ..its_run() },
        left: m.plans.dom().len(),
    };
    assert(admits(m, env)) by {
        assert(admits(m, its_env(e)));
        assert(env.boxes == its_env(e).boxes);
    }
    assert(as_splunk(ground(w))) by {
        assert(env.boxes == its_env(e).boxes);
        assert(super::meaning::values::known::answers_as_splunk(env)) by {
            reveal(super::meaning::values::known::answers_as_splunk);
        }
        assert(super::expression::answers_no_span(env)) by {
            reveal(super::expression::answers_no_span);
        }
        assert forall|name: Text, i: int|
            is_file(name) && 0 <= i < (env.references)(name).len() implies is_text_row(
            #[trigger] (env.references)(name)[i],
        ) by {
            lemma_its_file_texts();
        }
    }
    assert(ground(w).env == env);
    lemma_file_ready(ground(w), whole, of);
}

/// The cells of the file are texts.
#[verifier::spinoff_prover]
proof fn lemma_its_file_texts()
    ensures
        its_file().len() == 1,
        is_text_row(its_file()[0]),
{
    let (none, v) = (Seq::<(Text, Value)>::empty(), Value::Str("1"@));
    lemma_with_map(none, "x"@, v);
    lemma_with_in_order(none, "x"@, v);
    assert(with(none, "x"@, v) =~= seq![("x"@, v)]);
}

/// `makeresults count=3`.
proof fn check_made_count_is_told(of: Stage)
    requires
        of.name@ == "makeresults"@,
        of.options@.len() == 1,
        of.options@[0].name@ == "count"@,
        of.options@[0].value@ == "3"@,
        !of.options@[0].joins,
        of.does == Does::Makeresults(false),
    ensures
        told_made(of),
{
    reveal_strlit("3");
    reveal_with_fuel(opentide_semantics::text::leading, 3);
    reveal_with_fuel(opentide_semantics::text::digits_value, 3);
    assert("3"@ =~= seq!['3']);
}

} // verus!

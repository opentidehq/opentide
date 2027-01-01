//! `search` as a later stage: the rows that its terms hold of.
//!
//! What is proved: each term is the meaning's, asked of a stage that is not the first
//! (`terms::later_search_holds`), where a row has what the terms take for granted
//! ([`search_in_reach`]).
//!
//! Left out of what is said, by name ([`told_search`]): a term that is a subsearch.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::asked::{asked_holds, heard_asked, no_rows, part_said};
#[cfg(verus_keep_ghost)]
use super::expression::cut_free;
#[cfg(verus_keep_ghost)]
use super::flows::{
    asks_of, cols_of, flows, goes_on, grown, is_among, is_row, lemma_asked, lemma_declared,
    lemma_filtered_flow, lemma_flows_on, lemma_goes_on_same, lemma_grown_flags,
    lemma_grown_goes_on, lemma_grown_on, names,
};
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{finds, same_rows};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, command, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::terms::later_search_holds;
use super::plain::Search;
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::{given, in_reach, reached, stage_said, told_stage};
#[cfg(verus_keep_ghost)]
use super::stopped::carries;
use super::table::Table;
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::true_when;
use crate::words::Truth;

verus! {

// ---- What is said
/// Whether something is said of a `search` that is not the first stage: none of its terms is a
/// subsearch. The reader has the terms that set a window among the others there.
pub(in crate::spl) open spec fn told_search(of: Search) -> bool {
    &&& of.times@.len() == 0
    &&& of.terms matches Some(terms) ==> no_rows(terms)
}

/// Whether a row has what the terms take for granted (`asked::heard_asked`), whatever module the
/// search is asked in that has its tokenizers.
#[verifier::opaque]
pub(in crate::spl) open spec fn search_in_reach(
    s: Searched,
    cols: Layout,
    of: Search,
    row: Record,
) -> bool {
    of.terms matches Some(terms) ==> forall|cuts: Map<Text, Text>, w: World|
        admits(w.module, w.env) && super::words::spelled(cuts, s.own) ==> #[trigger] heard_asked(
            cuts,
            on_row(s, cols, row),
            w,
            terms,
            true,
        )
}

} // verus!

// ---- The code
/// A `search` that is not the first stage.
#[verus_spec(r =>
    ensures
        forall|of: Stage| #![trigger stage_said(*old(me), table, *final(me), r, of, false)]
            of.does == Does::Search(Some(*search)) ==> stage_said(*old(me), table, *final(me), r, of, false),
        told_search(*search) ==> carries(*old(me), table, *final(me), r),
)]
pub(super) fn searched(me: &mut Lowering<'_>, search: &Search, table: Table) -> Table {
    proof_decl! { let ghost (was, from) = (*me, table); }
    let (negated, loose) = (me.negated, me.loose);
    me.negated = false;
    me.loose = true;
    proof_decl! { let ghost flagged = *me; }
    proof! {
        flagged.lemma_flags(was);
        flagged.lemma_flags_kept(was);
        lemma_grown_flags(flagged, was);
    }
    let test = match &search.terms {
        Some(terms) => me.search_test(terms, &table),
        None => Predicate::literal(Truth::True),
    };
    proof_decl! { let ghost (told, read) = (test, *me); }
    me.negated = negated;
    me.loose = loose;
    let to = table.filtered(test);
    proof! {
        assert forall|of: Stage| #![trigger stage_said(was, from, *me, to, of, false)]
            of.does == Does::Search(Some(*search)) implies stage_said(was, from, *me, to, of, false) by {
            if told_search(*search) {
                me.lemma_flags(read);
                lemma_grown_flags(*me, read);
                lemma_grown_flags(flagged, flagged);
                lemma_grown_on(read, flagged, was);
                lemma_grown_on(*me, read, was);
                lemma_grown_goes_on(*me, was);
                if search.terms is None {
                    super::asked::lemma_nothing_asked(told);
                }
                lemma_searched(was, from, *me, to, flagged, of, *search, told);
            }
        }
        if told_search(*search) {
            me.lemma_flags(read);
            lemma_grown_flags(*me, read);
            lemma_grown_flags(flagged, flagged);
            lemma_grown_on(read, flagged, was);
            lemma_grown_on(*me, read, was);
            lemma_grown_goes_on(*me, was);
            super::stopped::lemma_carries_over(was, from, *me, to);
        }
    }
    to
}

verus! {

/// What the terms of a `search` are proved to say.
#[verifier::spinoff_prover]
proof fn lemma_searched(
    was: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
    flagged: Lowering,
    of: Stage,
    search: Search,
    test: Predicate,
)
    requires
        of.does == Does::Search(Some(search)),
        told_search(search),
        goes_on(me, was),
        flagged == (Lowering { loose: true, negated: false, ..was }),
        match search.terms {
            Some(terms) => part_said(flagged, me.session.cuts(), from, test, terms),
            None => forall|w: World, here: Scope| #[trigger] true_when(w, test, here, true),
        },
        to == (Table { plan: to.plan, ..from }),
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> (p matches means::Plan::Filter { input, condition }
                && says_plan(from.plan.formal(), *input) && says(test.formal(), condition)),
    ensures
        stage_said(was, from, me, to, of, false),
{
    let (whole, cols) = (was.whole(), cols_of(from));
    lemma_goes_on_same(me, was);
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(was, from, may) && reached(whole, cols, of, may) implies flows(
        me,
        to,
        given(whole, of, false, may),
    ) by {
        let holds = |g: Ground, row: Record|
            later_search_holds(on_row(asks_of(g, whole), cols, row), search);
        let more = given(whole, of, false, may);
        lemma_flows_on(me, was, from, may);
        assert(me.elements() == Map::<Text, Text>::empty()) by {
            reveal(flows);
        }
        assert forall|w: World, here: Scope|
            has_plans(w, names(me)) && is_row(ground(w), whole, cols, here.row) && is_among(
                may,
                ground(w),
                cols,
                here.row,
            ) implies #[trigger] true_when(w, test, here, holds(ground(w), here.row)) by {
            let g = ground(w);
            let s = asks_of(g, whole);
            let on = on_row(s, cols, here.row);
            let f = choose|f: Flow| #[trigger]
                may(g, f) && f.cols == cols && f.rows.contains(here.row);
            let i = choose|i: int| 0 <= i < f.rows.len() && f.rows[i] == here.row;
            assert(in_reach(s, cols, of, f.rows[i]));
            reveal(search_in_reach);
            lemma_asked(me, from, w, here);
            lemma_declared(me, w);
            flagged.lemma_flags(was);
            if let Some(terms) = search.terms {
                assert(flagged.fits(from, on, w, here));
                assert(heard_asked(me.session.cuts(), on, w, terms, true));
                assert(true_when(w, test, here, asked_holds(on, terms, true, false)));
            }
        }
        assert forall|g: Ground, f: Flow| #[trigger] may(g, f) && f.cols == cols implies more(
            g,
            Flow { rows: f.rows.filter(|row: Record| holds(g, row)), cols: f.cols },
        ) by {
            let after = Flow { rows: f.rows.filter(|row: Record| holds(g, row)), cols: f.cols };
            let s = asks_of(g, whole);
            let found = |row: Record| finds(s, f.cols, search, false, row);
            super::cells::lemma_same_filter(f.rows, |row: Record| holds(g, row), found);
            assert(same_rows(after.cols, after.rows, f.rows.filter(found)));
            assert(command(s, of, false, f, after));
        }
        lemma_filtered_flow(me, from, to, test, holds, may, more);
    }
}

} // verus!

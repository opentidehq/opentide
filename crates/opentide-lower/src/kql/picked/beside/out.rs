//! The rows that show one of each group, with the picked row and what the other aggregates may
//! say of the group, are what KQL's `summarize` allows (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #6100
use opentide_semantics::env::{Fate, Stop};
use opentide_semantics::value::{Record, Value};
use vstd::prelude::*;

use super::super::super::extended::item_value;
use super::super::super::grouped::lemma_after_is;
use super::super::super::grouped::lemma_aggregate_at;
use super::super::super::grouped::{lemma_flat_ok, lemma_given, may_say};
use super::super::super::meaning::tables::grouped::{
    aggregate_at, aggregates_of, gives_a_row, gives_several, gives_the_row, is_grouping, keys_at,
    keys_of, rows_at, shown_alike, shown_as, stop_of, summaries, summary_names,
};
use super::super::super::meaning::{Asked, Tabled};
use super::super::super::staged::{after_stage, all_fit, fits_row};
use super::super::super::tree::{Gives, Item, Stage};
use super::super::rows::*;
use super::super::{
    all_given, few_of, greatest_of, groups_rows, is_best, lemma_summaries_are, picked_by, picks_at,
    picks_from, picks_rows, shown_of, x_of,
};
use super::told::{given_each, is_made, lemma_beside_plainly, made_rows, other_at, shows_made};
use super::*;

/// Shows what a literal is, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// What each aggregate reads at each group: the values picked by, and nothing for the others,
/// which the meaning asks of no such outcomes.
spec fn read_each(t: Tabled, s: Stage, all: Seq<Record>, members: Seq<Seq<int>>) -> Seq<
    Seq<Seq<Fate<Value>>>,
> {
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let pick = the_pick(aggs);
    Seq::new(
        members.len(),
        |g: int|
            Seq::new(
                aggs.len(),
                |k: int|
                    if k == picking_at(aggs) {
                        x_fates(
                            t,
                            rows_at(all, members[g]),
                            x_of(picked_by(keys, pick), shown_of(pick)),
                        )
                    } else {
                        Seq::empty()
                    },
            ),
    )
}

/// What is picked by and named is apart, and the stage gives the row that it picks.
proof fn lemma_out_picks(keys: Seq<Item>, aggs: Seq<Item>)
    requires
        picks_beside(keys, aggs),
    ensures
        picks_rows(keys, the_pick(aggs)),
        gives_the_row(aggs),
{
    let pick = the_pick(aggs);
    let first = picked_by(keys, pick) + named_in(shown_of(pick));
    assert forall|i: int, j: int| 0 <= i < j < first.len() implies #[trigger] first[i]
        != #[trigger] first[j] by {
        assert(names_beside(keys, aggs)[i] == first[i]);
        assert(names_beside(keys, aggs)[j] == first[j]);
    }
    assert(picks_rows(keys, pick));
    lemma_gives_the_row(pick);
    let one = choose|k: int| 0 <= k < pick.len() && gives_a_row(#[trigger] pick[k]);
    assert(pick[one] == aggs[picking_at(aggs)]);
    assert(gives_a_row(aggs[picking_at(aggs)]));
}

/// The one that picks may give a group the cells of its picked row.
#[verifier::spinoff_prover]
proof fn lemma_out_picked(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    picks: Seq<int>,
    vals: Seq<Seq<Value>>,
    g: int,
)
    requires
        s.is is Summarize,
        picks_beside(keys_of(s), aggregates_of(s)),
        picks_rows(keys_of(s), the_pick(aggregates_of(s))),
        picks_from(
            t,
            picked_by(keys_of(s), the_pick(aggregates_of(s))),
            shown_of(the_pick(aggregates_of(s))),
        ),
        is_made(q, t, s, all, members, picks, vals),
        0 <= g < members.len(),
    ensures
        ({
            let (keys, aggs) = (keys_of(s), aggregates_of(s));
            let pick = the_pick(aggs);
            let by = picked_by(keys, pick);
            aggregate_at(
                q,
                t,
                s,
                rows_at(all, members[g]),
                picking_at(aggs),
                x_fates(t, rows_at(all, members[g]), x_of(by, shown_of(pick))),
                said_of(t, all[picks[g]], by, shown_of(pick)),
            )
        }),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let pick = the_pick(aggs);
    assert(pick[0] == aggs[picking_at(aggs)]);
    assert(pick_of(pick[0]) is Some);
    let e = item_value(pick[0]);
    assert(pick[0].gives == Gives::Unnamed(e));
    letters!["arg_max" "arg_min" "percentiles" "take_any" "any"];
    assert(gives_several(e));
    assert(forall|k: int| 0 <= k < members[g].len() ==> 0 <= #[trigger] members[g][k] < all.len());
    assert(is_best(
        t,
        all,
        members[g],
        picks[g],
        greatest_of(pick),
        x_of(picked_by(keys, pick), shown_of(pick)),
    ));
    lemma_picked_said(q, t, keys, pick, all, members[g], picks[g]);
}

/// One aggregate of one group may give what is said of it.
proof fn lemma_out_at(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    picks: Seq<int>,
    vals: Seq<Seq<Value>>,
    g: int,
    k: int,
)
    requires
        s.is is Summarize,
        picks_beside(keys_of(s), aggregates_of(s)),
        picks_rows(keys_of(s), the_pick(aggregates_of(s))),
        picks_from(
            t,
            picked_by(keys_of(s), the_pick(aggregates_of(s))),
            shown_of(the_pick(aggregates_of(s))),
        ),
        is_made(q, t, s, all, members, picks, vals),
        0 <= g < members.len(),
        0 <= k < aggregates_of(s).len(),
    ensures
        aggregate_at(
            q,
            t,
            s,
            rows_at(all, members[g]),
            k,
            read_each(t, s, all, members)[g][k],
            given_each(t, s, all, picks, vals)[g][k],
        ),
        given_each(t, s, all, picks, vals)[g][k] is Ok,
{
    let aggs = aggregates_of(s);
    if k == picking_at(aggs) {
        lemma_out_picked(q, t, s, all, members, picks, vals, g);
    } else {
        let others = others_of(aggs);
        let j = other_at(aggs, k);
        assert(0 <= j < others.len() && others[j] == aggs[k]);
        assert(vals[g].len() == others.len());
        assert(may_say(q, t, others[j], rows_at(all, members[g]), vals[g][j]));
        lemma_aggregate_at(q, t, s, rows_at(all, members[g]), k, Seq::empty(), vals[g][j]);
    }
}

/// Each group's aggregates may give what is said of it, and none stops.
proof fn lemma_out_given(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    picks: Seq<int>,
    vals: Seq<Seq<Value>>,
)
    requires
        s.is is Summarize,
        picks_beside(keys_of(s), aggregates_of(s)),
        picks_rows(keys_of(s), the_pick(aggregates_of(s))),
        picks_from(
            t,
            picked_by(keys_of(s), the_pick(aggregates_of(s))),
            shown_of(the_pick(aggregates_of(s))),
        ),
        is_made(q, t, s, all, members, picks, vals),
    ensures
        all_given(
            q,
            t,
            s,
            all,
            members,
            read_each(t, s, all, members),
            given_each(t, s, all, picks, vals),
        ),
        stop_of(given_each(t, s, all, picks, vals).flatten()) is None,
{
    reveal(all_given);
    let aggs = aggregates_of(s);
    let xs = read_each(t, s, all, members);
    let vs = given_each(t, s, all, picks, vals);
    assert forall|g: int| 0 <= g < members.len() implies (#[trigger] vs[g]).len() == aggs.len()
        && xs[g].len() == aggs.len() && forall|k: int|
        0 <= k < aggs.len() ==> aggregate_at(
            q,
            t,
            s,
            rows_at(all, members[g]),
            k,
            xs[g][k],
            #[trigger] vs[g][k],
        ) by {
        assert forall|k: int| 0 <= k < aggs.len() implies aggregate_at(
            q,
            t,
            s,
            rows_at(all, members[g]),
            k,
            xs[g][k],
            #[trigger] vs[g][k],
        ) by {
            lemma_out_at(q, t, s, all, members, picks, vals, g, k);
        }
    }
    assert forall|g: int, k: int| 0 <= g < vs.len() && 0 <= k < vs[g].len() implies (
    #[trigger] vs[g][k]) is Ok by {
        lemma_out_at(q, t, s, all, members, picks, vals, g, k);
    }
    lemma_flat_ok(vs);
}

/// The keys at each row are its cells, and the groups are those of the meaning.
#[verifier::spinoff_prover]
proof fn lemma_out_keys(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    picks: Seq<int>,
    vals: Seq<Seq<Value>>,
)
    requires
        s.is is Summarize,
        picks_rows(keys_of(s), the_pick(aggregates_of(s))),
        picks_from(
            t,
            picked_by(keys_of(s), the_pick(aggregates_of(s))),
            shown_of(the_pick(aggregates_of(s))),
        ),
        is_made(q, t, s, all, members, picks, vals),
    ensures
        ({
            let (keys, pick) = (keys_of(s), the_pick(aggregates_of(s)));
            let few = few_of(picked_by(keys, pick), shown_of(pick));
            let ks = keys_fates(t, all, few);
            &&& keys.len() > 0
            &&& keys_at(q, t, s, all, ks)
            &&& stop_of(ks.flatten()) is None
            &&& is_grouping(ks, true, members)
            &&& ks.len() == all.len()
        }),
{
    let (keys, pick) = (keys_of(s), the_pick(aggregates_of(s)));
    lemma_keys_said_of(q, t, s, pick, all);
    lemma_groups_said(t, all, picked_by(keys, pick), members, shown_of(pick));
}

/// Rows that show them are one row of each group, as the meaning's `summarize` gives them.
#[verifier::spinoff_prover]
proof fn lemma_out_summed(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    picks: Seq<int>,
    vals: Seq<Seq<Value>>,
    last: Seq<Record>,
)
    requires
        s.is is Summarize,
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
        shows_made(q, t, s, all, members, picks, vals, last),
    ensures
        (t.may)(Ok(all)),
        summaries(q, t, s, summary_names(t, s))(all)(Ok(last)),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let pick = the_pick(aggs);
    let by = picked_by(keys, pick);
    let names = summary_names(t, s);
    let ks = keys_fates(t, all, few_of(by, shown_of(pick)));
    let xs = read_each(t, s, all, members);
    let vs = given_each(t, s, all, picks, vals);
    assert(picks_beside(keys, aggs));
    assert(picks_from(t, by, shown_of(pick)));
    lemma_out_picks(keys, aggs);
    assert(is_made(q, t, s, all, members, picks, vals));
    lemma_out_keys(q, t, s, all, members, picks, vals);
    lemma_out_given(q, t, s, all, members, picks, vals);
    let made = made_rows(t, s, all, members, picks, vals);
    assert(shown_alike(shown_as(q, t, s), last, made));
    lemma_summaries_are(q, t, s, all, names, ks, members, xs, vs, last);
}

/// Rows that show them are what the stage allows.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_beside_out(
    q: Asked,
    t: Tabled,
    s: Stage,
    all: Seq<Record>,
    members: Seq<Seq<int>>,
    picks: Seq<int>,
    vals: Seq<Seq<Value>>,
    last: Seq<Record>,
)
    requires
        s.is is Summarize,
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
        shows_made(q, t, s, all, members, picks, vals, last),
    ensures
        (after_stage(q, t, s).may)(Ok(last)),
        all_fit(q, after_stage(q, t, s), last),
{
    lemma_out_summed(q, t, s, all, members, picks, vals, last);
    lemma_out_picks(keys_of(s), aggregates_of(s));
    lemma_beside_plainly(s);
    lemma_after_is(q, t, s);
    lemma_given(t.may, summaries(q, t, s, summary_names(t, s)), all, last);
    assert forall|i: int| 0 <= i < last.len() implies fits_row(
        q,
        after_stage(q, t, s),
        #[trigger] last[i],
    ) by {}
}

} // verus!

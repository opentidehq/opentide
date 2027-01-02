//! The walk of a `summarize` with expressions around its aggregates (#5243): of what each part
//! of it promises, that the whole gives what the stage means. `tabular::around` walks it.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use vstd::prelude::*;

use super::super::Kql;
use super::super::extended::values_in;
use super::super::frame::{goes_with, had_room, walks_terms};
use super::super::grouped::{
    Made, Said, Summing, Tail, aggregate_name, all_suit, ask_type, asked_of, covers_sums, keys_so,
    lemma_gives_wider, lemma_groups_go_on, lemma_sums, made_type, makes_groups, same_table,
    suits_made, sum_columns, sum_names, tells_groups, walks_calls,
};
use super::super::meaning::tables::grouped::{aggregates_of, keys_of};
use super::super::meaning::tables::{on_row, unbound};
use super::super::meaning::{Asked, Tabled};
use super::super::picked::alone::picks_alone;
use super::super::picked::beside::picks_beside;
use super::super::picked::{pick_of, picks_rows};
use super::super::scalar::Row;
use super::super::sourced::lemma_at_hand;
use super::super::staged::{
    after_stage, at_work, carries, covers_stage, reads_table, sees, stands, walks_stage,
};
use super::super::tree::{Does, Item, Stage};
use super::super::types::{Table, Type};
use super::given::{exprs, lemma_rounds};
use super::rounds::*;
use super::staged::lemma_rounds_of_stage;
use super::taken::*;
use crate::form::{Term, Value as _};
use opentide_semantics::json::Json;
use opentide_semantics::meaning::World;

verus! {

// ------------------------------------------------------------------ no other walk takes it
/// Where a call is hidden, an item is an expression around it.
proof fn lemma_some_around(aggs: Seq<Item>, n: nat)
    requires
        n <= aggs.len(),
        hidden_to(aggs, n).len() > 0,
    ensures
        exists|i: int| 0 <= i < n && item_sets(#[trigger] aggs[i]).len() > 0,
    decreases n,
{
    let m = (n - 1) as nat;
    if item_sets(aggs[m as int]).len() == 0 {
        assert(item_calls(aggs[m as int]).len() == 0);
        lemma_some_around(aggs, m);
    }
}

/// What this walk takes, none of the others takes.
pub(in crate::kql) proof fn lemma_around_alone(keys: Seq<Item>, aggs: Seq<Item>)
    requires
        takes_around(keys, aggs),
    ensures
        !tells_groups(keys, aggs),
        !picks_rows(keys, aggs),
        !picks_alone(keys, aggs),
        !picks_beside(keys, aggs),
{
    lemma_some_around(aggs, aggs.len());
    let i = choose|i: int| 0 <= i < aggs.len() && item_sets(#[trigger] aggs[i]).len() > 0;
    assert(aggregate_name(aggs[i]) is None);
    assert(pick_of(aggs[i]) is None);
}

// ------------------------------------------------------------------ the walk
/// What the walk of the keys and of the calls is, of a table.
pub(in crate::kql) open spec fn is_walked(
    k: Kql,
    from: Table,
    row0: Row,
    half: Kql,
    row1: Row,
    rowb: Row,
    mid: Kql,
    row2: Row,
    sg: Summing,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
) -> bool {
    &&& walks_terms(k, row0, half, row1, values_in(sg.keys), made)
    &&& walks_calls(half, rowb, mid, row2, asked_of(sg), calls)
    &&& row0.columns@ == from.columns@
    &&& row0.open == from.open
    &&& row0.side is None
    &&& row0.search is None
    &&& row0.aggregates is None
    &&& row0.stands is None
    &&& same_table(row0, rowb)
}

/// The walk of the keys and of the calls goes on as each part of it does.
proof fn lemma_goes_with(
    k: Kql,
    from: Table,
    row0: Row,
    half: Kql,
    row1: Row,
    rowb: Row,
    mid: Kql,
    row2: Row,
    sg: Summing,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        is_walked(k, from, row0, half, row1, rowb, mid, row2, sg, made, calls),
        at_work(k, from, q, t),
        sees(q, w),
        covers_sums(q, t, sg),
    ensures
        goes_with(unbound(q), k, mid),
        had_room(k, mid) ==> all_suit(calls, asked_of(sg)),
        had_room(k, mid) ==> forall|n: int|
            0 <= n < sg.asks.len() ==> #[trigger] made_type(calls[n], asked_of(sg)[n]) == ask_type(
                on_row(q, t, Seq::empty()),
                asked_of(sg)[n],
            ),
{
    lemma_at_hand(k, q);
    assert(reads_table(k, row0, q, t));
    lemma_groups_go_on(k, row0, half, row1, rowb, mid, row2, sg, made, calls, q, w, t);
}

/// Where a part was too large or too much was made, the table stays: nothing of the module is
/// kept.
pub(in crate::kql) proof fn lemma_cut_short(
    k: Kql,
    from: Table,
    row0: Row,
    half: Kql,
    row1: Row,
    rowb: Row,
    mid: Kql,
    row2: Row,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    types: Seq<Type>,
    s: Stage,
)
    requires
        s.is matches Does::Summarize(of, by) && of@ == aggs && by@ == keys,
        takes_around(keys, aggs),
        is_walked(
            k,
            from,
            row0,
            half,
            row1,
            rowb,
            mid,
            row2,
            rounding(keys, aggs, types).sums,
            made,
            calls,
        ),
        mid.work >= crate::kql::MOST_WORK || mid.s.large().len() != k.s.large().len(),
    ensures
        walks_stage(k, from, mid, from, s),
{
    let g = rounding(keys, aggs, types);
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, s) implies carries(
        k,
        from,
        mid,
        from,
        q,
        t,
        after_stage(q, t, s),
    ) by {
        lemma_around_alone(keys, aggs);
        lemma_is_rounding(keys, aggs, types);
        assert(covers_around(q, t, keys, aggs));
        assert(is_rounding(keys, aggs, g, rounding_parts(keys, aggs)));
        lemma_goes_with(k, from, row0, half, row1, rowb, mid, row2, g.sums, made, calls, q, w, t);
    }
}

/// Of types that the walk of the calls made, each hidden column says the type of its call.
proof fn lemma_types_right(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    types: Seq<Type>,
    calls: Seq<Made>,
)
    requires
        ({
            let g = rounding(keys, aggs, types);
            &&& types_made(types, calls, asked_of(g.sums))
            &&& calls.len() == g.sums.asks.len()
            &&& types.len() == g.list.len()
            &&& all_suit(calls, asked_of(g.sums))
            &&& forall|n: int|
                0 <= n < g.sums.asks.len() ==> #[trigger] made_type(calls[n], asked_of(g.sums)[n])
                    == ask_type(on_row(q, t, Seq::empty()), asked_of(g.sums)[n])
        }),
    ensures
        types_right(q, t, rounding(keys, aggs, types)),
{
    let g = rounding(keys, aggs, types);
    let first = g.sums.asks.len() - types.len();
    assert forall|i: int| 0 <= i < g.list.len() implies (#[trigger] g.list[i]).1 == sum_columns(
        q,
        t,
        g.sums,
    )[shown(g) + i].1 by {
        let n = first + i;
        assert(suits_made(calls[n], asked_of(g.sums)[n]));
        assert(types[i] == made_type(calls[n], asked_of(g.sums)[n]));
        assert(shown(g) + i == keys.len() + n);
    }
}

/// Whether each hidden column, the last of what is asked, was given the type of its call.
pub(in crate::kql) open spec fn types_made(
    types: Seq<Type>,
    calls: Seq<Made>,
    of: Seq<Said>,
) -> bool {
    let first = calls.len() - types.len();
    forall|i: int|
        0 <= i < types.len() && suits_made(calls[first + i], of[first + i]) ==> #[trigger] types[i]
            == made_type(calls[first + i], of[first + i])
}

/// What the walk makes of a table is what the stage means.
pub(in crate::kql) proof fn lemma_walks_around(
    k: Kql,
    from: Table,
    row0: Row,
    half: Kql,
    row1: Row,
    rowb: Row,
    mid: Kql,
    row2: Row,
    by: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    nodes: Seq<Json>,
    tail: Tail,
    few: Table,
    rowg: Row,
    after: Kql,
    rowh: Row,
    set: Seq<(String, Term)>,
    gone: Seq<String>,
    terms: Seq<(Term, Type)>,
    to: Table,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    types: Seq<Type>,
    s: Stage,
)
    requires
        s.is matches Does::Summarize(of, keyed) && of@ == aggs && keyed@ == keys,
        takes_around(keys, aggs),
        had_room(k, mid),
        types.len() == hidden_to(aggs, aggs.len()).len(),
        ({
            let g = rounding(keys, aggs, types);
            &&& is_walked(k, from, row0, half, row1, rowb, mid, row2, g.sums, made, calls)
            &&& keys_so(by, keys, made)
            &&& types_made(types, calls, asked_of(g.sums))
            &&& calls.len() == g.sums.asks.len()
            &&& few.columns@.len() == sum_names(g.sums).len()
            &&& is_grouped_row(rowg, from, g)
            &&& walks_terms(mid, rowg, after, rowh, exprs(g), terms)
            &&& from.order@.len() == 0 && all_suit(calls, asked_of(g.sums)) ==> {
                &&& makes_groups(from, few, g.sums, by, made, calls, nodes, tail)
                &&& is_rounded(few, to, g, set, gone, terms)
            }
        }),
    ensures
        walks_stage(k, from, after, to, s),
{
    let g = rounding(keys, aggs, types);
    let parts = rounding_parts(keys, aggs);
    lemma_is_rounding(keys, aggs, types);
    lemma_around_alone(keys, aggs);
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_sums(q, t, g.sums) implies goes_with(
        unbound(q),
        k,
        mid,
    ) by {
        lemma_goes_with(k, from, row0, half, row1, rowb, mid, row2, g.sums, made, calls, q, w, t);
    }
    lemma_sums(
        k,
        from,
        row0,
        half,
        row1,
        rowb,
        mid,
        row2,
        g.sums,
        by,
        made,
        calls,
        nodes,
        tail,
        few,
    );
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, s) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        after_stage(q, t, s),
    ) by {
        assert(covers_around(q, t, keys, aggs));
        assert(is_rounding(keys, aggs, g, parts));
        lemma_goes_with(k, from, row0, half, row1, rowb, mid, row2, g.sums, made, calls, q, w, t);
        lemma_types_right(q, t, keys, aggs, types, calls);
        assert(covers_rounds(q, t, g));
        lemma_rounds(k, from, mid, few, rowg, after, rowh, g, set, gone, terms, to);
        assert(carries(k, from, after, to, q, t, after_rounds(q, t, g)));
        lemma_carries_around(k, from, after, to, q, t, s, g, parts);
    }
}

/// A walk to what these parts give is one to what the stage gives.
proof fn lemma_carries_around(
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    q: Asked,
    t: Tabled,
    s: Stage,
    g: Rounding,
    parts: Seq<Seq<int>>,
)
    requires
        s.is is Summarize,
        is_rounding(keys_of(s), aggregates_of(s), g, parts),
        covers_rounds(q, t, g),
        reads_one_way(q, t, aggregates_of(s)),
        carries(k, from, after, to, q, t, after_rounds(q, t, g)),
    ensures
        carries(k, from, after, to, q, t, after_stage(q, t, s)),
{
    hide(after_stage);
    hide(after_rounds);
    hide(covers_rounds);
    hide(is_rounding);
    let (u, v) = (after_rounds(q, t, g), after_stage(q, t, s));
    lemma_rounds_of_stage(q, t, s, g, parts);
    if after.s.large().len() == k.s.large().len() && had_room(k, after) && stands(k, from, q, t) {
        lemma_gives_wider(to.plan.formal(), after.s.named(), q, u, v);
    }
}

} // verus!

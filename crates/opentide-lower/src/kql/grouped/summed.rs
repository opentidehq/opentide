//! What is said of a group by what is asked of it (#5243): its keys, and of each aggregate its
//! column and what its call asks. No stage is spoken of, so an aggregate that is no item of the
//! stage can be asked too.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, is_order};
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

use super::super::extended::{item_value, values_in};
use super::super::frame::holds;
use super::super::meaning::tables::grouped::{
    aggregates_of, is_grouping, kept_rows, keys_of, places, present_at, rows_at, summaries,
    summary_row,
};
use super::super::meaning::tables::on_row;
use super::super::meaning::tables::rows::{Rows, in_any_order, in_order_of, reorders, then};
use super::super::meaning::{Asked, Tabled, test, type_of, value};
use super::super::staged::{after_stage, all_fit, fits_row};
use super::super::tree::{Item, Stage};
use super::super::types::Type;
use super::asked::*;
use super::given::{gives_of, lemma_asked_gives, lemma_gives_one_column, told_ps, xs_of};
use super::rows::{as_fates, lemma_sums_up, may_say, row_values, sums_up};
use super::*;
use crate::esql::value::doubled;

verus! {

/// One aggregate that is asked of a group: its column, and what its call asks.
pub(in crate::kql) ghost struct Ask {
    pub(in crate::kql) name: Text,
    pub(in crate::kql) said: Said,
}

/// A group as it is asked.
pub(in crate::kql) ghost struct Summing {
    pub(in crate::kql) keys: Seq<Item>,
    pub(in crate::kql) asks: Seq<Ask>,
}

/// What these keys and aggregates ask.
pub(in crate::kql) open spec fn summing_of(keys: Seq<Item>, aggs: Seq<Item>) -> Summing {
    Summing {
        keys,
        asks: aggs.map_values(
            |it: Item| Ask { name: aggregate_name(it)->0, said: said(item_value(it))->0 },
        ),
    }
}

/// What a stage asks.
pub(in crate::kql) open spec fn summing(s: Stage) -> Summing {
    summing_of(keys_of(s), aggregates_of(s))
}

/// What each of them asks, without its column.
pub(in crate::kql) open spec fn asked_of(g: Summing) -> Seq<Said> {
    g.asks.map_values(|a: Ask| a.said)
}

/// Whether each key says its name, and no two columns have one.
pub(in crate::kql) open spec fn tells_sums(g: Summing) -> bool {
    &&& g.keys.len() + g.asks.len() > 0
    &&& forall|i: int| 0 <= i < g.keys.len() ==> key_name(#[trigger] g.keys[i]) is Some
    &&& all_differ(sum_names(g))
    &&& forall|i: int| 0 <= i < g.asks.len() ==> is_asked((#[trigger] g.asks[i]).said)
}

// ------------------------------------------------------------------ what one of them says
/// Whether it may give this of a group of these rows.
pub(in crate::kql) open spec fn ask_says(
    q: Asked,
    t: Tabled,
    rows: Seq<Record>,
    of: Said,
    v: Value,
) -> bool {
    &&& fits_type(of.which, reads_ty(q, t, of))
    &&& exists|order: Seq<int>| #[trigger]
        is_order(order, rows.len()) && (!t.sorted || order == places(rows.len())) && {
            let turned = in_order_of(rows, order);
            &&& forall|i: int| 0 <= i < turned.len() ==> has_its_own(q, t, of, #[trigger] turned[i])
            &&& gives_of(
                q,
                of.which,
                reads_ty(q, t, of),
                kept_rows(turned.len(), told_ps(q, t, of, turned)).len(),
                present_at(
                    xs_of(q, t, of, turned),
                    kept_rows(turned.len(), told_ps(q, t, of, turned)),
                ),
                of.most,
                v,
            )
        }
}

// ------------------------------------------------------------------ what the group gives
/// The columns of the keys, then those of what is asked.
pub(in crate::kql) open spec fn sum_names(g: Summing) -> Seq<Text> {
    g.keys.map_values(|it: Item| key_name(it)->0) + g.asks.map_values(|a: Ask| a.name)
}

/// Whether some rows are one of each group, each of what may be said of it.
pub(in crate::kql) open spec fn sums_so(
    q: Asked,
    t: Tabled,
    g: Summing,
    rows: Seq<Record>,
    keyed: Seq<Seq<Value>>,
    groups: Seq<Seq<int>>,
    says: Seq<Seq<Value>>,
    out: Seq<Record>,
) -> bool {
    let names = sum_names(g);
    &&& keyed.len() == rows.len()
    &&& forall|i: int| 0 <= i < rows.len() ==> (#[trigger] keyed[i]).len() == g.keys.len()
    &&& forall|i: int, k: int|
        0 <= i < rows.len() && 0 <= k < g.keys.len() ==> value(
            on_row(q, t, rows[i]),
            item_value(g.keys[k]),
        )(Ok(#[trigger] keyed[i][k]))
    &&& is_grouping(keyed.map_values(|of: Seq<Value>| as_fates(of)), g.keys.len() > 0, groups)
    &&& says.len() == groups.len()
    &&& out.len() == groups.len()
    &&& forall|n: int| 0 <= n < groups.len() ==> (#[trigger] says[n]).len() == g.asks.len()
    &&& forall|n: int, k: int|
        0 <= n < groups.len() && 0 <= k < g.asks.len() ==> ask_says(
            q,
            t,
            rows_at(rows, groups[n]),
            g.asks[k].said,
            #[trigger] says[n][k],
        )
    &&& forall|n: int|
        0 <= n < groups.len() ==> #[trigger] out[n] == summary_row(
            names,
            row_values(keyed, groups[n], says[n]),
            names.len(),
        )
}

/// Whether the group may give this of some rows; it never stops.
pub(in crate::kql) open spec fn sums_give(
    q: Asked,
    t: Tabled,
    g: Summing,
    rows: Seq<Record>,
    f: Fate<Seq<Record>>,
) -> bool {
    f is Ok && exists|keyed: Seq<Seq<Value>>, groups: Seq<Seq<int>>, says: Seq<Seq<Value>>|
     #[trigger]
        sums_so(q, t, g, rows, keyed, groups, says, f->Ok_0)
}

/// What the group may give of some rows.
pub(in crate::kql) open spec fn sums(q: Asked, t: Tabled, g: Summing) -> spec_fn(
    Seq<Record>,
) -> Rows {
    |rows: Seq<Record>| |f: Fate<Seq<Record>>| sums_give(q, t, g, rows, f)
}

/// Such rows are among what the group may give.
pub(super) proof fn lemma_sums_so(
    q: Asked,
    t: Tabled,
    g: Summing,
    rows: Seq<Record>,
    keyed: Seq<Seq<Value>>,
    groups: Seq<Seq<int>>,
    says: Seq<Seq<Value>>,
    out: Seq<Record>,
)
    requires
        sums_so(q, t, g, rows, keyed, groups, says, out),
    ensures
        sums(q, t, g)(rows)(Ok(out)),
{
    let f = Ok::<Seq<Record>, Stop>(out);
    assert(f->Ok_0 == out);
    assert(sums_give(q, t, g, rows, f));
}

/// The columns of the group.
pub(in crate::kql) open spec fn sum_columns(q: Asked, t: Tabled, g: Summing) -> Seq<(Text, Type)> {
    let shape = on_row(q, t, Seq::empty());
    Seq::new(
        sum_names(g).len(),
        |i: int|
            (
                sum_names(g)[i],
                if i < g.keys.len() {
                    type_of(shape, item_value(g.keys[i]))
                } else {
                    let of = g.asks[i - g.keys.len()].said;
                    result_type(of.which, reads_ty(q, t, of))
                },
            ),
    )
}

/// The table after the group.
pub(in crate::kql) open spec fn after_sums(q: Asked, t: Tabled, g: Summing) -> Tabled {
    Tabled {
        columns: sum_columns(q, t, g),
        open: false,
        stored: Map::empty(),
        may: in_any_order(then(t.may, sums(q, t, g))),
        given: t.given,
        untold: t.untold,
        sorted: false,
        beside: t.beside,
    }
}

// ------------------------------------------------------------------ what is covered
/// Whether the keys and what is asked are covered at a row.
pub(in crate::kql) open spec fn covers_sums_row(here: Asked, shape: Asked, g: Summing) -> bool {
    &&& covers_keys(here, shape, g.keys)
    &&& forall|k: int|
        0 <= k < g.asks.len() ==> covers_ask(here, shape, (#[trigger] g.asks[k]).said)
}

/// Whether the proof covers such a group, of the rows of a table.
pub(in crate::kql) open spec fn covers_sums(q: Asked, t: Tabled, g: Summing) -> bool {
    let shape = on_row(q, t, Seq::empty());
    &&& tells_sums(g)
    &&& forall|i: int|
        0 <= i < sum_names(g).len() ==> doubled(#[trigger] sum_names(g)[i]) == sum_names(g)[i]
    &&& forall|i: int|
        0 <= i < g.asks.len() && (#[trigger] g.asks[i]).said.value is Some ==> !t.sorted
    &&& forall|i: int|
        0 <= i < g.asks.len() ==> has_values(shape, g.keys, (#[trigger] g.asks[i]).said)
    &&& exists|row: Record|
        fits_row(q, t, row) && #[trigger] covers_sums_row(on_row(q, t, row), shape, g)
    &&& forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len()
            ==> #[trigger] covers_sums_row(on_row(q, t, rows[i]), shape, g)
}

/// A `summarize` that is covered is such a group, with the columns that `group_columns` says.
pub(in crate::kql) proof fn lemma_covers_sums(q: Asked, t: Tabled, keys: Seq<Item>, aggs: Seq<Item>)
    requires
        covers_groups(q, t, keys, aggs),
    ensures
        covers_sums(q, t, summing_of(keys, aggs)),
        sum_names(summing_of(keys, aggs)) == all_names(keys, aggs),
        sum_columns(q, t, summing_of(keys, aggs)) == group_columns(q, t, keys, aggs),
{
    let g = summing_of(keys, aggs);
    let shape = on_row(q, t, Seq::empty());
    assert(sum_names(g) =~= all_names(keys, aggs));
    assert forall|i: int| 0 <= i < g.asks.len() implies is_asked((#[trigger] g.asks[i]).said) by {
        lemma_covered_said(aggs[i]);
        lemma_said_asked(item_value(aggs[i]));
    }
    assert forall|i: int| 0 <= i < g.asks.len() implies ({
        let of = (#[trigger] g.asks[i]).said;
        &&& of.value is Some ==> !t.sorted
        &&& has_values(shape, g.keys, of)
    }) by {
        lemma_covered_said(aggs[i]);
        lemma_said_asked(item_value(aggs[i]));
        assert(g.asks[i].said == said(item_value(aggs[i]))->0);
        assert(has_values(shape, keys, said(item_value(aggs[i]))->0));
    }
    let row = choose|row: Record|
        fits_row(q, t, row) && #[trigger] covers_row(on_row(q, t, row), shape, keys, aggs);
    let here = on_row(q, t, row);
    assert forall|k: int| 0 <= k < g.asks.len() implies covers_ask(
        here,
        shape,
        (#[trigger] g.asks[k]).said,
    ) by {
        lemma_covered_said(aggs[k]);
        assert(values_in(aggs)[k] == item_value(aggs[k]));
        assert(covers_call(here, shape, values_in(aggs)[k]));
    }
    assert(covers_sums_row(here, shape, g));
    assert forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i
            < rows.len() implies #[trigger] covers_sums_row(on_row(q, t, rows[i]), shape, g) by {
        let at = on_row(q, t, rows[i]);
        assert(covers_row(at, shape, keys, aggs));
        assert forall|k: int| 0 <= k < g.asks.len() implies covers_ask(
            at,
            shape,
            (#[trigger] g.asks[k]).said,
        ) by {
            lemma_covered_said(aggs[k]);
            assert(values_in(aggs)[k] == item_value(aggs[k]));
            assert(covers_call(at, shape, values_in(aggs)[k]));
        }
    }
    assert forall|i: int| 0 <= i < sum_names(g).len() implies #[trigger] sum_columns(q, t, g)[i]
        == group_columns(q, t, keys, aggs)[i] by {
        if i >= keys.len() {
            let e = item_value(aggs[i - keys.len()]);
            lemma_covered_said(aggs[i - keys.len()]);
            assert(read_type(shape, said(e)->0) == reads_ty(q, t, said(e)->0));
        }
    }
    assert(sum_columns(q, t, g) =~= group_columns(q, t, keys, aggs));
}

// ------------------------------------------------------------------ one item of a stage
/// What may be said of what an aggregate asks may be said of it.
pub(in crate::kql) proof fn lemma_asked_may_say(
    q: Asked,
    t: Tabled,
    it: Item,
    rows: Seq<Record>,
    v: Value,
)
    requires
        aggregate_name(it) is Some,
        ask_says(q, t, rows, said(item_value(it))->0, v),
    ensures
        may_say(q, t, it, rows, v),
{
    let e = item_value(it);
    lemma_covered_said(it);
    lemma_gives_one_column(e);
    lemma_asked_gives(q, t, e, rows, v);
}

// ------------------------------------------------------------------ the group of a stage
/// What the group of a stage may give, the stage may give.
proof fn lemma_sums_are_stage(q: Asked, t: Tabled, s: Stage, rows: Seq<Record>, out: Seq<Record>)
    requires
        s.is is Summarize,
        tells_groups(keys_of(s), aggregates_of(s)),
        sums(q, t, summing(s))(rows)(Ok(out)),
    ensures
        summaries(q, t, s, all_names(keys_of(s), aggregates_of(s)))(rows)(Ok(out)),
{
    let g = summing(s);
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    assert(sum_names(g) =~= all_names(keys, aggs));
    let (keyed, groups, says) = choose|
        keyed: Seq<Seq<Value>>,
        groups: Seq<Seq<int>>,
        says: Seq<Seq<Value>>,
    | #[trigger]
        sums_so(q, t, g, rows, keyed, groups, says, out);
    assert forall|n: int, k: int| 0 <= n < groups.len() && 0 <= k < aggs.len() implies may_say(
        q,
        t,
        aggs[k],
        rows_at(rows, groups[n]),
        #[trigger] says[n][k],
    ) by {
        let e = item_value(aggs[k]);
        assert(aggregate_name(aggs[k]) is Some);
        lemma_covered_said(aggs[k]);
        assert(g.asks[k].said == said(e)->0);
        lemma_gives_one_column(e);
        lemma_asked_gives(q, t, e, rows_at(rows, groups[n]), says[n][k]);
    }
    assert(sums_up(q, t, s, rows, keyed, groups, says, out));
    lemma_sums_up(q, t, s, rows, keyed, groups, says, out);
}

/// The table after the group of what a stage asks is one that the stage may leave: the same
/// columns, and no rows but those that the stage may give.
pub(in crate::kql) proof fn lemma_sums_of_stage(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        covers_groups(q, t, keys_of(s), aggregates_of(s)),
    ensures
        ({
            let (u, v) = (after_sums(q, t, summing(s)), after_stage(q, t, s));
            &&& v.columns == u.columns
            &&& v.open == u.open
            &&& v.stored == u.stored
            &&& v.given == u.given
            &&& u.beside == t.beside && v.beside == t.beside
            &&& forall|f: Fate<Seq<Record>>| #[trigger] (u.may)(f) ==> (v.may)(f)
        }),
{
    let g = summing(s);
    let names = all_names(keys_of(s), aggregates_of(s));
    lemma_covers_sums(q, t, keys_of(s), aggregates_of(s));
    lemma_after(q, t, s);
    let first = then(t.may, sums(q, t, g));
    let second = then(t.may, summaries(q, t, s, names));
    assert forall|h: Fate<Seq<Record>>| #[trigger] first(h) implies second(h) by {
        let before = choose|b: Fate<Seq<Record>>| #[trigger]
            (t.may)(b) && match b {
                Err(stop) => h == Err::<Seq<Record>, Stop>(stop),
                Ok(rows) => sums(q, t, g)(rows)(h),
            };
        if let Ok(rows) = before {
            lemma_sums_are_stage(q, t, s, rows, h->Ok_0);
        }
        assert((t.may)(before));
    }
    assert forall|f: Fate<Seq<Record>>| #[trigger] in_any_order(first)(f) implies in_any_order(
        second,
    )(f) by {
        let (h, order) = choose|h: Fate<Seq<Record>>, order: Seq<int>| #[trigger]
            reorders(first, h, order, f);
        assert(reorders(second, h, order, f));
    }
}

} // verus!

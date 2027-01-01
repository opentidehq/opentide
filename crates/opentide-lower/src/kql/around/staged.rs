//! What such a `summarize` gives, the stage may give (#5243): the names, the types and the rows.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, as_map, is_order};
use opentide_semantics::value::{Record, Text, Value, over, with};
use vstd::prelude::*;

use super::super::beside::without;
use super::super::extended::item_value;
use super::super::grouped::{
    Ask, Summing, aggregate_name, all_differ, as_fates, ask_says, covers_sums, has_its_own,
    item_type, key_name, lemma_aggregate_at, lemma_asked_may_say, lemma_covered_said,
    lemma_flat_ok, lemma_gives_percentiles, lemma_has_a_value, lemma_key_names, lemma_named_alone,
    lemma_types_given, result_type, row_values, said, sum_columns, sum_names,
};
use super::super::meaning::tables::grouped::{
    aggregate_at, aggregate_names, aggregate_types, aggregates_of, agg_names, gives_a_row,
    gives_several, gives_the_row, is_bare, is_grouping, key_types, keys_at, keys_of, of_group,
    of_members, percent_name, rows_at, rows_of, summaries, summary_names, summary_of, summary_row,
    types_given,
};
use super::super::meaning::tables::named::{apart, first_names};
use super::super::meaning::tables::on_row;
use super::super::meaning::tables::rows::{any_order, in_any_order, reorders, then};
use super::super::meaning::{Asked, Tabled, type_of, value};
use super::super::projected::lemma_apart;
use super::super::staged::after_stage;
use super::super::stands::stand_name;
use super::super::tree::{Does, Gives, Item, Says, Stage};
use super::super::types::Type;
use super::lemma_around_type;
use super::percentiles::{lemma_percentiles_given, lemma_percentiles_types, percentile_said};
use super::rounds::*;
use crate::told::applied::{lemma_less_map, lemma_one_map, lemma_with_in_order, lemma_with_map};

verus! {

// ------------------------------------------------------------------ records
/// Whether no two columns of a record have one name.
spec fn names_once(r: Record) -> bool {
    forall|i: int, j: int| 0 <= i < j < r.len() ==> (#[trigger] r[i]).0 != (#[trigger] r[j]).0
}

/// What such a record has under each name, as a map.
proof fn lemma_once_map(r: Record)
    requires
        names_once(r),
    ensures
        forall|i: int|
            0 <= i < r.len() ==> as_map(r).contains_key((#[trigger] r[i]).0) && as_map(r)[r[i].0]
                == r[i].1,
        forall|c: Text| #[trigger]
            as_map(r).contains_key(c) ==> exists|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == c,
{
    admit();
}

/// A row of a `summarize` is in order, and has each value under its name.
proof fn lemma_summary_row(names: Seq<Text>, values: Seq<Value>, n: nat)
    requires
        n <= names.len(),
        n <= values.len(),
    ensures
        opentide_semantics::value::in_order(summary_row(names, values, n)),
        as_map(summary_row(names, values, n)) == as_map(
            Seq::new(n, |i: int| (names[i], values[i])),
        ),
{
    admit();
}

// ------------------------------------------------------------------ the columns in their places
/// Each place below their number is one of the columns'.
proof fn lemma_all_places(from: Seq<int>, i: int) -> (j: int)
    requires
        forall|i: int| 0 <= i < from.len() ==> 0 <= #[trigger] from[i] < from.len(),
        forall|i: int, j: int| 0 <= i < j < from.len() ==> #[trigger] from[i] != #[trigger] from[j],
        0 <= i < from.len(),
    ensures
        0 <= j < from.len(),
        from[j] == i,
{
    admit();
    0
}

/// What each of some lists makes, joined, is what is made of all joined.
proof fn lemma_flat_map<T>(of: Seq<Seq<int>>, f: spec_fn(int) -> T)
    ensures
        of.map_values(|p: Seq<int>| p.map_values(f)).flatten() == of.flatten().map_values(f),
{
    admit();
}

// ------------------------------------------------------------------ the names and the types
/// The column of the result with this place among those of the group and the expressions.
spec fn names_of(g: Rounding) -> spec_fn(int) -> Text {
    |i: int| round_name(g, i)
}

spec fn types_of(q: Asked, t: Tabled, g: Rounding) -> spec_fn(int) -> Type {
    |i: int| round_type(q, t, g, i)
}

/// One item of the stage has the names and the types of its part.
proof fn lemma_item(q: Asked, t: Tabled, s: Stage, g: Rounding, parts: Seq<Seq<int>>, k: int)
    requires
        s.is is Summarize,
        is_rounding(keys_of(s), aggregates_of(s), g, parts),
        0 <= k < aggregates_of(s).len(),
    ensures
        aggregate_names(t, keys_of(s), aggregates_of(s), (k + 1) as nat) == aggregate_names(
            t,
            keys_of(s),
            aggregates_of(s),
            k as nat,
        ).push(parts[k].map_values(names_of(g))),
        aggregate_types(q, t, s, (k + 1) as nat) == aggregate_types(q, t, s, k as nat)
            + parts[k].map_values(types_of(q, t, g)),
{
    admit();
}

/// The first `n` items have the names and the types of their parts.
proof fn lemma_items(q: Asked, t: Tabled, s: Stage, g: Rounding, parts: Seq<Seq<int>>, n: nat)
    requires
        s.is is Summarize,
        is_rounding(keys_of(s), aggregates_of(s), g, parts),
        n <= aggregates_of(s).len(),
    ensures
        aggregate_names(t, keys_of(s), aggregates_of(s), n) == parts.take(n as int).map_values(
            |p: Seq<int>| p.map_values(names_of(g)),
        ),
        aggregate_types(q, t, s, n) == parts.take(n as int).flatten().map_values(types_of(q, t, g)),
{
    admit();
}

/// The stage has the columns of the result.
proof fn lemma_columns(q: Asked, t: Tabled, s: Stage, g: Rounding, parts: Seq<Seq<int>>)
    requires
        s.is is Summarize,
        is_rounding(keys_of(s), aggregates_of(s), g, parts),
    ensures
        summary_names(t, s) == g.from.map_values(names_of(g)),
        super::super::meaning::tables::grouped::summary_columns(q, t, s) == round_columns(q, t, g),
{
    admit();
}

// ------------------------------------------------------------------ the values
/// The value at a place among the columns of the group and the expressions, at a group.
spec fn cell_of(g: Rounding, mine: Seq<Value>, vals: Seq<Value>) -> spec_fn(int) -> Value {
    |i: int|
        if i < shown(g) {
            mine[i]
        } else {
            vals[i - shown(g)]
        }
}

/// One item of the stage may give the values of its part to a group.
proof fn lemma_at(
    q: Asked,
    t: Tabled,
    s: Stage,
    g: Rounding,
    parts: Seq<Seq<int>>,
    rows: Seq<Record>,
    keyed: Seq<Seq<Value>>,
    groups: Seq<Seq<int>>,
    says: Seq<Seq<Value>>,
    mid: Seq<Record>,
    vals: Seq<Seq<Value>>,
    out: Seq<Record>,
    n: int,
    k: int,
) -> (xs: Seq<Fate<Value>>)
    requires
        s.is is Summarize,
        is_rounding(keys_of(s), aggregates_of(s), g, parts),
        reads_one_way(q, t, aggregates_of(s)),
        (t.may)(Ok(rows)),
        rounds_so(q, t, g, rows, keyed, groups, says, mid, vals, out),
        0 <= n < groups.len(),
        0 <= k < aggregates_of(s).len(),
    ensures
        aggregate_at(
            q,
            t,
            s,
            rows_at(rows, groups[n]),
            k,
            xs,
            Ok::<Seq<Value>, Stop>(
                parts[k].map_values(
                    cell_of(g, row_values(keyed, groups[n], says[n]), vals[n]),
                ),
            ),
        ),
{
    admit();
    Seq::empty()
}

/// The keys at each row are what they come to.
proof fn lemma_stage_keys(q: Asked, t: Tabled, s: Stage, rows: Seq<Record>, keyed: Seq<Seq<Value>>)
    requires
        s.is is Summarize,
        forall|i: int| 0 <= i < keys_of(s).len() ==> key_name(#[trigger] keys_of(s)[i]) is Some,
        keyed.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] keyed[i]).len() == keys_of(s).len(),
        forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < keys_of(s).len() ==> value(
                on_row(q, t, rows[i]),
                item_value(keys_of(s)[k]),
            )(Ok(#[trigger] keyed[i][k])),
    ensures
        keys_at(q, t, s, rows, keyed.map_values(|of: Seq<Value>| as_fates(of))),
        super::super::meaning::tables::grouped::stop_of(
            keyed.map_values(|of: Seq<Value>| as_fates(of)).flatten(),
        ) is None,
{
    admit();
}

/// The row of a group as the stage makes it is what the `map` makes of the group's.
proof fn lemma_row(
    g: Rounding,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    parts: Seq<Seq<int>>,
    mine: Seq<Value>,
    vals: Seq<Value>,
    mid: Record,
    out: Record,
)
    requires
        is_rounding(keys, aggs, g, parts),
        mine.len() == sum_names(g.sums).len(),
        mid == summary_row(sum_names(g.sums), mine, sum_names(g.sums).len()),
        is_set(g, mid, vals, out),
    ensures
        summary_row(
            g.from.map_values(names_of(g)),
            g.from.map_values(cell_of(g, mine, vals)),
            g.from.len(),
        ) == out,
{
    admit();
}

/// Such rows are what the stage may give of these.
proof fn lemma_rows(
    q: Asked,
    t: Tabled,
    s: Stage,
    g: Rounding,
    parts: Seq<Seq<int>>,
    rows: Seq<Record>,
    out: Seq<Record>,
)
    requires
        s.is is Summarize,
        is_rounding(keys_of(s), aggregates_of(s), g, parts),
        reads_one_way(q, t, aggregates_of(s)),
        (t.may)(Ok(rows)),
        rounds(q, t, g)(rows)(Ok(out)),
    ensures
        summaries(q, t, s, g.from.map_values(names_of(g)))(rows)(Ok(out)),
{
    admit();
}

// ------------------------------------------------------------------ the stage
/// What the lowering gives, the stage may give, under the columns that it has.
pub(in crate::kql) proof fn lemma_rounds_of_stage(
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
    ensures
        ({
            let (u, v) = (after_rounds(q, t, g), after_stage(q, t, s));
            &&& v.columns == u.columns
            &&& v.open == u.open
            &&& v.stored == u.stored
            &&& v.given == u.given
            &&& forall|f: Fate<Seq<Record>>| #[trigger] (u.may)(f) ==> (v.may)(f)
        }),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let names = g.from.map_values(names_of(g));
    assert forall|j: int| 0 <= j < keys.len() implies !((#[trigger] keys[j]).gives is Several) by {
        assert(g.sums.keys[j] == keys[j]);
        assert(key_name(g.sums.keys[j]) is Some);
    }
    super::super::grouped::lemma_after_is(q, t, s);
    lemma_columns(q, t, s, g, parts);
    let first = then(t.may, rounds(q, t, g));
    let second = then(t.may, summaries(q, t, s, names));
    assert forall|h: Fate<Seq<Record>>| #[trigger] first(h) implies second(h) by {
        let before = choose|b: Fate<Seq<Record>>| #[trigger]
            (t.may)(b) && match b {
                Err(stop) => h == Err::<Seq<Record>, Stop>(stop),
                Ok(rows) => rounds(q, t, g)(rows)(h),
            };
        if let Ok(rows) = before {
            lemma_rows(q, t, s, g, parts, rows, h->Ok_0);
            assert(h == Ok::<Seq<Record>, Stop>(h->Ok_0));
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

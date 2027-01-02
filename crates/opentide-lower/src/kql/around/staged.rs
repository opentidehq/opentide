//! What such a `summarize` gives, the stage may give (#5243): the names, the types and the rows.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, as_map, is_order};
use opentide_semantics::value::{Record, Text, Value, over, with};
use vstd::prelude::*;

use super::super::beside::lemma_without;
use super::super::beside::without;
use super::super::extended::item_value;
use super::super::grouped::{
    Ask, Summing, aggregate_name, all_differ, argument_title, as_fates, ask_says, covers_sums,
    has_a_value, has_its_own, item_type, key_name, lemma_aggregate_at, lemma_asked_may_say,
    lemma_covered_said, lemma_flat_ok, lemma_gives_percentiles, lemma_key_names, lemma_key_types,
    lemma_named_alone, lemma_own_name, lemma_types_given, lemma_types_go_on, own_name, reads_ty,
    result_type, row_values, said, sum_columns, sum_names,
};
use super::super::meaning::tables::grouped::{
    agg_names, aggregate_at, aggregate_names, aggregate_types, aggregates_of, first_name,
    gives_a_row, gives_several, gives_the_row, is_bare, is_grouping, key_types, keys_at, keys_of,
    of_group, of_members, percent_name, rows_at, rows_of, summaries, summary_names, summary_of,
    summary_row, types_given,
};
use super::super::meaning::tables::named::{apart, first_names, name_by};
use super::super::meaning::tables::on_row;
use super::super::meaning::tables::rows::{in_any_order, in_order_of, reorders, then};
use super::super::meaning::{Asked, Tabled, type_of, value};
use super::super::projected::lemma_apart;
use super::super::staged::after_stage;
use super::super::stands::stand_name;
use super::super::tree::{Argument, Call, Does, Expr, Gives, Item, Says, Stage};
use super::super::types::Type;
use super::percentiles::{lemma_percentiles_given, lemma_percentiles_types, percentile_said};
use super::rounds::*;
use crate::esql::value::doubled;
use crate::told::applied::{
    lemma_less_map, lemma_one_map, lemma_over_in_order, lemma_over_map, lemma_with_in_order,
    lemma_with_map, less,
};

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
            as_map(r).contains_key(c) ==> exists|i: int|
                0 <= i < r.len() && (#[trigger] r[i]).0 == c,
    decreases r.len(),
{
    if r.len() > 0 {
        let rest = r.drop_last();
        assert(names_once(rest)) by {
            assert forall|i: int, j: int| 0 <= i < j < rest.len() implies (#[trigger] rest[i]).0
                != (#[trigger] rest[j]).0 by {
                assert(rest[i] == r[i] && rest[j] == r[j]);
            }
        }
        lemma_once_map(rest);
        assert forall|i: int| 0 <= i < r.len() implies as_map(r).contains_key((#[trigger] r[i]).0)
            && as_map(r)[r[i].0] == r[i].1 by {
            if i < r.len() - 1 {
                assert(rest[i] == r[i]);
                assert(r[i].0 != r[r.len() - 1].0);
            }
        }
        assert forall|c: Text| #[trigger] as_map(r).contains_key(c) implies exists|i: int|
            0 <= i < r.len() && (#[trigger] r[i]).0 == c by {
            if c != r.last().0 {
                assert(as_map(rest).contains_key(c));
                let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).0 == c;
                assert(r[i] == rest[i]);
            } else {
                assert(r[r.len() - 1].0 == c);
            }
        }
    }
}

/// A row of a `summarize` is in order, and has each value under its name.
proof fn lemma_summary_row(names: Seq<Text>, values: Seq<Value>, n: nat)
    requires
        n <= names.len(),
        n <= values.len(),
        forall|i: int| 0 <= i < n ==> doubled(#[trigger] names[i]) == names[i],
    ensures
        opentide_semantics::value::in_order(summary_row(names, values, n)),
        as_map(summary_row(names, values, n)) == as_map(
            Seq::new(n, |i: int| (names[i], values[i])),
        ),
    decreases n,
{
    let pairs = Seq::new(n, |i: int| (names[i], values[i]));
    if n > 0 {
        let before = summary_row(names, values, (n - 1) as nat);
        lemma_summary_row(names, values, (n - 1) as nat);
        assert(summary_row(names, values, n) == with(before, names[n - 1], values[n - 1]));
        lemma_with_in_order(before, names[n - 1], values[n - 1]);
        lemma_with_map(before, names[n - 1], values[n - 1]);
        assert(pairs.drop_last() =~= Seq::new((n - 1) as nat, |i: int| (names[i], values[i])));
    } else {
        assert(pairs =~= Seq::empty());
    }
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
    assert(from.no_duplicates());
    from.unique_seq_to_set();
    let all = vstd::set_lib::set_int_range(0, from.len() as int);
    vstd::set_lib::lemma_int_range(0, from.len() as int);
    assert(from.to_set().subset_of(all)) by {
        assert forall|x: int| #[trigger] from.to_set().contains(x) implies all.contains(x) by {
            let j = choose|j: int| 0 <= j < from.len() && from[j] == x;
        }
    }
    vstd::set_lib::lemma_subset_equality(from.to_set(), all);
    assert(all.contains(i));
    assert(from.to_set().contains(i));
    choose|j: int| 0 <= j < from.len() && from[j] == i
}

/// What each of some lists makes, joined, is what is made of all joined.
proof fn lemma_flat_map<T>(of: Seq<Seq<int>>, f: spec_fn(int) -> T)
    ensures
        of.map_values(|p: Seq<int>| p.map_values(f)).flatten() == of.flatten().map_values(f),
    decreases of.len(),
{
    let made = of.map_values(|p: Seq<int>| p.map_values(f));
    if of.len() > 0 {
        lemma_flat_map(of.drop_first(), f);
        assert(made.drop_first() =~= of.drop_first().map_values(|p: Seq<int>| p.map_values(f)));
        assert((of.first() + of.drop_first().flatten()).map_values(f) =~= of.first().map_values(f)
            + of.drop_first().flatten().map_values(f));
    } else {
        assert(made.flatten() =~= of.flatten().map_values(f));
    }
}

// ------------------------------------------------------------------ the names and the types
/// The column of the result with this place among those of the group and the expressions.
spec fn names_of(g: Rounding) -> spec_fn(int) -> Text {
    |i: int| round_name(g, i)
}

spec fn types_of(q: Asked, t: Tabled, g: Rounding) -> spec_fn(int) -> Type {
    |i: int| round_type(q, t, g, i)
}

/// The first argument of such a call has one name, by either rule.
proof fn lemma_titled(t: Tabled, c: Call)
    requires
        argument_title(c) is Some,
    ensures
        first_name(t, c) == argument_title(c)->0,
{
    reveal_with_fuel(name_by, 3);
    if c.args@.len() > 0 {
        if let Argument::Of(a) = c.args@[0] {
            if own_name(a) is Some {
                lemma_own_name(t.columns, a);
            }
        }
    }
}

/// The part of an aggregate alone has its name and its type.
proof fn lemma_alone(q: Asked, t: Tabled, keys: Seq<Item>, g: Rounding, it: Item, part: Seq<int>)
    requires
        tells_rounds(g),
        g.sums.keys == keys,
        is_part(g, it, part),
        aggregate_name(it) is Some,
    ensures
        part.map_values(names_of(g)) == seq![aggregate_name(it)->0],
        part.map_values(types_of(q, t, g)) == types_given(q, t, keys, item_value(it)),
{
    lemma_types_given(q, t, keys, it);
    lemma_covered_said(it);
    let tys = part.map_values(types_of(q, t, g));
    assert(part.map_values(names_of(g)) =~= seq![aggregate_name(it)->0]);
    assert(round_type(q, t, g, part[0]) == sum_columns(q, t, g.sums)[part[0]].1);
    assert(tys =~= seq![item_type(on_row(q, t, Seq::empty()), it)]);
}

/// A column that the group is asked has the type of what is asked.
proof fn lemma_asked_type(q: Asked, t: Tabled, g: Rounding, i: int)
    requires
        g.sums.keys.len() <= i < shown(g),
    ensures
        types_of(q, t, g)(i) == ({
            let of = g.sums.asks[i - g.sums.keys.len()].said;
            result_type(of.which, reads_ty(q, t, of))
        }),
{
    assert(round_type(q, t, g, i) == sum_columns(q, t, g.sums)[i].1);
}

/// A column that the group is asked has the name it is asked under.
proof fn lemma_asked_name(g: Rounding, i: int)
    requires
        g.sums.keys.len() <= i < shown(g),
    ensures
        names_of(g)(i) == g.sums.asks[i - g.sums.keys.len()].name,
{
    assert(round_name(g, i) == sum_names(g.sums)[i]);
}

/// The part of a `percentiles` has the names and the types of its columns.
proof fn lemma_several(q: Asked, t: Tabled, keys: Seq<Item>, g: Rounding, it: Item, part: Seq<int>)
    requires
        tells_rounds(g),
        g.sums.keys == keys,
        is_part(g, it, part),
        aggregate_name(it) is None,
        gives_several(item_value(it)),
    ensures
        item_value(it).says matches Says::Call(c) && part.map_values(names_of(g)) == agg_names(
            t,
            keys,
            c,
        ),
        part.map_values(types_of(q, t, g)) == types_given(q, t, keys, item_value(it)),
{
    let e = item_value(it);
    let c = match e.says {
        Says::Call(c) => c,
        _ => arbitrary(),
    };
    let mine = part.map_values(names_of(g));
    let tys = part.map_values(types_of(q, t, g));
    lemma_percentiles_types(q, t, keys, e, c);
    lemma_titled(t, c);
    assert(mine =~= agg_names(t, keys, c)) by {
        assert forall|i: int| 0 <= i < part.len() implies mine[i] == #[trigger] agg_names(
            t,
            keys,
            c,
        )[i] by {
            assert(part[i] < shown(g));
            assert(percentile_said(c, i) is Some);
            lemma_asked_name(g, part[i]);
        }
    }
    assert(tys =~= types_given(q, t, keys, e)) by {
        assert forall|i: int| 0 <= i < part.len() implies tys[i] == #[trigger] types_given(
            q,
            t,
            keys,
            e,
        )[i] by {
            assert(part[i] < shown(g));
            assert(percentile_said(c, i) is Some);
            lemma_asked_type(q, t, g, part[i]);
        }
    }
}

/// The column of an expression around aggregates has the type of the expression.
proof fn lemma_types_around(q: Asked, t: Tabled, keys: Seq<Item>, e: Expr)
    requires
        !gives_several(e),
        !is_bare(e),
    ensures
        types_given(q, t, keys, e) == seq![type_of(of_group(q, t, Seq::empty()), e)],
{
    reveal(types_given);
}

/// The part of an expression has its name and its type.
proof fn lemma_expression(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    g: Rounding,
    it: Item,
    part: Seq<int>,
)
    requires
        tells_rounds(g),
        g.sums.keys == keys,
        is_part(g, it, part),
        aggregate_name(it) is None,
        !gives_several(item_value(it)),
    ensures
        it.gives matches Gives::Named(name, Some(_)) && part.map_values(names_of(g)) == seq![name@],
        part.map_values(types_of(q, t, g)) == types_given(q, t, keys, item_value(it)),
{
    let e = item_value(it);
    lemma_types_around(q, t, keys, e);
    assert(part.map_values(names_of(g)) =~= seq![g.sets[part[0] - shown(g)].0]);
    assert(part.map_values(types_of(q, t, g)) =~= seq![type_of(of_group(q, t, Seq::empty()), e)]);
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
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let (it, part) = (aggs[k], parts[k]);
    assert(is_part(g, it, part));
    if aggregate_name(it) is Some {
        lemma_named_alone(t, it);
        lemma_alone(q, t, keys, g, it, part);
    } else if gives_several(item_value(it)) {
        lemma_several(q, t, keys, g, it, part);
    } else {
        lemma_expression(q, t, keys, g, it, part);
    }
    assert(has_a_value(it));
    lemma_types_go_on(q, t, s, (k + 1) as nat);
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
    decreases n,
{
    let name = |p: Seq<int>| p.map_values(names_of(g));
    if n > 0 {
        let k = n - 1;
        lemma_items(q, t, s, g, parts, k as nat);
        lemma_item(q, t, s, g, parts, k);
        assert(parts.take(n as int) =~= parts.take(k).push(parts[k]));
        assert(parts.take(n as int).map_values(name) =~= parts.take(k).map_values(name).push(
            name(parts[k]),
        ));
        parts.take(k).lemma_flatten_push(parts[k]);
        assert(aggregate_types(q, t, s, n) =~= parts.take(n as int).flatten().map_values(
            types_of(q, t, g),
        ));
    } else {
        reveal(aggregate_types);
        assert(aggregate_names(t, keys_of(s), aggregates_of(s), n) =~= parts.take(0).map_values(
            name,
        ));
        assert(parts.take(0) =~= Seq::empty());
        assert(aggregate_types(q, t, s, n) =~= parts.take(0).flatten().map_values(
            types_of(q, t, g),
        ));
    }
}

/// No two columns of the result have one name.
proof fn lemma_names_differ(g: Rounding)
    requires
        tells_rounds(g),
    ensures
        all_differ(g.from.map_values(names_of(g))),
{
    let named = g.from.map_values(names_of(g));
    assert forall|i: int, j: int| 0 <= i < j < named.len() implies #[trigger] named[i]
        != #[trigger] named[j] by {
        let (a, b) = (g.from[i], g.from[j]);
        assert(a != b);
        if a < b {
            assert(round_name(g, a) != round_name(g, b));
        } else {
            assert(round_name(g, b) != round_name(g, a));
        }
    }
}

/// The types that the stage's columns have are those of the result.
proof fn lemma_all_types(q: Asked, t: Tabled, s: Stage, g: Rounding, parts: Seq<Seq<int>>)
    requires
        s.is is Summarize,
        is_rounding(keys_of(s), aggregates_of(s), g, parts),
    ensures
        key_types(q, t, s, keys_of(s).len()) + aggregate_types(q, t, s, aggregates_of(s).len())
            == g.from.map_values(types_of(q, t, g)),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let n = keys.len();
    lemma_key_types(q, t, s, n);
    lemma_items(q, t, s, g, parts, aggs.len());
    assert(parts.take(aggs.len() as int) =~= parts);
    assert(g.from =~= Seq::new(n, |i: int| i) + parts.flatten());
    assert(key_types(q, t, s, n) + aggregate_types(q, t, s, aggs.len()) =~= g.from.map_values(
        types_of(q, t, g),
    )) by {
        assert forall|i: int| 0 <= i < n implies #[trigger] key_types(q, t, s, n)[i] == round_type(
            q,
            t,
            g,
            i,
        ) by {
            assert(i < shown(g));
        }
    }
}

/// The names that the stage gives its columns are those of the result.
#[verifier::spinoff_prover]
proof fn lemma_all_names(q: Asked, t: Tabled, s: Stage, g: Rounding, parts: Seq<Seq<int>>)
    requires
        s.is is Summarize,
        is_rounding(keys_of(s), aggregates_of(s), g, parts),
    ensures
        first_names(t.columns, t.columns, keys_of(s), keys_of(s).len()) + aggregate_names(
            t,
            keys_of(s),
            aggregates_of(s),
            aggregates_of(s).len(),
        ).flatten() == g.from.map_values(names_of(g)),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let n = keys.len();
    let first = Seq::new(n, |i: int| i);
    let flat = parts.flatten();
    assert forall|j: int| 0 <= j < n implies key_name(#[trigger] keys[j]) is Some by {
        assert(key_name(g.sums.keys[j]) is Some);
    }
    lemma_key_names(t.columns, keys, n);
    lemma_items(q, t, s, g, parts, aggs.len());
    assert(parts.take(aggs.len() as int) =~= parts);
    lemma_flat_map(parts, names_of(g));
    let mine = keys.map_values(|it: Item| key_name(it)->0);
    assert(mine.take(n as int) =~= mine);
    assert(g.from =~= first + flat);
    assert(mine =~= first.map_values(names_of(g))) by {
        assert forall|i: int| 0 <= i < n implies #[trigger] mine[i] == round_name(g, i) by {
            assert(i < shown(g));
        }
    }
    assert(g.from.map_values(names_of(g)) =~= first.map_values(names_of(g)) + flat.map_values(
        names_of(g),
    ));
}

/// The stage has the columns of the result.
#[verifier::spinoff_prover]
proof fn lemma_columns(q: Asked, t: Tabled, s: Stage, g: Rounding, parts: Seq<Seq<int>>)
    requires
        s.is is Summarize,
        is_rounding(keys_of(s), aggregates_of(s), g, parts),
    ensures
        summary_names(t, s) == g.from.map_values(names_of(g)),
        super::super::meaning::tables::grouped::summary_columns(q, t, s) == round_columns(q, t, g),
{
    hide(tells_rounds);
    let all = g.from.map_values(names_of(g));
    lemma_all_names(q, t, s, g, parts);
    lemma_all_types(q, t, s, g, parts);
    lemma_names_differ(g);
    lemma_apart(all, all.len());
    assert(all.take(all.len() as int) =~= all);
    assert(super::super::meaning::tables::grouped::summary_columns(q, t, s) =~= round_columns(
        q,
        t,
        g,
    ));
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

/// Where something is said of a group, each of its rows has its own of it.
proof fn lemma_each_has(
    q: Asked,
    t: Tabled,
    rows: Seq<Record>,
    of: super::super::grouped::Said,
    v: Value,
    j: int,
)
    requires
        ask_says(q, t, rows, of, v),
        0 <= j < rows.len(),
    ensures
        has_its_own(q, t, of, rows[j]),
{
    reveal_with_fuel(ask_says, 1);
    let order = choose|order: Seq<int>| #[trigger]
        is_order(order, rows.len()) && (!t.sorted || order
            == super::super::meaning::tables::grouped::places(rows.len())) && {
            let turned = in_order_of(rows, order);
            &&& forall|i: int| 0 <= i < turned.len() ==> has_its_own(q, t, of, #[trigger] turned[i])
        };
    assert(order.len() == rows.len());
    let i = lemma_all_places(order, j);
    assert(in_order_of(rows, order)[i] == rows[j]);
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
                parts[k].map_values(cell_of(g, row_values(keyed, groups[n], says[n]), vals[n])),
            ),
        ),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let (it, part) = (aggs[k], parts[k]);
    let e = item_value(it);
    let members = rows_at(rows, groups[n]);
    let first = g.sums.keys.len() as int;
    let of = cell_of(g, row_values(keyed, groups[n], says[n]), vals[n]);
    let got = part.map_values(of);
    assert(is_part(g, it, part));
    assert(is_grouping(
        keyed.map_values(|of: Seq<Value>| as_fates(of)),
        g.sums.keys.len() > 0,
        groups,
    ));
    assert(says[n].len() == g.sums.asks.len());
    assert(g.sums.keys.len() > 0 ==> groups[n].len() > 0);
    if groups[n].len() > 0 {
        assert(0 <= groups[n][0] < rows.len());
        assert(keyed[groups[n][0]].len() == first);
    }
    // A column of the group that is shown, and is asked, has what is said of it.

    assert forall|i: int| first <= i < shown(g) implies #[trigger] of(i) == says[n][i - first]
        && ask_says(q, t, members, g.sums.asks[i - first].said, says[n][i - first]) by {}
    if aggregate_name(it) is Some {
        let v = of(part[0]);
        lemma_asked_may_say(q, t, it, members, v);
        lemma_aggregate_at(q, t, s, members, k, Seq::empty(), v);
        assert(got =~= seq![v]);
        Seq::empty()
    } else if gives_several(e) {
        let c = match e.says {
            Says::Call(c) => c,
            _ => arbitrary(),
        };
        assert(it.gives == Gives::Unnamed(e));
        assert forall|i: int| 0 <= i < got.len() implies #[trigger] percentile_said(c, i) is Some
            && ask_says(q, t, members, percentile_said(c, i)->0, got[i]) by {
            assert(part[i] < shown(g));
            assert(got[i] == of(part[i]));
        }
        assert(got.len() == part.len());
        let read = percentile_said(c, 0)->0;
        assert(percentile_said(c, 0) is Some) by {
            let i = 0int;
            assert(percentile_said(c, i) is Some);
        }
        assert forall|j: int| 0 <= j < members.len() implies has_its_own(
            q,
            t,
            read,
            #[trigger] members[j],
        ) by {
            let i = 0int;
            assert(percentile_said(c, i) is Some);
            lemma_each_has(q, t, members, read, got[0], j);
        }
        assert(!t.sorted ==> super::percentiles::reads_apart(q, t, read, members)) by {
            if !t.sorted {
                assert forall|i: int| 0 <= i < groups[n].len() implies 0 <= #[trigger] groups[n][i]
                    < rows.len() by {
                    assert(groups[n].contains(groups[n][i]));
                }
                assert(is_of_table(t, members));
                assert(first_percentile(item_value(aggs[k])) == percentile_said(c, 0));
            }
        }
        lemma_gives_percentiles(q);
        lemma_percentiles_given(q, t, keys, e, c, members, got);
        choose|xs: Seq<Fate<Value>>| #[trigger]
            super::super::meaning::tables::grouped::several_of(
                of_group(q, t, members),
                t,
                keys,
                e,
                xs,
                Ok::<Seq<Value>, Stop>(got),
            )
    } else {
        let p = part[0] - shown(g);
        let v = of(part[0]);
        assert(got =~= seq![v]);
        assert(v == vals[n][p]);
        assert(g.sets[p].1 == e);
        assert(value(of_members(q, t, members, mid[n]), g.sets[p].1)(Ok(vals[n][p])));
        let may = super::super::meaning::tables::grouped::around(q, t, members, e);
        assert(may(Ok::<Value, Stop>(v)));
        assert(super::super::meaning::tables::grouped::one_of(may, Ok::<Seq<Value>, Stop>(got)));
        Seq::empty()
    }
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
    let ks = keyed.map_values(|of: Seq<Value>| as_fates(of));
    let keys = keys_of(s);
    lemma_flat_ok(ks);
    assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] ks[i]).len() == keys.len()
        && forall|j: int|
        0 <= j < keys.len() ==> match keys[j].gives {
            Gives::Named(_, Some(e)) => value(on_row(q, t, rows[i]), e)(#[trigger] ks[i][j]),
            Gives::Unnamed(e) => value(on_row(q, t, rows[i]), e)(#[trigger] ks[i][j]),
            _ => false,
        } by {
        assert(keyed[i].len() == keys.len());
        assert forall|j: int| 0 <= j < keys.len() implies match keys[j].gives {
            Gives::Named(_, Some(e)) => value(on_row(q, t, rows[i]), e)(#[trigger] ks[i][j]),
            Gives::Unnamed(e) => value(on_row(q, t, rows[i]), e)(#[trigger] ks[i][j]),
            _ => false,
        } by {
            assert(key_name(keys[j]) is Some);
            assert(ks[i][j] == Ok::<Value, Stop>(keyed[i][j]));
        }
    }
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
        forall|i: int|
            0 <= i < sum_names(g.sums).len() ==> doubled(#[trigger] sum_names(g.sums)[i])
                == sum_names(g.sums)[i],
        forall|k: int| 0 <= k < g.sets.len() ==> doubled((#[trigger] g.sets[k]).0) == g.sets[k].0,
    ensures
        summary_row(
            g.from.map_values(names_of(g)),
            g.from.map_values(cell_of(g, mine, vals)),
            g.from.len(),
        ) == out,
{
    let sn = sum_names(g.sums);
    let len = g.from.len();
    let named = g.from.map_values(names_of(g));
    let cells = g.from.map_values(cell_of(g, mine, vals));
    let hidden = hidden_names(g);
    let gone = |c: Text| hidden.contains(c);
    let set = Seq::new(g.sets.len(), |k: int| (g.sets[k].0, vals[k]));
    let pairs = Seq::new(len, |j: int| (named[j], cells[j]));
    let had = Seq::new(sn.len(), |i: int| (sn[i], mine[i]));
    assert(all_differ(sn));
    assert(sn.skip(shown(g)) == hidden);
    assert forall|i: int, j: int| 0 <= i < j < len implies #[trigger] round_name(g, i)
        != #[trigger] round_name(g, j) by {}
    assert forall|j: int| 0 <= j < len implies doubled(#[trigger] named[j]) == named[j] by {
        let i = g.from[j];
        if i < shown(g) {
            assert(doubled(sn[i]) == sn[i]);
        } else {
            let k = i - shown(g);
            assert(doubled(g.sets[k].0) == g.sets[k].0);
        }
    }
    lemma_summary_row(named, cells, len);
    lemma_summary_row(sn, mine, sn.len());
    assert(Seq::new(len, |j: int| (named[j], cells[j])) =~= pairs);
    let made = summary_row(named, cells, len);
    lemma_without(mid, hidden);
    lemma_less_map(mid, gone);
    assert(without(mid, hidden) == less(mid, gone));
    lemma_over_in_order(without(mid, hidden), set);
    lemma_over_map(without(mid, hidden), set);
    assert(names_once(had)) by {
        assert forall|i: int, j: int| 0 <= i < j < had.len() implies (#[trigger] had[i]).0 != (
        #[trigger] had[j]).0 by {
            assert(sn[i] != sn[j]);
        }
    }
    assert(names_once(set)) by {
        assert forall|i: int, j: int| 0 <= i < j < set.len() implies (#[trigger] set[i]).0 != (
        #[trigger] set[j]).0 by {
            assert(round_name(g, shown(g) + i) != round_name(g, shown(g) + j));
        }
    }
    assert(names_once(pairs)) by {
        assert forall|i: int, j: int| 0 <= i < j < pairs.len() implies (#[trigger] pairs[i]).0 != (
        #[trigger] pairs[j]).0 by {
            let (a, b) = (g.from[i], g.from[j]);
            assert(a != b);
            if a < b {
                assert(round_name(g, a) != round_name(g, b));
            } else {
                assert(round_name(g, b) != round_name(g, a));
            }
        }
    }
    lemma_once_map(had);
    lemma_once_map(set);
    lemma_once_map(pairs);
    let left = as_map(without(mid, hidden));
    let right = left.union_prefer_right(as_map(set));
    let ours = as_map(pairs);
    assert forall|i: int| 0 <= i < len implies {
        let c = #[trigger] round_name(g, i);
        &&& ours.contains_key(c)
        &&& right.contains_key(c)
        &&& ours[c] == right[c]
    } by {
        let c = round_name(g, i);
        let j = lemma_all_places(g.from, i);
        assert(pairs[j].0 == c);
        assert(pairs[j].1 == cell_of(g, mine, vals)(i));
        if i < shown(g) {
            assert(c == had[i].0);
            assert(!hidden.contains(c)) by {
                if hidden.contains(c) {
                    let h = choose|h: int| 0 <= h < hidden.len() && hidden[h] == c;
                    assert(sn.skip(shown(g))[h] == sn[shown(g) + h]);
                    assert(sn[i] != sn[shown(g) + h]);
                }
            }
            assert(!as_map(set).contains_key(c)) by {
                if as_map(set).contains_key(c) {
                    let k = choose|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0 == c;
                    assert(round_name(g, i) != round_name(g, shown(g) + k));
                }
            }
        } else {
            let k = i - shown(g);
            assert(set[k].0 == c);
        }
    }
    assert forall|c: Text| #[trigger] ours.contains_key(c) implies right.contains_key(c) by {
        let j = choose|j: int| 0 <= j < pairs.len() && (#[trigger] pairs[j]).0 == c;
        assert(c == round_name(g, g.from[j]));
    }
    assert forall|c: Text| #[trigger] right.contains_key(c) implies ours.contains_key(c) by {
        if as_map(set).contains_key(c) {
            let k = choose|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0 == c;
            assert(c == round_name(g, shown(g) + k));
        } else {
            assert(left.contains_key(c));
            assert(as_map(mid).contains_key(c) && !gone(c));
            assert(as_map(had).contains_key(c));
            let i = choose|i: int| 0 <= i < had.len() && (#[trigger] had[i]).0 == c;
            if i >= shown(g) {
                assert(sn.skip(shown(g))[i - shown(g)] == c);
                assert(hidden.contains(c));
            }
            assert(c == round_name(g, i));
        }
    }
    assert forall|c: Text| #[trigger] ours.contains_key(c) implies ours[c] == right[c] by {
        let j = choose|j: int| 0 <= j < pairs.len() && (#[trigger] pairs[j]).0 == c;
        assert(c == round_name(g, g.from[j]));
    }
    assert(ours =~= right);
    lemma_one_map(made, out);
}

/// No item of such a stage takes a row whole.
proof fn lemma_takes_no_row(g: Rounding, it: Item, part: Seq<int>)
    requires
        is_part(g, it, part),
    ensures
        !gives_a_row(it),
{
    if aggregate_name(it) is Some {
        lemma_named_alone(arbitrary(), it);
    }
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
        covers_rounds(q, t, g),
        (t.may)(Ok(rows)),
        rounds(q, t, g)(rows)(Ok(out)),
    ensures
        summaries(q, t, s, g.from.map_values(names_of(g)))(rows)(Ok(out)),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let names = g.from.map_values(names_of(g));
    let (keyed, groups, says, mid, vals) = choose|
        keyed: Seq<Seq<Value>>,
        groups: Seq<Seq<int>>,
        says: Seq<Seq<Value>>,
        mid: Seq<Record>,
        vals: Seq<Seq<Value>>,
    | #[trigger]
        rounds_so(q, t, g, rows, keyed, groups, says, mid, vals, out);
    let ks = keyed.map_values(|of: Seq<Value>| as_fates(of));
    let none = Seq::<Fate<Value>>::empty();
    let xs = Seq::new(
        groups.len(),
        |n: int|
            Seq::new(
                aggs.len(),
                |k: int|
                    choose|xs: Seq<Fate<Value>>| #[trigger]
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
            ),
    );
    let vs = Seq::new(
        groups.len(),
        |n: int|
            Seq::new(
                aggs.len(),
                |k: int|
                    Ok::<Seq<Value>, Stop>(
                        parts[k].map_values(
                            cell_of(g, row_values(keyed, groups[n], says[n]), vals[n]),
                        ),
                    ),
            ),
    );
    assert forall|j: int| 0 <= j < keys.len() implies key_name(#[trigger] keys[j]) is Some by {
        assert(key_name(g.sums.keys[j]) is Some);
    }
    lemma_stage_keys(q, t, s, rows, keyed);
    assert(!gives_the_row(aggs)) by {
        assert forall|k: int| 0 <= k < aggs.len() implies !gives_a_row(#[trigger] aggs[k]) by {
            lemma_takes_no_row(g, aggs[k], parts[k]);
        }
    }
    lemma_flat_ok(vs);
    assert forall|n: int| 0 <= n < groups.len() implies (#[trigger] vs[n]).len() == aggs.len()
        && xs[n].len() == aggs.len() && forall|k: int|
        0 <= k < aggs.len() ==> aggregate_at(
            q,
            t,
            s,
            rows_at(rows, groups[n]),
            k,
            xs[n][k],
            #[trigger] vs[n][k],
        ) by {
        assert forall|k: int| 0 <= k < aggs.len() implies aggregate_at(
            q,
            t,
            s,
            rows_at(rows, groups[n]),
            k,
            xs[n][k],
            #[trigger] vs[n][k],
        ) by {
            let w = lemma_at(q, t, s, g, parts, rows, keyed, groups, says, mid, vals, out, n, k);
        }
    }
    let made = rows_of(names, keys.len(), ks, groups, vs);
    assert forall|n: int| 0 <= n < groups.len() implies #[trigger] made[n] == out[n] by {
        let mine = row_values(keyed, groups[n], says[n]);
        let of = cell_of(g, mine, vals[n]);
        let first = Seq::new(keys.len(), |i: int| i);
        let head = if groups[n].len() > 0 {
            ks[groups[n][0]].map_values(|v: Fate<Value>| v->Ok_0)
        } else {
            Seq::new(keys.len(), |j: int| Value::Missing)
        };
        assert(g.sums.keys == keys);
        assert(is_grouping(ks, keys.len() > 0, groups));
        assert(says[n].len() == g.sums.asks.len());
        assert(keys.len() > 0 ==> groups[n].len() > 0);
        if groups[n].len() > 0 {
            assert(0 <= groups[n][0] < rows.len());
            assert(keyed[groups[n][0]].len() == keys.len());
            assert(head =~= keyed[groups[n][0]]);
        }
        assert(mine.len() == sum_names(g.sums).len());
        assert(head =~= first.map_values(of)) by {
            assert forall|i: int| 0 <= i < keys.len() implies #[trigger] head[i] == of(i) by {
                assert(i < shown(g));
            }
        }
        let columns = vs[n].map_values(|v: Fate<Seq<Value>>| v->Ok_0);
        assert(columns =~= parts.map_values(|p: Seq<int>| p.map_values(of)));
        lemma_flat_map(parts, of);
        assert(head + columns.flatten() =~= g.from.map_values(of));
        assert(mid[n] == summary_row(sum_names(g.sums), mine, sum_names(g.sums).len()));
        assert(is_set(g, mid[n], vals[n], out[n]));
        assert(covers_sums(q, t, g.sums));
        lemma_row(g, keys, aggs, parts, mine, vals[n], mid[n], out[n]);
    }
    assert(made =~= out);
    assert(summary_of(q, t, s, rows, names, ks, groups, xs, vs, Ok(out)));
    assert(super::super::meaning::tables::grouped::of_as_many(rows, ks, groups, xs, vs));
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
            &&& u.beside == t.beside && v.beside == t.beside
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

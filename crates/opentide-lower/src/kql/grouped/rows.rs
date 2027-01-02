//! The rows that KQL's `summarize` allows, and the groups a module makes (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, Table as Tuples, as_map};
use opentide_semantics::keys::{Group, as_keys, with_ints};
use opentide_semantics::value::{Record, Text, Value, in_order, key, one, over};
use vstd::prelude::*;

use super::super::extended::item_value;
use super::super::meaning::tables::grouped::{
    aggregate_at, aggregates_of, gives_a_row, gives_several, gives_the_row, in_a_group,
    in_some_order, is_bare, is_grouping, keys_at, keys_of, of_as_many, one_of, rows_at, rows_of,
    same_keys, stop_of, summaries, summary_of, summary_row,
};
use super::super::meaning::tables::{item_expr, on_row};
use super::super::meaning::{Asked, Tabled, found, kept_as, value};
use super::super::projected::{lemma_filled, lemma_found_typed};
use super::super::staged::{fits_row, gives};
use super::super::tree::{Gives, Item, Stage};
use super::super::types::Type;
use super::*;
use crate::esql::value::doubled;
use crate::form::Value as _;
use crate::told::applied::{lemma_over_in_order, lemma_over_map};
use crate::told::groups::{has_key, is_grouped, rises};

verus! {

// ------------------------------------------------------------------ one row of each group
/// Outcomes that are these values.
pub(in crate::kql) open spec fn as_fates(of: Seq<Value>) -> Seq<Fate<Value>> {
    of.map_values(|v: Value| Ok::<Value, Stop>(v))
}

/// Whether an aggregate of one value may give this of a group of these rows.
pub(in crate::kql) open spec fn may_say(
    q: Asked,
    t: Tabled,
    it: Item,
    rows: Seq<Record>,
    v: Value,
) -> bool {
    &&& aggregate_name(it) is Some
    &&& !gives_several(item_value(it))
    &&& in_some_order(q, t, rows, item_value(it))(Ok(v))
}

/// The values of a group's row: its key's, which its first row has, and its aggregates'.
pub(in crate::kql) open spec fn row_values(
    keyed: Seq<Seq<Value>>,
    members: Seq<int>,
    said: Seq<Value>,
) -> Seq<Value> {
    (if members.len() > 0 {
        keyed[members[0]]
    } else {
        Seq::empty()
    }) + said
}

/// Whether some rows are one of each group, each of what may be said of it.
pub(super) open spec fn sums_up(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    keyed: Seq<Seq<Value>>,
    groups: Seq<Seq<int>>,
    said: Seq<Seq<Value>>,
    out: Seq<Record>,
) -> bool {
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let names = all_names(keys, aggs);
    &&& keyed.len() == rows.len()
    &&& forall|i: int| 0 <= i < rows.len() ==> (#[trigger] keyed[i]).len() == keys.len()
    &&& forall|i: int, k: int|
        0 <= i < rows.len() && 0 <= k < keys.len() ==> value(
            on_row(q, t, rows[i]),
            item_value(keys[k]),
        )(Ok(#[trigger] keyed[i][k]))
    &&& is_grouping(keyed.map_values(|of: Seq<Value>| as_fates(of)), keys.len() > 0, groups)
    &&& said.len() == groups.len()
    &&& out.len() == groups.len()
    &&& forall|g: int| 0 <= g < groups.len() ==> (#[trigger] said[g]).len() == aggs.len()
    &&& forall|g: int, k: int|
        0 <= g < groups.len() && 0 <= k < aggs.len() ==> may_say(
            q,
            t,
            aggs[k],
            rows_at(rows, groups[g]),
            #[trigger] said[g][k],
        )
    &&& forall|g: int|
        0 <= g < groups.len() ==> #[trigger] out[g] == summary_row(
            names,
            row_values(keyed, groups[g], said[g]),
            names.len(),
        )
}

/// The outcome of an aggregate that gives one value.
pub(super) open spec fn as_columns(of: Seq<Value>) -> Seq<Fate<Seq<Value>>> {
    of.map_values(|v: Value| Ok::<Seq<Value>, Stop>(seq![v]))
}

/// The keys at each row are what they come to.
pub(super) proof fn lemma_keys_at(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    keyed: Seq<Seq<Value>>,
)
    requires
        s.is is Summarize,
        tells_groups(keys_of(s), aggregates_of(s)),
        keyed.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] keyed[i]).len() == keys_of(s).len(),
        forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < keys_of(s).len() ==> value(
                on_row(q, t, rows[i]),
                item_value(keys_of(s)[k]),
            )(Ok(#[trigger] keyed[i][k])),
    ensures
        keys_at(q, t, s, rows, keyed.map_values(|of: Seq<Value>| as_fates(of))),
        stop_of(keyed.map_values(|of: Seq<Value>| as_fates(of)).flatten()) is None,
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

/// What an aggregate of one value may give is what the stage reads of it.
pub(in crate::kql) proof fn lemma_aggregate_at(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    k: int,
    xs: Seq<Fate<Value>>,
    v: Value,
)
    requires
        s.is is Summarize,
        0 <= k < aggregates_of(s).len(),
        may_say(q, t, aggregates_of(s)[k], rows, v),
    ensures
        aggregate_at(q, t, s, rows, k, xs, Ok::<Seq<Value>, Stop>(seq![v])),
{
    let it = aggregates_of(s)[k];
    let may = in_some_order(q, t, rows, item_value(it));
    assert(is_bare(item_value(it))) by {
        match it.gives {
            Gives::Named(_, Some(e)) => lemma_said_is_bare(e),
            Gives::Unnamed(e) => lemma_said_is_bare(e),
            _ => {},
        }
    }
    assert(may(Ok::<Value, Stop>(v)));
    assert(one_of(may, Ok::<Seq<Value>, Stop>(seq![v])));
    match it.gives {
        Gives::Named(_, Some(e)) => {
            assert(item_value(it) == e);
        },
        Gives::Unnamed(e) => {
            assert(item_value(it) == e);
        },
        _ => {
            assert(aggregate_name(it) is None);
        },
    }
}

/// The aggregates that are covered here each give a value, and take no row whole.
pub(super) proof fn lemma_takes_none_whole(keys: Seq<Item>, aggs: Seq<Item>)
    requires
        tells_groups(keys, aggs),
    ensures
        !gives_the_row(aggs),
{
    assert forall|k: int| 0 <= k < aggs.len() implies !gives_a_row(#[trigger] aggs[k]) by {
        assert(aggregate_name(aggs[k]) is Some);
        if let Some(e) = item_expr(aggs[k]) {
            if said(e) is Some {
                super::given::lemma_gives_one_column(e);
            }
        }
    }
}

/// Such rows are what the stage gives of these.
pub(super) proof fn lemma_sums_up(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    keyed: Seq<Seq<Value>>,
    groups: Seq<Seq<int>>,
    said: Seq<Seq<Value>>,
    out: Seq<Record>,
)
    requires
        s.is is Summarize,
        tells_groups(keys_of(s), aggregates_of(s)),
        sums_up(q, t, s, rows, keyed, groups, said, out),
    ensures
        summaries(q, t, s, all_names(keys_of(s), aggregates_of(s)))(rows)(Ok(out)),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let names = all_names(keys, aggs);
    let ks = keyed.map_values(|of: Seq<Value>| as_fates(of));
    let vs = said.map_values(|of: Seq<Value>| as_columns(of));
    let none = Seq::<Fate<Value>>::empty();
    let xs = Seq::new(groups.len(), |g: int| Seq::new(aggs.len(), |k: int| none));
    lemma_keys_at(q, t, s, rows, keyed);
    lemma_takes_none_whole(keys, aggs);
    lemma_flat_ok(vs);
    assert forall|g: int| 0 <= g < groups.len() implies (#[trigger] vs[g]).len() == aggs.len()
        && xs[g].len() == aggs.len() && forall|k: int|
        0 <= k < aggs.len() ==> aggregate_at(
            q,
            t,
            s,
            rows_at(rows, groups[g]),
            k,
            xs[g][k],
            #[trigger] vs[g][k],
        ) by {
        let members = rows_at(rows, groups[g]);
        assert(said[g].len() == aggs.len());
        assert forall|k: int| 0 <= k < aggs.len() implies aggregate_at(
            q,
            t,
            s,
            members,
            k,
            xs[g][k],
            #[trigger] vs[g][k],
        ) by {
            let v = Ok::<Value, Stop>(said[g][k]);
            assert(may_say(q, t, aggs[k], members, said[g][k]));
            assert(vs[g][k] == Ok::<Seq<Value>, Stop>(seq![said[g][k]]));
            lemma_aggregate_at(q, t, s, members, k, xs[g][k], said[g][k]);
        }
    }
    let made = rows_of(names, keys.len(), ks, groups, vs);
    assert forall|g: int| 0 <= g < groups.len() implies #[trigger] made[g] == out[g] by {
        let columns = vs[g].map_values(|v: Fate<Seq<Value>>| v->Ok_0);
        lemma_flat_ones(columns, said[g]);
        if groups[g].len() > 0 {
            let i = groups[g][0];
            lemma_first_member(ks, keys.len() > 0, groups, g);
            assert(ks[i].map_values(|v: Fate<Value>| v->Ok_0) =~= keyed[i]);
        } else {
            lemma_no_member(ks, keys.len() > 0, groups, g);
            assert(Seq::new(keys.len(), |j: int| Value::Missing) =~= Seq::empty());
        }
    }
    assert(made =~= out);
    assert(summary_of(q, t, s, rows, names, ks, groups, xs, vs, Ok(out)));
    assert(of_as_many(rows, ks, groups, xs, vs));
}

/// A row of a group is one of the rows.
pub(super) proof fn lemma_first_member(
    ks: Seq<Seq<Fate<Value>>>,
    keyed: bool,
    groups: Seq<Seq<int>>,
    g: int,
)
    requires
        is_grouping(ks, keyed, groups),
        0 <= g < groups.len(),
        groups[g].len() > 0,
    ensures
        0 <= groups[g][0] < ks.len(),
{
}

/// Only without a key is there a group of no rows.
pub(super) proof fn lemma_no_member(
    ks: Seq<Seq<Fate<Value>>>,
    keyed: bool,
    groups: Seq<Seq<int>>,
    g: int,
)
    requires
        is_grouping(ks, keyed, groups),
        0 <= g < groups.len(),
        groups[g].len() == 0,
    ensures
        !keyed,
{
    if keyed {
        assert(groups[g].len() > 0);
    }
}

// ------------------------------------------------------------------ the groups of a module
/// Keys of the same values are one.
pub(super) proof fn lemma_same_keys(a: Seq<Value>, b: Seq<Value>)
    requires
        a.len() == b.len(),
    ensures
        same_keys(as_fates(a), as_fates(b)) <==> as_keys(a) == as_keys(b),
{
    let (x, y) = (as_fates(a), as_fates(b));
    if same_keys(x, y) {
        assert forall|j: int| 0 <= j < a.len() implies as_keys(a)[j] == as_keys(b)[j] by {
            assert(key(x[j]->Ok_0) == key(y[j]->Ok_0));
        }
        assert(as_keys(a) =~= as_keys(b));
    }
    if as_keys(a) == as_keys(b) {
        assert forall|j: int| #![trigger x[j]] #![trigger y[j]] 0 <= j < x.len() implies key(
            x[j]->Ok_0,
        ) == key(y[j]->Ok_0) by {
            assert(as_keys(a)[j] == as_keys(b)[j]);
        }
    }
}

/// Whether each row's one key is these values.
pub(in crate::kql) open spec fn keys_one(
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    rows: Tuples,
    keyed: Seq<Seq<Value>>,
) -> bool {
    &&& keyed.len() == rows.len()
    &&& forall|i: int| 0 <= i < rows.len() ==> by((#[trigger] rows[i]).row) == seq![keyed[i]]
}

/// Which rows a group of a module has, and what its key is.
pub(in crate::kql) proof fn lemma_members(
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    rows: Tuples,
    keyed: Seq<Seq<Value>>,
    groups: Seq<Group>,
    g: int,
)
    requires
        is_grouped(rows, by, groups),
        keys_one(by, rows, keyed),
        0 <= g < groups.len(),
    ensures
        groups[g].rows.len() > 0,
        rises(groups[g].rows),
        0 <= groups[g].rows[0] < rows.len(),
        groups[g].values == keyed[groups[g].rows[0]],
        forall|i: int| #[trigger]
            groups[g].rows.contains(i) <==> 0 <= i < rows.len() && as_keys(keyed[i]) == as_keys(
                groups[g].values,
            ),
{
    let of = groups[g];
    assert(of.rows.contains(of.rows[0]));
    assert(by(rows[of.rows[0]].row).contains(of.values));
    assert forall|i: int| #[trigger]
        of.rows.contains(i) <==> 0 <= i < rows.len() && as_keys(keyed[i]) == as_keys(of.values) by {
        if 0 <= i < rows.len() {
            let mine = by(rows[i].row);
            assert(mine == seq![keyed[i]]);
            if as_keys(keyed[i]) == as_keys(of.values) {
                assert(as_keys(mine[0]) == as_keys(of.values));
            }
            assert(has_key(mine, of.values) <==> as_keys(keyed[i]) == as_keys(of.values));
        }
    }
}

/// The numbers of the rows of each group.
pub(in crate::kql) open spec fn members_of(groups: Seq<Group>) -> Seq<Seq<int>> {
    groups.map_values(|g: Group| g.rows)
}

/// The groups of a module by such keys are those that KQL makes.
pub(in crate::kql) proof fn lemma_grouping(
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    rows: Tuples,
    keyed: Seq<Seq<Value>>,
    width: nat,
    groups: Seq<Group>,
)
    requires
        is_grouped(rows, by, groups),
        keys_one(by, rows, keyed),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] keyed[i]).len() == width,
    ensures
        is_grouping(keyed.map_values(|of: Seq<Value>| as_fates(of)), true, members_of(groups)),
{
    let ks = keyed.map_values(|of: Seq<Value>| as_fates(of));
    let all = members_of(groups);
    assert forall|g: int| 0 <= g < all.len() implies (#[trigger] all[g]).len() > 0 by {
        lemma_members(by, rows, keyed, groups, g);
    }
    assert forall|g: int, k: int| 0 <= g < all.len() && 0 <= k < all[g].len() implies 0
        <= #[trigger] all[g][k] < ks.len() by {
        lemma_members(by, rows, keyed, groups, g);
        assert(groups[g].rows.contains(groups[g].rows[k]));
    }
    assert forall|g: int, k: int, m: int|
        0 <= g < all.len() && 0 <= k < m < all[g].len() implies #[trigger] all[g][k]
        < #[trigger] all[g][m] && same_keys(ks[all[g][k]], ks[all[g][m]]) by {
        lemma_members(by, rows, keyed, groups, g);
        let (a, b) = (groups[g].rows[k], groups[g].rows[m]);
        assert(groups[g].rows.contains(a) && groups[g].rows.contains(b));
        assert(keyed[a].len() == width && keyed[b].len() == width);
        lemma_same_keys(keyed[a], keyed[b]);
    }
    assert forall|g: int, h: int| 0 <= g < h < all.len() implies !same_keys(
        ks[(#[trigger] all[g])[0]],
        ks[(#[trigger] all[h])[0]],
    ) by {
        lemma_members(by, rows, keyed, groups, g);
        lemma_members(by, rows, keyed, groups, h);
        let (a, b) = (groups[g].rows[0], groups[h].rows[0]);
        assert(as_keys(groups[g].values) != as_keys(groups[h].values));
        assert(keyed[a].len() == width && keyed[b].len() == width);
        lemma_same_keys(keyed[a], keyed[b]);
    }
    assert forall|i: int| 0 <= i < ks.len() implies #[trigger] in_a_group(all, i) by {
        lemma_has_group(by, rows, keyed, groups, i);
    }
}

/// Each row is in a group.
pub(super) proof fn lemma_has_group(
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    rows: Tuples,
    keyed: Seq<Seq<Value>>,
    groups: Seq<Group>,
    i: int,
)
    requires
        is_grouped(rows, by, groups),
        keys_one(by, rows, keyed),
        0 <= i < rows.len(),
    ensures
        in_a_group(members_of(groups), i),
{
    let mine = by(rows[i].row);
    assert(mine == seq![keyed[i]]);
    assert(crate::told::groups::in_a_group(groups, mine[0]));
    let g = choose|g: int|
        0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(mine[0]);
    lemma_members(by, rows, keyed, groups, g);
    assert(groups[g].rows.contains(i));
    let k = choose|k: int| 0 <= k < groups[g].rows.len() && groups[g].rows[k] == i;
    assert(members_of(groups)[g][k] == i);
}

/// Numbers that go up and are all of the first so many are those in turn.
pub(super) proof fn lemma_in_turn(of: Seq<int>, n: nat)
    requires
        rises(of),
        forall|i: int| #[trigger] of.contains(i) <==> 0 <= i < n,
    ensures
        of == Seq::new(n, |i: int| i),
    decreases n,
{
    if n == 0 {
        if of.len() > 0 {
            assert(of.contains(of[0]));
        }
    } else {
        assert(of.contains(n - 1));
        let k = choose|k: int| 0 <= k < of.len() && of[k] == n - 1;
        if k < of.len() - 1 {
            assert(of[k] < of[of.len() - 1]);
            assert(of.contains(of[of.len() - 1]));
        }
        let few = of.drop_last();
        assert forall|i: int| #[trigger] few.contains(i) <==> 0 <= i < n - 1 by {
            if few.contains(i) {
                let j = choose|j: int| 0 <= j < few.len() && few[j] == i;
                assert(of[j] == i && of[j] < of[of.len() - 1]);
                assert(of.contains(i));
            }
            if 0 <= i < n - 1 {
                assert(of.contains(i));
                let j = choose|j: int| 0 <= j < of.len() && of[j] == i;
                assert(few[j] == i);
            }
        }
        assert(rises(few)) by {
            assert forall|i: int, j: int| 0 <= i < j < few.len() implies #[trigger] few[i]
                < #[trigger] few[j] by {
                assert(of[i] < of[j]);
            }
        }
        lemma_in_turn(few, (n - 1) as nat);
        assert(of =~= few.push(n - 1));
    }
    assert(of =~= Seq::new(n, |i: int| i));
}

/// Without a key all rows are one group, in their order.
pub(super) proof fn lemma_one_group(
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    rows: Tuples,
    keyed: Seq<Seq<Value>>,
    groups: Seq<Group>,
)
    requires
        keys_one(by, rows, keyed),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] keyed[i]).len() == 0,
        if rows.len() == 0 {
            groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
        } else {
            is_grouped(rows, by, groups)
        },
    ensures
        is_grouping(keyed.map_values(|of: Seq<Value>| as_fates(of)), false, members_of(groups)),
{
    let n = rows.len();
    if n > 0 {
        assert(keyed[0] =~= Seq::empty());
        lemma_has_group(by, rows, keyed, groups, 0);
        assert(groups.len() > 0);
        assert forall|g: int| 0 <= g < groups.len() implies (#[trigger] groups[g]).values == Seq::<
            Value,
        >::empty() by {
            lemma_members(by, rows, keyed, groups, g);
            assert(keyed[groups[g].rows[0]] =~= Seq::empty());
        }
        if groups.len() > 1 {
            assert(as_keys(groups[0].values) != as_keys(groups[1].values));
        }
        lemma_members(by, rows, keyed, groups, 0);
        assert forall|i: int| #[trigger] groups[0].rows.contains(i) <==> 0 <= i < n by {
            if 0 <= i < n {
                assert(keyed[i] =~= Seq::empty());
            }
        }
        lemma_in_turn(groups[0].rows, n);
        assert(groups.len() == 1);
    } else {
        assert(groups[0].rows =~= Seq::new(n, |i: int| i));
    }
    assert(members_of(groups)[0] == Seq::new(n, |i: int| i));
    assert(members_of(groups) =~= seq![Seq::new(n, |i: int| i)]);
}

// ------------------------------------------------------------------ the row of a group
/// A row of a `summarize` is its columns, one put after the other.
pub(super) proof fn lemma_row_is(names: Seq<Text>, values: Seq<Value>, n: nat)
    requires
        n <= names.len(),
        names.len() == values.len(),
        forall|c: int| 0 <= c < names.len() ==> doubled(#[trigger] names[c]) == names[c],
    ensures
        summary_row(names, values, n) == over(
            Seq::empty(),
            Seq::new(n, |c: int| (names[c], values[c])),
        ),
    decreases n,
{
    let all = Seq::new(n, |c: int| (names[c], values[c]));
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_row_is(names, values, m);
        assert(all.drop_last() =~= Seq::new(m, |c: int| (names[c], values[c])));
        assert(kept_as(Map::empty(), names[m as int]) == names[m as int]);
    }
}

/// Columns put after others are all of them put in turn.
pub(super) proof fn lemma_over_twice(r: Record, a: Record, b: Record)
    ensures
        over(over(r, a), b) == over(r, a + b),
    decreases b.len(),
{
    if b.len() > 0 {
        lemma_over_twice(r, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    } else {
        assert(a + b =~= a);
    }
}

/// The row that a `group` makes of a key and of what its aggregates say is the stage's.
pub(super) proof fn lemma_row_made(
    names: Seq<Text>,
    of: Seq<Value>,
    said: Seq<Value>,
    own: Seq<Text>,
    row: Record,
)
    requires
        names.len() == of.len() + said.len(),
        own.len() == said.len(),
        forall|c: int| 0 <= c < names.len() ==> doubled(#[trigger] names[c]) == names[c],
        forall|c: int| 0 <= c < of.len() ==> with_ints(#[trigger] of[c]) == of[c],
        forall|k: int| 0 <= k < said.len() ==> #[trigger] own[k] == names[of.len() + k],
        row == over(
            over(Seq::empty(), Seq::new(of.len(), |c: int| (names[c], with_ints(of[c])))),
            Seq::new(said.len(), |k: int| (own[k], said[k])),
        ),
    ensures
        row == summary_row(names, of + said, names.len()),
{
    let a = Seq::new(of.len(), |c: int| (names[c], with_ints(of[c])));
    let b = Seq::new(said.len(), |k: int| (own[k], said[k]));
    lemma_over_twice(Seq::empty(), a, b);
    lemma_row_is(names, of + said, names.len());
    assert(a + b =~= Seq::new(names.len(), |c: int| (names[c], (of + said)[c])));
}

/// Such a row has the texts that its columns have.
pub(super) proof fn lemma_row_fits(q: Asked, u: Tabled, names: Seq<Text>, values: Seq<Value>)
    requires
        u.stored == Map::<Text, Text>::empty(),
        u.columns.len() == names.len(),
        values.len() == names.len(),
        all_differ(names),
        forall|c: int| 0 <= c < names.len() ==> (#[trigger] u.columns[c]).0 == names[c],
        forall|c: int| 0 <= c < names.len() ==> doubled(#[trigger] names[c]) == names[c],
        forall|c: int|
            0 <= c < names.len() && (#[trigger] u.columns[c]).1 == Type::Str ==> !(one(
                values[c],
            ) is Missing),
    ensures
        fits_row(q, u, summary_row(names, values, names.len())),
{
    let set = Seq::new(names.len(), |c: int| (names[c], values[c]));
    let none: Record = Seq::empty();
    let row = summary_row(names, values, names.len());
    lemma_row_is(names, values, names.len());
    assert(in_order(none));
    lemma_over_in_order(none, set);
    lemma_over_map(none, set);
    lemma_filled(set, names);
    assert(as_map(row) =~= as_map(set)) by {
        assert(as_map(none) =~= Map::empty());
    }
    assert forall|name: Text| #[trigger]
        found(u.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
        row,
    ).contains_key(kept_as(u.stored, name)) && !(one(
        as_map(row)[kept_as(u.stored, name)],
    ) is Missing) by {
        lemma_found_typed(u.columns, name, Type::Str);
        let c = choose|c: int|
            0 <= c < u.columns.len() && #[trigger] u.columns[c] == (name, Type::Str);
        assert(names[c] == name);
        assert(set[c].1 == values[c]);
    }
}

} // verus!

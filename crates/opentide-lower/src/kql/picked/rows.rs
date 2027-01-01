//! One row of each group, as it is, is what `arg_max(t, *)` and `arg_min(t, *)` allow (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #6015
use opentide_semantics::env::as_map;
use opentide_semantics::env::{Fate, Stop};
use opentide_semantics::value::{Record, Text, Value, column, in_order, key, one, over, two_to};
use vstd::prelude::*;

use super::super::extended::item_value;
use super::super::grouped::{all_differ, lemma_flat_ok};
use super::super::meaning::tables::grouped::{
    Gets, aggregate_at, aggregates_of, arg_star, at_a_row, better, gets_of, gets_value,
    gives_a_row, gives_several, gives_the_row, has_star, in_a_group, is_grouping, keys_at, keys_of,
    member, of_group, picked_row, picks_a_row, rows_at, same_keys, several_of, shows_alike,
    stop_of, summary_row, values_at,
};
use super::super::meaning::tables::rows::names_of;
use super::super::meaning::tables::{cell, on_row};
use super::super::meaning::values::{held_as, reading};
use super::super::meaning::{Asked, Tabled, found, kept_as, loose, value};
use super::super::projected::lemma_filled;
use super::super::tree::{Argument, Call, Expr, Gives, Item, Says, Stage};
use super::super::types::Type;
use super::columns::*;
use super::*;
use crate::esql::value::doubled;
use crate::told::applied::{lemma_column_there, lemma_over_in_order, lemma_over_map};
use crate::told::outcomes::just;

/// Shows what a literal is, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Outcomes that are these values.
pub(super) open spec fn fates_of(of: Seq<Value>) -> Seq<Fate<Value>> {
    of.map_values(|v: Value| Ok::<Value, Stop>(v))
}

/// The outcomes of the keys at each row: its cells.
pub(super) open spec fn keys_fates(t: Tabled, rows: Seq<Record>, names: Seq<Text>) -> Seq<
    Seq<Fate<Value>>,
> {
    rows.map_values(|row: Record| fates_of(cells_of(t, row, names)))
}

/// The outcomes of the value that a row is picked by, at each row of a group: none for
/// `take_any`.
pub(super) open spec fn x_fates(t: Tabled, members: Seq<Record>, x: Option<Text>) -> Seq<
    Fate<Value>,
> {
    match x {
        Some(x) => members.map_values(|row: Record| Ok::<Value, Stop>(cell(t, row, x))),
        None => Seq::empty(),
    }
}

/// What the aggregate gives of a picked row: its `x`, then every other column.
pub(super) open spec fn said_cells(t: Tabled, row: Record, by: Seq<Text>, shown: Shown) -> Seq<
    Value,
> {
    cells_of(t, row, x_list(by, shown) + after(t, by, shown))
}

/// The same as an outcome.
pub(super) open spec fn said_of(t: Tabled, row: Record, by: Seq<Text>, shown: Shown) -> Fate<
    Seq<Value>,
> {
    Ok::<Seq<Value>, Stop>(said_cells(t, row, by, shown))
}

/// What a column's name may come to is its cell.
pub(super) proof fn lemma_name_said(q: Asked, t: Tabled, row: Record, e: Expr, name: Text)
    requires
        column_said(e) == Some(name),
        found(t.columns, name) is Some,
        one(cell(t, row, name)) == cell(t, row, name),
    ensures
        value(on_row(q, t, row), e)(Ok::<Value, Stop>(cell(t, row, name))),
{
    let here = on_row(q, t, row);
    let ty = found(t.columns, name)->0;
    let held = column(Value::Map(row), kept_as(t.stored, name));
    let v = cell(t, row, name);
    let may = just(v);
    assert(may(Ok::<Value, Stop>(v)));
    if !(one(held) is Missing && (ty == Type::Str || ty == Type::Unknown)) {
        assert(v == held);
        assert(held_as(held, ty)(Ok::<Value, Stop>(v))) by {
            if loose(ty) {
                assert(reading(held, false, v));
            }
        }
    }
}

/// The same where the list of one that picks is not the stage's.
pub(super) proof fn lemma_keys_said_of(
    q: Asked,
    t: Tabled,
    s: Stage,
    aggs: Seq<Item>,
    rows: Seq<Record>,
)
    requires
        s.is is Summarize,
        picks_some(keys_of(s), aggs),
        picks_from(t, picked_by(keys_of(s), aggs), shown_of(aggs)),
        forall|i: int|
            0 <= i < rows.len() ==> picks_at(
                t,
                #[trigger] rows[i],
                picked_by(keys_of(s), aggs),
                shown_of(aggs),
            ),
    ensures
        ({
            let ks = keys_fates(t, rows, few_of(picked_by(keys_of(s), aggs), shown_of(aggs)));
            keys_at(q, t, s, rows, ks) && stop_of(ks.flatten()) is None
        }),
{
    let keys = keys_of(s);
    let by = picked_by(keys, aggs);
    let few = few_of(by, shown_of(aggs));
    let ks = keys_fates(t, rows, few);
    assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] ks[i]).len() == keys.len()
        && forall|j: int|
        0 <= j < keys.len() ==> match keys[j].gives {
            Gives::Named(_, Some(e)) => value(on_row(q, t, rows[i]), e)(#[trigger] ks[i][j]),
            Gives::Unnamed(e) => value(on_row(q, t, rows[i]), e)(#[trigger] ks[i][j]),
            _ => false,
        } by {
        assert forall|j: int| 0 <= j < keys.len() implies match keys[j].gives {
            Gives::Named(_, Some(e)) => value(on_row(q, t, rows[i]), e)(#[trigger] ks[i][j]),
            Gives::Unnamed(e) => value(on_row(q, t, rows[i]), e)(#[trigger] ks[i][j]),
            _ => false,
        } by {
            let name = few[j];
            assert(key_column(keys[j]) is Some);
            assert(name == by[j] && by[j] == key_column(keys[j])->0);
            assert(picks_at(t, rows[i], by, shown_of(aggs)));
            assert(is_simple(cell(t, rows[i], by[j])));
            assert(found(t.columns, by[j]) is Some);
            lemma_name_said(q, t, rows[i], item_value(keys[j]), name);
            assert(ks[i][j] == Ok::<Value, Stop>(cell(t, rows[i], name)));
        }
    }
    assert forall|i: int, j: int| 0 <= i < ks.len() && 0 <= j < ks[i].len() implies (
    #[trigger] ks[i][j]) is Ok by {}
    lemma_flat_ok(ks);
}

/// The keys at each row are its cells.
pub(super) proof fn lemma_keys_said(q: Asked, t: Tabled, s: Stage, rows: Seq<Record>)
    requires
        s.is is Summarize,
        picks_some(keys_of(s), aggregates_of(s)),
        picks_from(t, picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
        forall|i: int|
            0 <= i < rows.len() ==> picks_at(
                t,
                #[trigger] rows[i],
                picked_by(keys_of(s), aggregates_of(s)),
                shown_of(aggregates_of(s)),
            ),
    ensures
        ({
            let ks = keys_fates(
                t,
                rows,
                few_of(picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
            );
            keys_at(q, t, s, rows, ks) && stop_of(ks.flatten()) is None
        }),
{
    lemma_keys_said_of(q, t, s, aggregates_of(s), rows);
}

/// Plain values of one key are one.
pub(super) proof fn lemma_simple_key(a: Value, b: Value)
    requires
        is_simple(a),
        is_simple(b),
        key(a) == key(b),
    ensures
        a == b,
{
    let n = two_to(1074);
    lemma_two_to(1074);
    if a is Int && b is Int {
        let (x, y) = (a->Int_0, b->Int_0);
        assert(x * n == y * n && n > 0 ==> x == y) by (nonlinear_arith);
    }
}

proof fn lemma_two_to(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to((n - 1) as nat);
    }
}

/// The keys of two rows are one exactly where their cells are.
proof fn lemma_rows_keys(t: Tabled, a: Record, b: Record, by: Seq<Text>, shown: Shown)
    requires
        shown.ordered ==> by.len() > 0,
        few_of(by, shown).len() > 0,
        picks_at(t, a, by, shown),
        picks_at(t, b, by, shown),
    ensures
        same_keys(
            fates_of(cells_of(t, a, few_of(by, shown))),
            fates_of(cells_of(t, b, few_of(by, shown))),
        ) <==> is_one_group(t, a, b, few_of(by, shown)),
{
    let few = few_of(by, shown);
    let (x, y) = (cells_of(t, a, few), cells_of(t, b, few));
    if same_keys(fates_of(x), fates_of(y)) {
        assert forall|j: int| 0 <= j < few.len() implies x[j] == y[j] by {
            assert(key(fates_of(x)[j]->Ok_0) == key(fates_of(y)[j]->Ok_0));
            assert(few[j] == by[j]);
            assert(is_simple(cell(t, a, by[j])));
            assert(is_simple(cell(t, b, by[j])));
            lemma_simple_key(x[j], y[j]);
        }
        assert(x =~= y);
    }
}

/// Such groups are those that KQL makes.
pub(super) proof fn lemma_groups_said(
    t: Tabled,
    rows: Seq<Record>,
    by: Seq<Text>,
    groups: Seq<Seq<int>>,
    shown: Shown,
)
    requires
        shown.ordered ==> by.len() > 0,
        few_of(by, shown).len() > 0,
        forall|i: int| 0 <= i < rows.len() ==> picks_at(t, #[trigger] rows[i], by, shown),
        groups_rows(t, rows, few_of(by, shown), groups),
    ensures
        is_grouping(keys_fates(t, rows, few_of(by, shown)), true, groups),
{
    let few = few_of(by, shown);
    let ks = keys_fates(t, rows, few);
    assert forall|g: int, k: int, m: int|
        0 <= g < groups.len() && 0 <= k < m < groups[g].len() implies #[trigger] groups[g][k]
        < #[trigger] groups[g][m] && same_keys(ks[groups[g][k]], ks[groups[g][m]]) by {
        let (a, b) = (groups[g][k], groups[g][m]);
        assert(picks_at(t, rows[a], by, shown) && picks_at(t, rows[b], by, shown));
        lemma_rows_keys(t, rows[a], rows[b], by, shown);
    }
    assert forall|g: int, h: int| 0 <= g < h < groups.len() implies !same_keys(
        ks[(#[trigger] groups[g])[0]],
        ks[(#[trigger] groups[h])[0]],
    ) by {
        let (a, b) = (groups[g][0], groups[h][0]);
        assert(picks_at(t, rows[a], by, shown) && picks_at(t, rows[b], by, shown));
        lemma_rows_keys(t, rows[a], rows[b], by, shown);
    }
    assert forall|i: int| 0 <= i < ks.len() implies #[trigger] in_a_group(groups, i) by {
        assert(in_a_group(groups, i));
    }
}

/// The aggregate gives the row that it picks.
pub(super) proof fn lemma_gives_the_row(aggs: Seq<Item>)
    requires
        aggs.len() == 1,
        pick_of(aggs[0]) is Some,
    ensures
        gives_the_row(aggs),
{
    letters!["arg_max" "arg_min" "percentiles" "take_any" "any"];
    let c = call_of(aggs);
    assert(c.name@ != "percentiles"@);
    assert(gives_several(item_value(aggs[0])));
    assert(gives_a_row(aggs[0]));
}

/// Filters by tests that say the same of each place are one.
proof fn lemma_kept_same(all: Seq<int>, a: spec_fn(int) -> bool, b: spec_fn(int) -> bool)
    requires
        forall|i: int| 0 <= i < all.len() ==> a(#[trigger] all[i]) == b(all[i]),
    ensures
        all.filter(a) == all.filter(b),
    decreases all.len(),
{
    reveal(Seq::filter);
    if all.len() > 0 {
        let few = all.drop_last();
        assert forall|i: int| 0 <= i < few.len() implies a(#[trigger] few[i]) == b(few[i]) by {
            assert(few[i] == all[i]);
        }
        lemma_kept_same(few, a, b);
        assert(a(all[all.len() - 1]) == b(all[all.len() - 1]));
    }
}

/// A row that no row of the group is better than is what `arg_max` may give.
#[verifier::spinoff_prover]
proof fn lemma_best_of(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    e: Expr,
    c: Call,
    xs: Seq<Fate<Value>>,
    ys: Seq<Fate<Value>>,
    pos: int,
    f: Fate<Seq<Value>>,
)
    requires
        q.group is Some,
        e.says == Says::Call(c),
        picks_a_row(c.name@),
        c.name@ != "percentiles"@,
        values_at(q, e, 0, xs),
        stop_of(xs) is None,
        0 <= pos < q.group->0.of.len(),
        xs.len() == q.group->0.of.len(),
        picked_row(q, t, e, q.group->0.of[pos], gets_of(t, keys, c, c.args@.len()), ys, f),
        ys.len() > 0,
        ys[0] == xs[pos],
        xs[pos]->Ok_0 is Missing ==> forall|k: int|
            0 <= k < xs.len() ==> (#[trigger] xs[k])->Ok_0 is Missing,
        forall|k: int|
            0 <= k < xs.len() && !((#[trigger] xs[k])->Ok_0 is Missing) ==> !better(
                xs[k]->Ok_0,
                xs[pos]->Ok_0,
                c.name@ == "arg_max"@ || c.name@ == "argmax"@,
            ),
    ensures
        several_of(q, t, keys, e, xs, f),
{
    let n = q.group->0.of.len();
    let all = Seq::new(n, |i: int| i);
    let keep = |i: int| !(xs[i]->Ok_0 is Missing);
    let counted = all.filter(keep);
    assert forall|j: int| #[trigger] counted.contains(j) implies 0 <= j < n && keep(j) by {
        all.lemma_filter_contains_rev(keep, j);
        let m = choose|m: int| 0 <= m < counted.len() && counted[m] == j;
        all.lemma_filter_pred(keep, m);
    }
    if counted.len() != 0 {
        let j = counted[0];
        assert(counted.contains(j));
        assert(!(xs[pos]->Ok_0 is Missing));
        assert(all[pos] == pos);
        all.lemma_filter_contains(keep, pos);
    }
    // The meaning's closures are its own: any that say the same keep the same places.

    assert forall|place: spec_fn(int) -> int, test: spec_fn(int) -> bool|
        (forall|i: int| 0 <= i < n ==> #[trigger] place(i) == i) && (forall|i: int|
            0 <= i < n ==> #[trigger] test(i) == keep(i)) implies #[trigger] Seq::new(
        n,
        place,
    ).filter(test) == counted by {
        assert(Seq::new(n, place) =~= all);
        assert forall|i: int| 0 <= i < all.len() implies test(#[trigger] all[i]) == keep(
            all[i],
        ) by {
            assert(all[i] == i);
        }
        lemma_kept_same(all, test, keep);
    }
    assert(at_a_row(q.group->0.of, pos, ys));
}

/// What the aggregate takes after `x` is the cell of the picked row in that column.
proof fn lemma_got(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    few: Seq<Record>,
    row: Record,
    m: int,
)
    requires
        picks_some(keys, aggs),
        picks_from(t, picked_by(keys, aggs), shown_of(aggs)),
        picks_at(t, row, picked_by(keys, aggs), shown_of(aggs)),
        x_list(picked_by(keys, aggs), shown_of(aggs)).len() <= m < x_list(
            picked_by(keys, aggs),
            shown_of(aggs),
        ).len() + after(t, picked_by(keys, aggs), shown_of(aggs)).len(),
    ensures
        ({
            let c = call_of(aggs);
            let gets = gets_of(t, keys, c, c.args@.len());
            let by = picked_by(keys, aggs);
            let name = after(t, by, shown_of(aggs))[m - x_list(by, shown_of(aggs)).len()];
            &&& m < gets.len()
            &&& gets_value(
                of_group(q, t, few),
                t,
                item_value(aggs[0]),
                row,
                gets[m],
                Ok::<Value, Stop>(cell(t, row, name)),
            )
        }),
{
    let (by, shown) = (picked_by(keys, aggs), shown_of(aggs));
    lemma_pick_gets(t, keys, aggs);
    if shown.names is Some {
        let c = call_of(aggs);
        let rest = after(t, by, shown);
        let k = x_list(by, shown).len();
        let name = rest[m - k];
        let a = match c.args@[m] {
            Argument::Of(a) => a,
            _ => arbitrary(),
        };
        assert(argument_column(c.args@[(m - k) + k]) == Some(rest[m - k]));
        assert(c.args@[m] == Argument::Of(a) && column_said(a) == Some(name));
        assert(name == named_in(shown)[m - k]);
        assert(found(t.columns, named_in(shown)[m - k]) is Some);
        assert(one(cell(t, row, named_in(shown)[m - k])) == cell(t, row, name));
        lemma_name_said(q, t, row, a, name);
        assert(member(of_group(q, t, few), row) == on_row(q, t, row));
    }
}

/// What is picked of a group is what the call alone may give of it.
pub(super) proof fn lemma_picked_said(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    rows: Seq<Record>,
    members: Seq<int>,
    pick: int,
)
    requires
        picks_some(keys, aggs),
        picks_from(t, picked_by(keys, aggs), shown_of(aggs)),
        forall|i: int|
            0 <= i < rows.len() ==> picks_at(
                t,
                #[trigger] rows[i],
                picked_by(keys, aggs),
                shown_of(aggs),
            ),
        forall|k: int| 0 <= k < members.len() ==> 0 <= #[trigger] members[k] < rows.len(),
        is_best(
            t,
            rows,
            members,
            pick,
            greatest_of(aggs),
            x_of(picked_by(keys, aggs), shown_of(aggs)),
        ),
    ensures
        several_of(
            of_group(q, t, rows_at(rows, members)),
            t,
            keys,
            item_value(aggs[0]),
            x_fates(t, rows_at(rows, members), x_of(picked_by(keys, aggs), shown_of(aggs))),
            said_of(t, rows[pick], picked_by(keys, aggs), shown_of(aggs)),
        ),
{
    if shown_of(aggs).ordered {
        lemma_best_said(q, t, keys, aggs, rows, members, pick);
    } else {
        lemma_any_said(q, t, keys, aggs, rows, members, pick);
    }
}

/// What the aggregate gives a group is what it gives of the picked row.
pub(super) proof fn lemma_aggregate_said(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    members: Seq<int>,
    pick: int,
)
    requires
        s.is is Summarize,
        picks_some(keys_of(s), aggregates_of(s)),
        picks_from(t, picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
        forall|i: int|
            0 <= i < rows.len() ==> picks_at(
                t,
                #[trigger] rows[i],
                picked_by(keys_of(s), aggregates_of(s)),
                shown_of(aggregates_of(s)),
            ),
        forall|k: int| 0 <= k < members.len() ==> 0 <= #[trigger] members[k] < rows.len(),
        is_best(
            t,
            rows,
            members,
            pick,
            greatest_of(aggregates_of(s)),
            x_of(picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
        ),
    ensures
        aggregate_at(
            q,
            t,
            s,
            rows_at(rows, members),
            0,
            x_fates(
                t,
                rows_at(rows, members),
                x_of(picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
            ),
            said_of(
                t,
                rows[pick],
                picked_by(keys_of(s), aggregates_of(s)),
                shown_of(aggregates_of(s)),
            ),
        ),
{
    let aggs = aggregates_of(s);
    let e = item_value(aggs[0]);
    assert(aggs[0].gives == Gives::Unnamed(e));
    letters!["arg_max" "arg_min" "percentiles" "take_any" "any"];
    assert(gives_several(e));
    lemma_picked_said(q, t, keys_of(s), aggs, rows, members, pick);
}

/// The same of `arg_max` and `arg_min`.
proof fn lemma_best_said(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    rows: Seq<Record>,
    members: Seq<int>,
    pick: int,
)
    requires
        picks_some(keys, aggs),
        picks_from(t, picked_by(keys, aggs), shown_of(aggs)),
        forall|i: int|
            0 <= i < rows.len() ==> picks_at(
                t,
                #[trigger] rows[i],
                picked_by(keys, aggs),
                shown_of(aggs),
            ),
        forall|k: int| 0 <= k < members.len() ==> 0 <= #[trigger] members[k] < rows.len(),
        is_best(
            t,
            rows,
            members,
            pick,
            greatest_of(aggs),
            x_of(picked_by(keys, aggs), shown_of(aggs)),
        ),
        shown_of(aggs).ordered,
    ensures
        several_of(
            of_group(q, t, rows_at(rows, members)),
            t,
            keys,
            item_value(aggs[0]),
            x_fates(t, rows_at(rows, members), x_of(picked_by(keys, aggs), shown_of(aggs))),
            said_of(t, rows[pick], picked_by(keys, aggs), shown_of(aggs)),
        ),
{
    let by = picked_by(keys, aggs);
    let x = by.last();
    let shown = shown_of(aggs);
    let c = call_of(aggs);
    let e = item_value(aggs[0]);
    assert(aggs[0].gives == Gives::Unnamed(e));
    assert(gives_several(e));
    letters!["arg_max" "arg_min" "argmax" "percentiles"];
    assert(c.name@ != "percentiles"@);
    assert(picks_a_row(c.name@));
    let few = rows_at(rows, members);
    let here = of_group(q, t, few);
    let xs = x_fates(t, few, Some(x));
    let pos = choose|k: int| 0 <= k < members.len() && members[k] == pick;
    assert(0 <= pos < members.len() && members[pos] == pick);
    assert(few[pos] == rows[pick]);
    assert forall|k: int| 0 <= k < few.len() implies picks_at(t, #[trigger] few[k], by, shown) by {
        assert(few[k] == rows[members[k]]);
        assert(picks_at(t, rows[members[k]], by, shown));
    }
    assert(found(t.columns, by[by.len() - 1]) is Some);
    let a = match c.args@[0] {
        Argument::Of(a) => a,
        _ => arbitrary(),
    };
    assert(c.args@.len() >= 2 && column_said(a) == Some(x) && c.args@[0] == Argument::Of(a));
    assert(values_at(here, e, 0, xs)) by {
        reveal(values_at);
        assert forall|k: int| 0 <= k < few.len() implies match c.args@[0] {
            Argument::Of(a) => value(member(here, few[k]), a)(#[trigger] xs[k]),
            _ => false,
        } by {
            assert(picks_at(t, few[k], by, shown));
            lemma_name_said(q, t, few[k], a, x);
            assert(member(here, few[k]) == on_row(q, t, few[k]));
        }
    }
    assert forall|k: int| 0 <= k < xs.len() implies (#[trigger] xs[k]) is Ok by {}
    assert(stop_of(xs) is None);
    let gets = gets_of(t, keys, c, c.args@.len());
    lemma_pick_gets(t, keys, aggs);
    assert(gets.len() == 1 + after(t, by, shown).len() && gets[0] == Gets::Arg(0));
    assert(x_list(by, shown) == seq![x]);
    let names = seq![x] + after(t, by, shown);
    let ys = fates_of(said_cells(t, rows[pick], by, shown));
    let f = said_of(t, rows[pick], by, shown);
    assert(picked_row(here, t, e, rows[pick], gets, ys, f)) by {
        assert forall|m: int| 0 <= m < gets.len() implies gets_value(
            here,
            t,
            e,
            rows[pick],
            gets[m],
            #[trigger] ys[m],
        ) by {
            assert(ys[m] == Ok::<Value, Stop>(cell(t, rows[pick], names[m])));
            if m == 0 {
                assert(gets[m] == Gets::Arg(0));
                assert(picks_at(t, few[pos], by, shown));
                lemma_name_said(q, t, rows[pick], a, x);
                assert(member(here, rows[pick]) == on_row(q, t, rows[pick]));
            } else {
                lemma_got(q, t, keys, aggs, few, rows[pick], m);
            }
        }
        assert forall|m: int| 0 <= m < ys.len() implies (#[trigger] ys[m]) is Ok by {}
        assert(stop_of(ys) is None);
        assert(ys.map_values(|y: Fate<Value>| y->Ok_0) =~= said_cells(t, rows[pick], by, shown));
    }
    assert(ys.len() > 0 && ys[0] == xs[pos]);
    let greatest = greatest_of(aggs);
    assert(greatest == (c.name@ == "arg_max"@ || c.name@ == "argmax"@));
    assert forall|k: int| 0 <= k < xs.len() implies xs[pos]->Ok_0 is Missing ==> (
    #[trigger] xs[k])->Ok_0 is Missing by {
        assert(few[k] == rows[members[k]]);
    }
    assert forall|k: int|
        0 <= k < xs.len() && !((#[trigger] xs[k])->Ok_0 is Missing) implies !better(
        xs[k]->Ok_0,
        xs[pos]->Ok_0,
        greatest,
    ) by {
        assert(few[k] == rows[members[k]]);
    }
    lemma_best_of(here, t, keys, e, c, xs, ys, pos, f);
}

/// The same of `take_any`.
proof fn lemma_any_said(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    rows: Seq<Record>,
    members: Seq<int>,
    pick: int,
)
    requires
        picks_some(keys, aggs),
        picks_from(t, picked_by(keys, aggs), shown_of(aggs)),
        forall|i: int|
            0 <= i < rows.len() ==> picks_at(
                t,
                #[trigger] rows[i],
                picked_by(keys, aggs),
                shown_of(aggs),
            ),
        forall|k: int| 0 <= k < members.len() ==> 0 <= #[trigger] members[k] < rows.len(),
        is_best(
            t,
            rows,
            members,
            pick,
            greatest_of(aggs),
            x_of(picked_by(keys, aggs), shown_of(aggs)),
        ),
        !shown_of(aggs).ordered,
    ensures
        several_of(
            of_group(q, t, rows_at(rows, members)),
            t,
            keys,
            item_value(aggs[0]),
            x_fates(t, rows_at(rows, members), x_of(picked_by(keys, aggs), shown_of(aggs))),
            said_of(t, rows[pick], picked_by(keys, aggs), shown_of(aggs)),
        ),
{
    let by = picked_by(keys, aggs);
    let shown = shown_of(aggs);
    let c = call_of(aggs);
    let e = item_value(aggs[0]);
    assert(aggs[0].gives == Gives::Unnamed(e));
    letters!["arg_max" "arg_min" "argmax" "argmin" "percentiles" "take_any" "any"];
    assert(c.name@ == "take_any"@);
    assert(gives_several(e));
    assert(c.name@ != "percentiles"@);
    assert(!picks_a_row(c.name@));
    let few = rows_at(rows, members);
    let here = of_group(q, t, few);
    let pos = choose|k: int| 0 <= k < members.len() && members[k] == pick;
    assert(0 <= pos < members.len() && members[pos] == pick);
    assert(few[pos] == rows[pick]);
    let gets = gets_of(t, keys, c, c.args@.len());
    lemma_pick_gets(t, keys, aggs);
    let names = after(t, by, shown);
    assert(x_list(by, shown) =~= Seq::empty());
    let ys = fates_of(said_cells(t, rows[pick], by, shown));
    let f = said_of(t, rows[pick], by, shown);
    assert(x_list(by, shown) + names =~= names);
    assert(picked_row(here, t, e, rows[pick], gets, ys, f)) by {
        assert forall|m: int| 0 <= m < gets.len() implies gets_value(
            here,
            t,
            e,
            rows[pick],
            gets[m],
            #[trigger] ys[m],
        ) by {
            assert(ys[m] == Ok::<Value, Stop>(cell(t, rows[pick], names[m])));
            assert(picks_at(t, rows[pick], by, shown));
            lemma_got(q, t, keys, aggs, few, rows[pick], m);
        }
        assert forall|m: int| 0 <= m < ys.len() implies (#[trigger] ys[m]) is Ok by {}
        assert(stop_of(ys) is None);
        assert(ys.map_values(|y: Fate<Value>| y->Ok_0) =~= said_cells(t, rows[pick], by, shown));
    }
    assert(at_a_row(few, pos, ys));
}

/// No aggregate's outcome is a stop.
pub(super) proof fn lemma_vs_said(vs: Seq<Seq<Fate<Seq<Value>>>>)
    requires
        forall|g: int| 0 <= g < vs.len() ==> (#[trigger] vs[g]).len() == 1 && vs[g][0] is Ok,
    ensures
        stop_of(vs.flatten()) is None,
{
    assert forall|g: int, k: int| 0 <= g < vs.len() && 0 <= k < vs[g].len() implies (
    #[trigger] vs[g][k]) is Ok by {}
    lemma_flat_ok(vs);
}

/// One list of values, joined, is itself.
pub(super) proof fn lemma_flat_one(vs: Seq<Fate<Seq<Value>>>, said: Seq<Value>)
    requires
        vs == seq![Ok::<Seq<Value>, Stop>(said)],
    ensures
        vs.map_values(|v: Fate<Seq<Value>>| v->Ok_0).flatten() == said,
{
    let of = vs.map_values(|v: Fate<Seq<Value>>| v->Ok_0);
    assert(of =~= seq![said]);
    seq![said].lemma_flatten_one_element();
}

/// A picked row is one of its group, whose first row has the same keys.
pub(super) proof fn lemma_pick_in(
    t: Tabled,
    rows: Seq<Record>,
    keys: Seq<Text>,
    groups: Seq<Seq<int>>,
    g: int,
    pick: int,
)
    requires
        groups_rows(t, rows, keys, groups),
        0 <= g < groups.len(),
        groups[g].contains(pick),
    ensures
        groups[g].len() > 0,
        0 <= groups[g][0] < rows.len(),
        0 <= pick < rows.len(),
        cells_of(t, rows[groups[g][0]], keys) == cells_of(t, rows[pick], keys),
{
    let k = choose|k: int| 0 <= k < groups[g].len() && groups[g][k] == pick;
    assert(groups[g].len() > 0);
    if k > 0 {
        assert(groups[g][0] < groups[g][k]);
        assert(is_one_group(t, rows[groups[g][0]], rows[groups[g][k]], keys));
    }
}

/// The keys of the first row and what is said of the picked one are the picked one's cells.
pub(super) proof fn lemma_made_values(
    t: Tabled,
    first: Record,
    row: Record,
    by: Seq<Text>,
    shown: Shown,
)
    requires
        shown.ordered ==> by.len() > 0,
        cells_of(t, first, few_of(by, shown)) == cells_of(t, row, few_of(by, shown)),
    ensures
        cells_of(t, first, few_of(by, shown)) + said_cells(t, row, by, shown) == cells_of(
            t,
            row,
            names_for(t, by, shown),
        ),
{
    assert(by =~= few_of(by, shown) + x_list(by, shown));
    assert(cells_of(t, row, few_of(by, shown)) + said_cells(t, row, by, shown) =~= cells_of(
        t,
        row,
        names_for(t, by, shown),
    ));
}

/// A row of a `summarize` is its columns, one put after the other.
proof fn lemma_row_of(names: Seq<Text>, values: Seq<Value>, n: nat)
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
        lemma_row_of(names, values, m);
        assert(all.drop_last() =~= Seq::new(m, |c: int| (names[c], values[c])));
        assert(kept_as(Map::empty(), names[m as int]) == names[m as int]);
    }
}

/// A row of a `summarize` holds each of its columns.
pub(super) proof fn lemma_row_holds(names: Seq<Text>, values: Seq<Value>)
    requires
        names.len() == values.len(),
        all_differ(names),
        forall|c: int| 0 <= c < names.len() ==> doubled(#[trigger] names[c]) == names[c],
    ensures
        forall|c: int|
            0 <= c < names.len() ==> column(
                Value::Map(summary_row(names, values, names.len())),
                #[trigger] names[c],
            ) == values[c],
{
    let set = Seq::new(names.len(), |c: int| (names[c], values[c]));
    let none: Record = Seq::empty();
    let row = summary_row(names, values, names.len());
    lemma_row_of(names, values, names.len());
    assert(in_order(none));
    lemma_over_in_order(none, set);
    lemma_over_map(none, set);
    lemma_filled(set, names);
    assert(as_map(row) =~= as_map(set)) by {
        assert(as_map(none) =~= Map::empty());
    }
    assert forall|c: int| 0 <= c < names.len() implies column(Value::Map(row), #[trigger] names[c])
        == values[c] by {
        assert(set[c].1 == values[c]);
        lemma_column_there(row, names[c]);
    }
}

/// A row shows in each column what a row of its cells does.
pub(super) proof fn lemma_row_shows(t: Tabled, u: Tabled, row: Record, by: Seq<Text>, shown: Shown)
    requires
        in_order(row),
        t.stored == Map::<Text, Text>::empty(),
        u.stored == Map::<Text, Text>::empty(),
        all_differ(names_for(t, by, shown)),
        u.columns.len() == names_for(t, by, shown).len(),
        forall|c: int|
            0 <= c < names_for(t, by, shown).len() ==> (#[trigger] u.columns[c]).0 == names_for(
                t,
                by,
                shown,
            )[c] && found(u.columns, names_for(t, by, shown)[c]) == found(
                t.columns,
                names_for(t, by, shown)[c],
            ) && crate::esql::value::doubled(names_for(t, by, shown)[c]) == names_for(
                t,
                by,
                shown,
            )[c],
    ensures
        shows_alike(
            u,
            row,
            summary_row(
                names_for(t, by, shown),
                cells_of(t, row, names_for(t, by, shown)),
                names_for(t, by, shown).len(),
            ),
        ),
{
    let names = names_for(t, by, shown);
    let values = cells_of(t, row, names);
    let made = summary_row(names, values, names.len());
    assert forall|c: int| 0 <= c < names.len() implies doubled(#[trigger] names[c]) == names[c] by {
        assert(u.columns[c].0 == names[c]);
    }
    lemma_row_holds(names, values);
    assert forall|c: int| 0 <= c < u.columns.len() implies cell(u, row, (#[trigger] u.columns[c]).0)
        == cell(u, made, u.columns[c].0) by {
        let name = names[c];
        assert(u.columns[c].0 == name);
        assert(values[c] == cell(t, row, name));
        assert(column(Value::Map(made), name) == values[c]);
        assert(kept_as(u.stored, name) == name);
        assert(kept_as(t.stored, name) == name);
    }
}

} // verus!

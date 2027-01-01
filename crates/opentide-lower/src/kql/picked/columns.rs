//! The columns of `arg_max(t, *)` and `arg_min(t, *)`, their names and types (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #6015
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::super::extended::item_value;
use super::super::grouped::all_differ;
use super::super::meaning::tables::grouped::{
    Gets, agg_names, aggregate_names, aggregate_types, aggregates_of, all_names, arg_star,
    column_argument, gets_name, gets_of, gives_several, has_star, is_internal, is_key,
    key_column as meaning_key, key_types, keys_of, picks_a_row, says_column, several_types,
    summary_columns, summary_names, types_given, with_types,
};
use super::super::meaning::tables::named::{apart, argument_name, first_names, name_by};
use super::super::meaning::tables::on_row;
use super::super::meaning::tables::rows::names_of;
use super::super::meaning::{Asked, Tabled, found, type_of};
use super::super::projected::{lemma_apart, lemma_found_typed};
use super::super::tree::{Argument, Call, Expr, Gives, Item, Says, Stage};
use super::super::types::Type;
use super::*;

/// Shows what a literal is, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The columns that are none of those picked by.
pub(in crate::kql) open spec fn others(t: Tabled, by: Seq<Text>) -> Seq<Text> {
    names_of(t.columns).filter(|name: Text| !by.contains(name))
}

/// What follows the columns picked by: every other one, or those named.
pub(in crate::kql) open spec fn after(t: Tabled, by: Seq<Text>, shown: Shown) -> Seq<Text> {
    match shown.names {
        None => others(t, by),
        Some(names) => names,
    }
}

/// The names of the columns that are made: those picked by, then those after them.
pub(in crate::kql) open spec fn names_for(t: Tabled, by: Seq<Text>, shown: Shown) -> Seq<Text> {
    by + after(t, by, shown)
}

/// The call that the one aggregate is.
pub(super) open spec fn call_of(aggs: Seq<Item>) -> Call {
    match item_value(aggs[0]).says {
        Says::Call(c) => c,
        _ => arbitrary(),
    }
}

/// A column of a table of names that are all apart is found as it is.
proof fn lemma_found_at(columns: Seq<(Text, Type)>, i: int)
    requires
        0 <= i < columns.len(),
        all_differ(names_of(columns)),
    ensures
        found(columns, columns[i].0) == Some(columns[i].1),
    decreases i,
{
    if i > 0 {
        let rest = columns.drop_first();
        assert(names_of(columns)[0] != names_of(columns)[i]);
        assert forall|a: int, b: int| 0 <= a < b < rest.len() implies #[trigger] names_of(rest)[a]
            != #[trigger] names_of(rest)[b] by {
            assert(names_of(columns)[a + 1] != names_of(columns)[b + 1]);
        }
        lemma_found_at(rest, i - 1);
    }
}

/// The names of the columns that a filter by name keeps are the names that it keeps.
proof fn lemma_filtered_names(columns: Seq<(Text, Type)>, by: Seq<Text>)
    ensures
        names_of(columns.filter(|c: (Text, Type)| !by.contains(c.0))) == names_of(columns).filter(
            |name: Text| !by.contains(name),
        ),
    decreases columns.len(),
{
    reveal(Seq::filter);
    let keep = |c: (Text, Type)| !by.contains(c.0);
    let kept = |name: Text| !by.contains(name);
    if columns.len() > 0 {
        let few = columns.drop_last();
        lemma_filtered_names(few, by);
        assert(names_of(columns).drop_last() =~= names_of(few));
        if keep(columns.last()) {
            assert(names_of(few.filter(keep).push(columns.last())) =~= names_of(
                few.filter(keep),
            ).push(columns.last().0));
        }
    } else {
        assert(names_of(columns.filter(keep)) =~= names_of(columns).filter(kept));
    }
}

/// Each column that is kept is one of the table, and not picked by.
proof fn lemma_other_is(t: Tabled, by: Seq<Text>, i: int)
    requires
        all_differ(names_of(t.columns)),
        0 <= i < others(t, by).len(),
    ensures
        !by.contains(others(t, by)[i]),
        found(t.columns, others(t, by)[i]) is Some,
{
    let kept = |name: Text| !by.contains(name);
    let all = names_of(t.columns);
    all.lemma_filter_pred(kept, i);
    let n = others(t, by)[i];
    all.lemma_filter_contains_rev(kept, n);
    let c = choose|c: int| 0 <= c < all.len() && all[c] == n;
    lemma_found_at(t.columns, c);
}

/// Names that are all apart stay so where some go.
proof fn lemma_filter_apart(names: Seq<Text>, kept: spec_fn(Text) -> bool)
    requires
        all_differ(names),
    ensures
        all_differ(names.filter(kept)),
    decreases names.len(),
{
    reveal(Seq::filter);
    if names.len() > 0 {
        let few = names.drop_last();
        assert forall|a: int, b: int| 0 <= a < b < few.len() implies #[trigger] few[a]
            != #[trigger] few[b] by {
            assert(names[a] != names[b]);
        }
        lemma_filter_apart(few, kept);
        let done = few.filter(kept);
        assert forall|a: int| 0 <= a < done.len() implies #[trigger] done[a] != names.last() by {
            few.lemma_filter_contains_rev(kept, done[a]);
            let c = choose|c: int| 0 <= c < few.len() && few[c] == done[a];
            assert(names[c] != names[names.len() - 1]);
        }
    }
}

/// Filters by tests that say the same of each name are one.
proof fn lemma_filter_same(names: Seq<Text>, a: spec_fn(Text) -> bool, b: spec_fn(Text) -> bool)
    requires
        forall|name: Text| #[trigger] a(name) == b(name),
    ensures
        names.filter(a) == names.filter(b),
    decreases names.len(),
{
    reveal(Seq::filter);
    if names.len() > 0 {
        lemma_filter_same(names.drop_last(), a, b);
    }
}

/// The names that are made are all apart.
pub(super) proof fn lemma_names_differ(t: Tabled, by: Seq<Text>, shown: Shown)
    requires
        all_differ(names_of(t.columns)),
        all_differ(by + named_in(shown)),
    ensures
        all_differ(names_for(t, by, shown)),
{
    if shown.names is Some {
        return;
    }
    assert(by + named_in(shown) =~= by);
    let kept = |name: Text| !by.contains(name);
    let rest = others(t, by);
    lemma_filter_apart(names_of(t.columns), kept);
    let all = names_for(t, by, shown);
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies #[trigger] all[i]
        != #[trigger] all[j] by {
        if j < by.len() {
            assert(by[i] != by[j]);
        } else if i >= by.len() {
            assert(rest[i - by.len()] != rest[j - by.len()]);
        } else {
            lemma_other_is(t, by, j - by.len());
            assert(by.contains(all[i]));
        }
    }
}

/// Each name that is made is one of a column, which is written as it is.
pub(super) proof fn lemma_made_named(t: Tabled, by: Seq<Text>, shown: Shown, c: int)
    requires
        picks_from(t, by, shown),
        0 <= c < names_for(t, by, shown).len(),
    ensures
        crate::esql::value::doubled(names_for(t, by, shown)[c]) == names_for(t, by, shown)[c],
{
    let name = names_for(t, by, shown)[c];
    if c < by.len() {
        assert(found(t.columns, by[c]) is Some);
    } else if shown.names is Some {
        assert(found(t.columns, named_in(shown)[c - by.len()]) is Some);
    } else {
        lemma_other_is(t, by, c - by.len());
    }
    let ty = found(t.columns, name)->0;
    lemma_found_typed(t.columns, name, ty);
    let i = choose|i: int| 0 <= i < t.columns.len() && #[trigger] t.columns[i] == (name, ty);
    assert(crate::esql::value::doubled(t.columns[i].0) == t.columns[i].0);
}

/// The names of the keys.
pub(super) proof fn lemma_key_said(columns: Seq<(Text, Type)>, keys: Seq<Item>, n: nat)
    requires
        n <= keys.len(),
        forall|i: int| 0 <= i < keys.len() ==> key_column(#[trigger] keys[i]) is Some,
    ensures
        first_names(columns, columns, keys, n) == keys.map_values(
            |it: Item| key_column(it)->0,
        ).take(n as int),
    decreases n,
{
    let all = keys.map_values(|it: Item| key_column(it)->0);
    if n > 0 {
        lemma_key_said(columns, keys, (n - 1) as nat);
        assert(key_column(keys[n - 1]) is Some);
        if let Gives::Unnamed(e) = keys[n - 1].gives {
            assert(name_by(columns, e) == column_said(e));
        }
        assert(all.take(n as int) =~= all.take(n - 1).push(all[n - 1]));
    } else {
        assert(all.take(0) =~= Seq::empty());
    }
}

/// No column of a table that is covered is one of the engine's own, which `*` leaves out.
proof fn lemma_none_internal(t: Tabled, free: spec_fn(Text) -> bool, told: spec_fn(Text) -> bool)
    requires
        none_internal(t.columns),
        forall|name: Text| #[trigger] free(name) == (told(name) && !is_internal(name)),
    ensures
        names_of(t.columns).filter(free) == names_of(t.columns).filter(told),
{
    let names = names_of(t.columns);
    let (a, b) = (
        |name: Text| names.contains(name) && free(name),
        |name: Text| names.contains(name) && told(name),
    );
    assert forall|name: Text| #[trigger] a(name) == b(name) by {
        if names.contains(name) {
            let i = choose|i: int| 0 <= i < names.len() && names[i] == name;
            assert(!is_internal(t.columns[i].0));
        }
    }
    lemma_filter_within(names, names, free);
    lemma_filter_within(names, names, told);
    lemma_filter_same(names, a, b);
}

/// A filter of some names is one that asks also whether a name is among more of them.
proof fn lemma_filter_within(some: Seq<Text>, all: Seq<Text>, keeps: spec_fn(Text) -> bool)
    requires
        forall|i: int| 0 <= i < some.len() ==> all.contains(#[trigger] some[i]),
    ensures
        some.filter(keeps) == some.filter(|name: Text| all.contains(name) && keeps(name)),
    decreases some.len(),
{
    reveal(Seq::filter);
    if some.len() > 0 {
        let less = some.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies all.contains(#[trigger] less[i]) by {
            assert(less[i] == some[i]);
        }
        lemma_filter_within(less, all, keeps);
        assert(all.contains(some[some.len() - 1]));
    }
}

/// What `take_any(*)` takes: every column that is no key.
proof fn lemma_gets_any(t: Tabled, keys: Seq<Item>, aggs: Seq<Item>)
    requires
        picks_rows(keys, aggs),
        none_internal(t.columns),
        shown_of(aggs).names is None,
        !shown_of(aggs).ordered,
    ensures
        ({
            let by = picked_by(keys, aggs);
            let c = call_of(aggs);
            gets_of(t, keys, c, c.args@.len()) == others(t, by).map_values(
                |name: Text| Gets::Column(name),
            )
        }),
{
    let by = picked_by(keys, aggs);
    let c = call_of(aggs);
    assert(c.args@.len() == 1 && arg_star(c.args@[0]));
    assert(gets_of(t, keys, c, 0) =~= Seq::empty());
    assert(!has_star(c, 0));
    let free = |name: Text|
        !is_key(keys, name) && !says_column(c, name, 0) && !has_star(c, 0) && !is_internal(name);
    let told = |name: Text| !is_key(keys, name) && !says_column(c, name, 0);
    let kept = |name: Text| !by.contains(name);
    assert(by =~= keys.map_values(|it: Item| key_column(it)->0));
    lemma_none_internal(t, free, told);
    assert forall|name: Text| #[trigger] told(name) == kept(name) by {
        assert(!says_column(c, name, 0));
        if is_key(keys, name) {
            let j = choose|j: int|
                0 <= j < keys.len() && meaning_key(#[trigger] keys[j]) == Some(name);
            assert(key_column(keys[j]) is Some);
            assert(by[j] == name);
        }
        if by.contains(name) {
            let j = choose|j: int| 0 <= j < by.len() && by[j] == name;
            assert(key_column(keys[j]) is Some);
            assert(meaning_key(keys[j]) == Some(name));
        }
    }
    lemma_filter_same(names_of(t.columns), told, kept);
    assert(all_names(t) == names_of(t.columns));
    assert(gets_of(t, keys, c, 1) =~= others(t, by).map_values(|name: Text| Gets::Column(name)));
}

/// What `x, *` takes: `x`, then every other column.
proof fn lemma_gets_all(t: Tabled, keys: Seq<Item>, aggs: Seq<Item>)
    requires
        picks_rows(keys, aggs),
        none_internal(t.columns),
        shown_of(aggs).names is None,
        shown_of(aggs).ordered,
    ensures
        ({
            let by = picked_by(keys, aggs);
            let c = call_of(aggs);
            gets_of(t, keys, c, c.args@.len()) == seq![Gets::Arg(0)] + others(t, by).map_values(
                |name: Text| Gets::Column(name),
            )
        }),
{
    let by = picked_by(keys, aggs);
    let c = call_of(aggs);
    let x = value_of(aggs);
    assert(c.args@.len() == 2 && arg_star(c.args@[1]));
    assert(column_argument(c.args@[0]) == Some(x));
    assert(!arg_star(c.args@[0]));
    assert(!has_star(c, 0));
    assert(gets_of(t, keys, c, 0) =~= Seq::empty());
    assert(gets_of(t, keys, c, 1) =~= seq![Gets::Arg(0)]);
    assert(!has_star(c, 1));
    let free = |name: Text|
        !is_key(keys, name) && !says_column(c, name, 1) && !has_star(c, 1) && !is_internal(name);
    let told = |name: Text| !is_key(keys, name) && !says_column(c, name, 1);
    lemma_none_internal(t, free, told);
    let kept = |name: Text| !by.contains(name);
    let few = keys.map_values(|it: Item| key_column(it)->0);
    assert forall|name: Text| #[trigger] told(name) == kept(name) by {
        assert(by =~= few.push(x));
        assert(says_column(c, name, 1) <==> name == x) by {
            if name == x {
                assert(column_argument(c.args@[0]) == Some(name));
            }
        }
        assert(is_key(keys, name) <==> few.contains(name)) by {
            if is_key(keys, name) {
                let j = choose|j: int|
                    0 <= j < keys.len() && meaning_key(#[trigger] keys[j]) == Some(name);
                assert(key_column(keys[j]) is Some);
                assert(few[j] == name);
            }
            if few.contains(name) {
                let j = choose|j: int| 0 <= j < few.len() && few[j] == name;
                assert(key_column(keys[j]) is Some);
                assert(meaning_key(keys[j]) == Some(name));
            }
        }
        assert(by.contains(name) <==> few.contains(name) || name == x) by {
            if by.contains(name) {
                let j = choose|j: int| 0 <= j < by.len() && by[j] == name;
                if j < few.len() {
                    assert(few[j] == name);
                }
            }
            if few.contains(name) {
                let j = choose|j: int| 0 <= j < few.len() && few[j] == name;
                assert(by[j] == name);
            }
            if name == x {
                assert(by[few.len() as int] == name);
            }
        }
    }
    lemma_filter_same(names_of(t.columns), told, kept);
    assert(all_names(t) == names_of(t.columns));
}

/// Arguments that are each a column by its name give each its own.
proof fn lemma_gets_named(t: Tabled, keys: Seq<Item>, c: Call, n: nat)
    requires
        n <= c.args@.len(),
        forall|i: int|
            0 <= i < c.args@.len() ==> column_argument(#[trigger] c.args@[i]) is Some && !arg_star(
                c.args@[i],
            ),
    ensures
        gets_of(t, keys, c, n) == Seq::new(n, |i: int| Gets::Arg(i)),
    decreases n,
{
    if n > 0 {
        lemma_gets_named(t, keys, c, (n - 1) as nat);
        assert(!has_star(c, c.args@.len() as int));
        assert(column_argument(c.args@[n - 1]) is Some);
    }
    assert(gets_of(t, keys, c, n) =~= Seq::new(n, |i: int| Gets::Arg(i)));
}

/// What the aggregate that picks, alone in `aggs`, takes: `x` where there is one, then what follows it.
pub(super) proof fn lemma_pick_gets(t: Tabled, keys: Seq<Item>, aggs: Seq<Item>)
    requires
        picks_rows(keys, aggs),
        picks_from(t, picked_by(keys, aggs), shown_of(aggs)),
    ensures
        ({
            let by = picked_by(keys, aggs);
            let c = call_of(aggs);
            let gets = gets_of(t, keys, c, c.args@.len());
            let rest = after(t, by, shown_of(aggs));
            let k = x_list(by, shown_of(aggs)).len();
            &&& gets.len() == k + rest.len()
            &&& shown_of(aggs).ordered ==> gets[0] == Gets::Arg(0)
            &&& forall|m: int|
                k <= m < gets.len() ==> #[trigger] gets[m] == (match shown_of(aggs).names {
                    None => Gets::Column(rest[m - k]),
                    Some(_) => Gets::Arg(m),
                })
            &&& shown_of(aggs).names is Some ==> c.args@.len() == gets.len() && forall|m: int|
                0 <= m < rest.len() ==> argument_column(c.args@[m + k]) == Some(#[trigger] rest[m])
        }),
{
    let c = call_of(aggs);
    let n = c.args@.len();
    if shown_of(aggs).names is None {
        lemma_as_they_are(t.columns);
        if shown_of(aggs).ordered {
            lemma_gets_all(t, keys, aggs);
        } else {
            lemma_gets_any(t, keys, aggs);
        }
    } else {
        let names = named_in(shown_of(aggs));
        let k = x_list(picked_by(keys, aggs), shown_of(aggs)).len();
        assert(names.len() == n - k);
        assert forall|i: int| 0 <= i < n implies column_argument(#[trigger] c.args@[i]) is Some
            && !arg_star(c.args@[i]) by {
            if i >= k {
                assert(argument_column(c.args@[i]) is Some);
            }
        }
        lemma_gets_named(t, keys, c, n);
        assert forall|m: int| 0 <= m < names.len() implies argument_column(c.args@[m + k]) == Some(
            #[trigger] names[m],
        ) by {}
    }
}

/// What the one aggregate takes: `x` where there is one, then what follows it.
pub(super) proof fn lemma_gets(t: Tabled, s: Stage)
    requires
        picks_rows(keys_of(s), aggregates_of(s)),
        picks_from(t, picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
    ensures
        ({
            let by = picked_by(keys_of(s), aggregates_of(s));
            let c = call_of(aggregates_of(s));
            let gets = gets_of(t, keys_of(s), c, c.args@.len());
            let rest = after(t, by, shown_of(aggregates_of(s)));
            let k = x_list(by, shown_of(aggregates_of(s))).len();
            &&& gets.len() == k + rest.len()
            &&& shown_of(aggregates_of(s)).ordered ==> gets[0] == Gets::Arg(0)
            &&& forall|m: int|
                k <= m < gets.len() ==> #[trigger] gets[m] == (match shown_of(
                    aggregates_of(s),
                ).names {
                    None => Gets::Column(rest[m - k]),
                    Some(_) => Gets::Arg(m),
                })
            &&& shown_of(aggregates_of(s)).names is Some ==> c.args@.len() == gets.len() && forall|
                m: int,
            |
                0 <= m < rest.len() ==> argument_column(c.args@[m + k]) == Some(#[trigger] rest[m])
        }),
{
    lemma_pick_gets(t, keys_of(s), aggregates_of(s));
}

/// What the aggregate that picks, alone in `aggs`, names its columns.
pub(super) proof fn lemma_pick_said(t: Tabled, keys: Seq<Item>, aggs: Seq<Item>)
    requires
        picks_rows(keys, aggs),
        picks_from(t, picked_by(keys, aggs), shown_of(aggs)),
    ensures
        aggs[0].gives == Gives::Unnamed(item_value(aggs[0])),
        item_value(aggs[0]).says == Says::Call(call_of(aggs)),
        gives_several(item_value(aggs[0])),
        agg_names(t, keys, call_of(aggs)) == x_list(picked_by(keys, aggs), shown_of(aggs)) + after(
            t,
            picked_by(keys, aggs),
            shown_of(aggs),
        ),
{
    letters!["arg_max" "arg_min" "argmax" "argmin" "percentiles" "take_any" "any"];
    let by = picked_by(keys, aggs);
    let c = call_of(aggs);
    let x = value_of(aggs);
    lemma_pick_gets(t, keys, aggs);
    let e = item_value(aggs[0]);
    assert(aggs[0].gives == Gives::Unnamed(e));
    assert(gives_several(e));
    assert(c.name@ != "percentiles"@);
    let k = x_list(by, shown_of(aggs)).len();
    assert(shown_of(aggs).ordered ==> picks_a_row(c.name@));
    assert(!shown_of(aggs).ordered ==> c.name@ == "take_any"@ && !picks_a_row(c.name@));
    assert(shown_of(aggs).ordered ==> argument_name(t.columns, c, 0) == Some(x)) by {
        if shown_of(aggs).ordered {
            let a = match c.args@[0] {
                Argument::Of(a) => a,
                _ => arbitrary(),
            };
            assert(column_said(a) == Some(x));
            assert(name_by(t.columns, a) == Some(x));
        }
    }
    let gets = gets_of(t, keys, c, c.args@.len());
    let rest = after(t, by, shown_of(aggs));
    if shown_of(aggs).names is Some {
        assert forall|m: int| k <= m < gets.len() implies gets_name(t, c, #[trigger] gets[m], m)
            == rest[m - k] by {
            assert(gets[m] == Gets::Arg(m));
            assert(argument_column(c.args@[(m - k) + k]) == Some(rest[m - k]));
            if let Argument::Of(a) = c.args@[m] {
                assert(name_by(t.columns, a) == Some(rest[m - k]));
            }
        }
    }
    let said = agg_names(t, keys, c);
    assert(said =~= x_list(by, shown_of(aggs)) + after(t, by, shown_of(aggs)));
}

/// The names of the stage.
proof fn lemma_names_said(t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        picks_rows(keys_of(s), aggregates_of(s)),
        picks_from(t, picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
    ensures
        summary_names(t, s) == names_for(
            t,
            picked_by(keys_of(s), aggregates_of(s)),
            shown_of(aggregates_of(s)),
        ),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let by = picked_by(keys, aggs);
    let c = call_of(aggs);
    let few = keys.map_values(|it: Item| key_column(it)->0);
    lemma_key_said(t.columns, keys, keys.len());
    assert(few.take(keys.len() as int) =~= few);
    lemma_pick_said(t, keys, aggs);
    let said = agg_names(t, keys, c);
    assert(aggregate_names(t, keys, aggs, 0) =~= Seq::empty());
    assert(aggregate_names(t, keys, aggs, 1) =~= seq![said]);
    seq![said].lemma_flatten_one_element();
    assert(by =~= few + x_list(by, shown_of(aggs)));
    let names = names_for(t, by, shown_of(aggs));
    assert(few + said =~= names);
    lemma_names_differ(t, by, shown_of(aggs));
    lemma_apart(names, names.len());
    assert(names.take(names.len() as int) =~= names);
}

/// The types of the keys are those of their columns.
pub(super) proof fn lemma_key_types_said(q: Asked, t: Tabled, s: Stage, aggs: Seq<Item>, n: nat)
    requires
        s.is is Summarize,
        picks_rows(keys_of(s), aggs),
        picks_from(t, picked_by(keys_of(s), aggs), shown_of(aggs)),
        n <= keys_of(s).len(),
    ensures
        key_types(q, t, s, n).len() == n,
        forall|i: int|
            0 <= i < n ==> Some(#[trigger] key_types(q, t, s, n)[i]) == found(
                t.columns,
                picked_by(keys_of(s), aggs)[i],
            ),
    decreases n,
{
    if n > 0 {
        let keys = keys_of(s);
        let by = picked_by(keys, aggs);
        lemma_key_types_said(q, t, s, aggs, (n - 1) as nat);
        assert(key_column(keys[n - 1]) is Some);
        assert(by[n - 1] == key_column(keys[n - 1])->0);
        assert(found(t.columns, by[n - 1]) is Some);
        let e = item_value(keys[n - 1]);
        assert(keys[n - 1].gives == Gives::Unnamed(e));
        assert(column_said(e) == Some(by[n - 1]));
        assert(Some(type_of(on_row(q, t, Seq::empty()), e)) == found(t.columns, by[n - 1]));
        assert(key_types(q, t, s, n) =~= key_types(q, t, s, (n - 1) as nat).push(
            type_of(on_row(q, t, Seq::empty()), e),
        ));
    }
}

/// The types of the columns of the aggregate that picks, alone in `aggs`.
pub(super) proof fn lemma_pick_types(q: Asked, t: Tabled, keys: Seq<Item>, aggs: Seq<Item>)
    requires
        picks_rows(keys, aggs),
        picks_from(t, picked_by(keys, aggs), shown_of(aggs)),
    ensures
        ({
            let by = picked_by(keys, aggs);
            let given = types_given(q, t, keys, item_value(aggs[0]));
            let names = x_list(by, shown_of(aggs)) + after(t, by, shown_of(aggs));
            &&& given.len() == names.len()
            &&& forall|i: int|
                0 <= i < given.len() ==> Some(#[trigger] given[i]) == found(t.columns, names[i])
        }),
{
    letters!["arg_max" "arg_min" "percentiles" "take_any" "any"];
    let by = picked_by(keys, aggs);
    let c = call_of(aggs);
    let x = value_of(aggs);
    let e = item_value(aggs[0]);
    assert(aggs[0].gives == Gives::Unnamed(e));
    assert(gives_several(e));
    assert(c.name@ != "percentiles"@);
    lemma_pick_gets(t, keys, aggs);
    let given = several_types(t, keys, c);
    assert(types_given(q, t, keys, e) == given) by {
        reveal(types_given);
    }
    let rest = after(t, by, shown_of(aggs));
    let gets = gets_of(t, keys, c, c.args@.len());
    let k = x_list(by, shown_of(aggs)).len();
    if shown_of(aggs).ordered {
        assert(column_argument(c.args@[0]) == Some(x));
        assert(by.last() == x);
        assert(found(t.columns, by[by.len() - 1]) is Some);
    }
    assert(given.len() == k + rest.len());
    let names = x_list(by, shown_of(aggs)) + rest;
    assert forall|i: int| 0 <= i < given.len() implies Some(#[trigger] given[i]) == found(
        t.columns,
        names[i],
    ) by {
        if i < k {
            assert(names[i] == x);
            assert(given[i] == given[0]);
        } else {
            let m = i - k;
            if shown_of(aggs).names is None {
                lemma_other_is(t, by, m);
            } else {
                assert(gets[m + k] == Gets::Arg(m + k));
                assert(argument_column(c.args@[m + k]) == Some(rest[m]));
                assert(found(t.columns, named_in(shown_of(aggs))[m]) is Some);
            }
            assert(names[i] == rest[m]);
            assert(given[i] == given[m + k]);
        }
    }
}

/// The types of the stage.
proof fn lemma_types_said(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        picks_rows(keys_of(s), aggregates_of(s)),
        picks_from(t, picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
    ensures
        ({
            let by = picked_by(keys_of(s), aggregates_of(s));
            let types = key_types(q, t, s, keys_of(s).len()) + aggregate_types(
                q,
                t,
                s,
                aggregates_of(s).len(),
            );
            &&& types.len() == names_for(t, by, shown_of(aggregates_of(s))).len()
            &&& forall|i: int|
                0 <= i < types.len() ==> Some(#[trigger] types[i]) == found(
                    t.columns,
                    names_for(t, by, shown_of(aggregates_of(s)))[i],
                )
        }),
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let by = picked_by(keys, aggs);
    let e = item_value(aggs[0]);
    lemma_key_types_said(q, t, s, aggs, keys.len());
    lemma_pick_types(q, t, keys, aggs);
    lemma_pick_said(t, keys, aggs);
    let given = types_given(q, t, keys, e);
    assert(aggregate_types(q, t, s, 1) =~= given) by {
        reveal_with_fuel(aggregate_types, 2);
        reveal(types_given);
        assert(aggregate_types(q, t, s, 0) =~= Seq::empty());
    }
    let types = key_types(q, t, s, keys.len()) + aggregate_types(q, t, s, aggs.len());
    let names = names_for(t, by, shown_of(aggs));
    let said = x_list(by, shown_of(aggs)) + after(t, by, shown_of(aggs));
    assert(names =~= keys.map_values(|it: Item| key_column(it)->0) + said);
    assert forall|i: int| 0 <= i < types.len() implies Some(#[trigger] types[i]) == found(
        t.columns,
        names[i],
    ) by {
        if i < keys.len() {
            assert(names[i] == by[i]);
        } else {
            assert(types[i] == given[i - keys.len()]);
            assert(names[i] == said[i - keys.len()]);
        }
    }
}

/// The columns that are picked have the names that are made, and each its type in the table.
proof fn lemma_picked_named_all(t: Tabled, by: Seq<Text>, shown: Shown)
    requires
        picks_from(t, by, shown),
        shown.names is None,
        all_differ(by),
    ensures
        names_of(picked_columns(t.columns, by, shown)) == names_for(t, by, shown),
        forall|c: int|
            0 <= c < names_for(t, by, shown).len() ==> Some(
                (#[trigger] picked_columns(t.columns, by, shown)[c]).1,
            ) == found(t.columns, names_for(t, by, shown)[c]),
{
    let names = names_for(t, by, shown);
    let ours = picked_columns(t.columns, by, shown);
    let keep = |c: (Text, Type)| !by.contains(c.0);
    let rest = t.columns.filter(keep);
    lemma_filtered_names(t.columns, by);
    assert(ours =~= by.map_values(|name: Text| (name, found(t.columns, name)->0)) + rest);
    assert(names_of(ours) =~= names);
    assert forall|c: int| 0 <= c < names.len() implies Some((#[trigger] ours[c]).1) == found(
        t.columns,
        names[c],
    ) by {
        if c < by.len() {
            assert(names[c] == by[c]);
            assert(found(t.columns, by[c]) is Some);
        } else {
            let m = c - by.len();
            assert(ours[c] == rest[m]);
            t.columns.lemma_filter_contains_rev(keep, rest[m]);
            let k = choose|k: int| 0 <= k < t.columns.len() && t.columns[k] == rest[m];
            lemma_found_at(t.columns, k);
            assert(names_of(ours)[c] == names[c]);
        }
    }
}

/// The same of each form.
pub(super) proof fn lemma_picked_named(t: Tabled, by: Seq<Text>, shown: Shown)
    requires
        picks_from(t, by, shown),
        all_differ(by),
    ensures
        names_of(picked_columns(t.columns, by, shown)) == names_for(t, by, shown),
        forall|c: int|
            0 <= c < names_for(t, by, shown).len() ==> Some(
                (#[trigger] picked_columns(t.columns, by, shown)[c]).1,
            ) == found(t.columns, names_for(t, by, shown)[c]),
{
    match shown.names {
        None => {
            lemma_picked_named_all(t, by, shown);
        },
        Some(names) => {
            let ours = picked_columns(t.columns, by, shown);
            assert(names_of(ours) =~= by + names);
            assert forall|c: int| 0 <= c < (by + names).len() implies Some((#[trigger] ours[c]).1)
                == found(t.columns, (by + names)[c]) by {
                if c < by.len() {
                    assert(found(t.columns, by[c]) is Some);
                } else {
                    assert(found(t.columns, named_in(shown)[c - by.len()]) is Some);
                }
            }
        },
    }
}

/// Columns of names that are all apart are found each with its own type.
proof fn lemma_found_each(made: Seq<(Text, Type)>, names: Seq<Text>)
    requires
        names_of(made) == names,
        all_differ(names),
    ensures
        made.len() == names.len(),
        forall|c: int|
            0 <= c < names.len() ==> (#[trigger] made[c]).0 == names[c] && found(made, names[c])
                == Some(made[c].1),
{
    assert forall|c: int| 0 <= c < names.len() implies (#[trigger] made[c]).0 == names[c] && found(
        made,
        names[c],
    ) == Some(made[c].1) by {
        assert(names_of(made)[c] == made[c].0);
        lemma_found_at(made, c);
    }
}

/// The names that are made, each with its column's type, are the columns that are picked.
proof fn lemma_typed_columns(t: Tabled, by: Seq<Text>, types: Seq<Type>, shown: Shown)
    requires
        picks_from(t, by, shown),
        all_differ(by),
        types.len() == names_for(t, by, shown).len(),
        forall|i: int|
            0 <= i < types.len() ==> Some(#[trigger] types[i]) == found(
                t.columns,
                names_for(t, by, shown)[i],
            ),
    ensures
        with_types(names_for(t, by, shown), types) == picked_columns(t.columns, by, shown),
{
    let names = names_for(t, by, shown);
    let ours = picked_columns(t.columns, by, shown);
    let made = with_types(names, types);
    lemma_picked_named(t, by, shown);
    assert(names_of(ours).len() == ours.len());
    assert forall|c: int| 0 <= c < names.len() implies #[trigger] made[c] == ours[c] by {
        assert(made[c] == (names[c], types[c]));
        assert(Some(types[c]) == found(t.columns, names[c]));
        assert(names_of(ours)[c] == ours[c].0);
    }
    assert(made =~= ours);
}

/// The columns that are picked are found each as the table has it.
proof fn lemma_picked_found(t: Tabled, by: Seq<Text>, shown: Shown)
    requires
        picks_from(t, by, shown),
        all_differ(by),
        all_differ(names_for(t, by, shown)),
    ensures
        ({
            let (made, names) = (picked_columns(t.columns, by, shown), names_for(t, by, shown));
            &&& made.len() == names.len()
            &&& forall|c: int|
                0 <= c < names.len() ==> (#[trigger] made[c]).0 == names[c] && found(made, names[c])
                    == found(t.columns, names[c])
        }),
{
    let (made, names) = (picked_columns(t.columns, by, shown), names_for(t, by, shown));
    lemma_picked_named(t, by, shown);
    lemma_found_each(made, names);
}

pub(super) proof fn lemma_picks_apart(keys: Seq<Item>, aggs: Seq<Item>)
    requires
        picks_rows(keys, aggs),
    ensures
        all_differ(picked_by(keys, aggs)),
        all_differ(picked_by(keys, aggs) + named_in(shown_of(aggs))),
{
    let (by, names) = (picked_by(keys, aggs), named_in(shown_of(aggs)));
    assert forall|i: int, j: int| 0 <= i < j < by.len() implies #[trigger] by[i]
        != #[trigger] by[j] by {
        assert((by + names)[i] != (by + names)[j]);
    }
}

proof fn lemma_from_apart(t: Tabled, by: Seq<Text>, shown: Shown)
    requires
        picks_from(t, by, shown),
    ensures
        all_differ(names_of(t.columns)),
{
}

/// The names of the columns that are picked.
proof fn lemma_picked_names(t: Tabled, by: Seq<Text>, shown: Shown)
    requires
        picks_from(t, by, shown),
        all_differ(by),
    ensures
        names_of(picked_columns(t.columns, by, shown)) == names_for(t, by, shown),
{
    lemma_picked_named(t, by, shown);
}

/// The columns of a stage are its names with its types.
proof fn lemma_typed_so(q: Asked, t: Tabled, s: Stage)
    ensures
        summary_columns(q, t, s) == with_types(
            summary_names(t, s),
            key_types(q, t, s, keys_of(s).len()) + aggregate_types(q, t, s, aggregates_of(s).len()),
        ),
{
    reveal(aggregate_types);
}

/// The columns of the stage are those picked by, then the others, as the table types them.
pub(in crate::kql) proof fn lemma_picked_columns(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
        picks_rows(keys_of(s), aggregates_of(s)),
        picks_from(t, picked_by(keys_of(s), aggregates_of(s)), shown_of(aggregates_of(s))),
    ensures
        summary_columns(q, t, s) == picked_columns(
            t.columns,
            picked_by(keys_of(s), aggregates_of(s)),
            shown_of(aggregates_of(s)),
        ),
        summary_names(t, s) == names_of(
            picked_columns(
                t.columns,
                picked_by(keys_of(s), aggregates_of(s)),
                shown_of(aggregates_of(s)),
            ),
        ),
        summary_names(t, s) == names_for(
            t,
            picked_by(keys_of(s), aggregates_of(s)),
            shown_of(aggregates_of(s)),
        ),
        all_differ(summary_names(t, s)),
        summary_columns(q, t, s).len() == summary_names(t, s).len(),
        forall|c: int|
            0 <= c < summary_names(t, s).len() ==> (#[trigger] summary_columns(q, t, s)[c]).0
                == summary_names(t, s)[c] && found(summary_columns(q, t, s), summary_names(t, s)[c])
                == found(t.columns, summary_names(t, s)[c]),
{
    hide(picks_rows);
    hide(picks_from);
    hide(names_for);
    hide(picked_columns);
    hide(summary_columns);
    hide(summary_names);
    hide(with_types);
    hide(found);
    hide(key_types);
    hide(aggregate_types);
    let by = picked_by(keys_of(s), aggregates_of(s));
    let shown = shown_of(aggregates_of(s));
    lemma_names_said(t, s);
    lemma_types_said(q, t, s);
    lemma_picks_apart(keys_of(s), aggregates_of(s));
    lemma_from_apart(t, by, shown);
    lemma_names_differ(t, by, shown);
    let types = key_types(q, t, s, keys_of(s).len()) + aggregate_types(
        q,
        t,
        s,
        aggregates_of(s).len(),
    );
    lemma_typed_columns(t, by, types, shown);
    lemma_picked_found(t, by, shown);
    lemma_typed_so(q, t, s);
    lemma_picked_names(t, by, shown);
}

} // verus!

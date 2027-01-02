//! The rows of a `GROUP-BY`, as `results` has them: what the `group` of the lowering
//! and the `map` over it give.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_exabeam::statements::{Function, Selected, Shows};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Table, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{as_keys, choices, different_keys, lacks, product};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Record, Value, column, key, lemma_one_is_settled, one, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{ListKey, MissingKey};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::raw;
#[cfg(verus_keep_ghost)]
use super::grouped_columns::{agg_places, is_made_agg};
#[cfg(verus_keep_ghost)]
use super::grouped_runs::agg_values;
#[cfg(verus_keep_ghost)]
use super::grouped_told::{key_term, lemma_key_term, list_taken, missing_taken};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Named, field_of, value_of};
#[cfg(verus_keep_ghost)]
use super::results::{self, Known, Row, Setting, picks_second};
#[cfg(verus_keep_ghost)]
use crate::form::Agg;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{aggregate_json, lemma_aggregate_says, says_aggregate};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_absent, lemma_there, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::groups::{has_key, is_said, is_simple, keys_in};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};

verus! {

// ---- The keys of a row
/// A product holds each way to take one value of every column, and nothing else.
pub proof fn lemma_product_has(columns: Seq<Seq<Value>>, v: Seq<Value>)
    ensures
        product(columns).contains(v) <==> v.len() == columns.len() && forall|j: int|
            0 <= j < columns.len() ==> (#[trigger] columns[j]).contains(v[j]),
    decreases columns.len(),
{
    let all = product(columns);
    if columns.len() == 0 {
        assert(all =~= seq![Seq::<Value>::empty()]);
        if v.len() == 0 {
            assert(v =~= Seq::<Value>::empty());
            assert(all[0] == v);
        }
    } else {
        let rest = columns.drop_last();
        let last = columns.last();
        let fronts = product(rest);
        let longer = |front: Seq<Value>| last.map_values(|x: Value| front.push(x));
        let lists = fronts.map_values(longer);
        assert(all == lists.flatten());
        lemma_flat_has(lists, v);
        if v.len() > 0 {
            lemma_product_has(rest, v.drop_last());
        }
        if all.contains(v) {
            let i = choose|i: int| 0 <= i < lists.len() && (#[trigger] lists[i]).contains(v);
            let front = fronts[i];
            assert(lists[i] == longer(front));
            let m = choose|m: int| 0 <= m < lists[i].len() && lists[i][m] == v;
            assert(v == front.push(last[m]));
            assert(v.drop_last() =~= front);
            assert(fronts.contains(front));
            assert forall|j: int| 0 <= j < columns.len() implies (#[trigger] columns[j]).contains(
                v[j],
            ) by {
                if j < rest.len() {
                    assert(rest[j] == columns[j]);
                    assert(rest[j].contains(v.drop_last()[j]));
                } else {
                    assert(last[m] == v[j]);
                }
            }
        }
        if v.len() == columns.len() && forall|j: int|
            0 <= j < columns.len() ==> (#[trigger] columns[j]).contains(v[j]) {
            assert forall|j: int| 0 <= j < rest.len() implies (#[trigger] rest[j]).contains(
                v.drop_last()[j],
            ) by {
                assert(rest[j] == columns[j]);
            }
            let i = choose|i: int| 0 <= i < fronts.len() && fronts[i] == v.drop_last();
            assert(columns[columns.len() - 1].contains(v[columns.len() - 1]));
            let m = choose|m: int| 0 <= m < last.len() && last[m] == v.last();
            assert(lists[i] == longer(fronts[i]));
            assert(lists[i][m] =~= v);
            assert(lists[i].contains(v));
        }
    }
}

/// What is in a flattened list is in one of its parts.
pub(super) proof fn lemma_flat_has(of: Seq<Seq<Seq<Value>>>, v: Seq<Value>)
    ensures
        of.flatten().contains(v) <==> exists|i: int|
            0 <= i < of.len() && (#[trigger] of[i]).contains(v),
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_first();
        lemma_flat_has(rest, v);
        let flat = of.flatten();
        assert(flat == of.first() + rest.flatten());
        if flat.contains(v) {
            let n = choose|n: int| 0 <= n < flat.len() && flat[n] == v;
            if n < of[0].len() {
                assert(of[0][n] == v);
                assert(of[0].contains(v));
            } else {
                assert(rest.flatten()[n - of[0].len()] == v);
                let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).contains(v);
                assert(of[i + 1] == rest[i]);
            }
        }
        if exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).contains(v) {
            let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).contains(v);
            if i == 0 {
                let n = choose|n: int| 0 <= n < of[0].len() && of[0][n] == v;
                assert(flat[n] == v);
            } else {
                assert(rest[i - 1] == of[i]);
                assert(rest.flatten().contains(v));
                let n = choose|n: int| 0 <= n < rest.flatten().len() && rest.flatten()[n] == v;
                assert(flat[of[0].len() + n] == v);
            }
        }
    }
}

/// The keys once each are among them all, and each of those has one of them.
pub proof fn lemma_different_has(all: Seq<Seq<Value>>)
    ensures
        forall|i: int|
            0 <= i < different_keys(all).len() ==> all.contains(#[trigger] different_keys(all)[i]),
        forall|m: int| 0 <= m < all.len() ==> has_key(different_keys(all), #[trigger] all[m]),
    decreases all.len(),
{
    if all.len() > 0 {
        let rest = all.drop_last();
        lemma_different_has(rest);
        let before = different_keys(rest);
        let now = different_keys(all);
        assert forall|i: int| 0 <= i < now.len() implies all.contains(#[trigger] now[i]) by {
            if i < before.len() {
                assert(now[i] == before[i]);
                assert(rest.contains(before[i]));
                let m = choose|m: int| 0 <= m < rest.len() && rest[m] == before[i];
                assert(all[m] == now[i]);
            } else {
                assert(all[all.len() - 1] == now[i]);
            }
        }
        assert forall|m: int| 0 <= m < all.len() implies has_key(now, #[trigger] all[m]) by {
            if m < rest.len() {
                assert(all[m] == rest[m]);
                assert(has_key(before, rest[m]));
                let g = choose|g: int|
                    0 <= g < before.len() && as_keys(#[trigger] before[g]) == as_keys(rest[m]);
                assert(now[g] == before[g]);
            } else if exists|g: int|
                0 <= g < before.len() && as_keys(#[trigger] before[g]) == as_keys(all.last()) {
                let g = choose|g: int|
                    0 <= g < before.len() && as_keys(#[trigger] before[g]) == as_keys(all.last());
                assert(now[g] == before[g]);
            } else {
                assert(now[before.len() as int] == all[m]);
            }
        }
    }
}

/// Each value that a key can be taken from is one value.
pub(super) proof fn lemma_choices_settled(v: Value, list: ListKey)
    ensures
        forall|n: int|
            0 <= n < choices(v, list).len() ==> one(#[trigger] choices(v, list)[n]) == choices(
                v,
                list,
            )[n],
{
    assert forall|n: int| 0 <= n < choices(v, list).len() implies one(
        #[trigger] choices(v, list)[n],
    ) == choices(v, list)[n] by {
        lemma_one_is_settled(v);
        if let Value::List(items) = one(v) {
            if 0 <= n < items.len() {
                lemma_one_is_settled(items[n]);
            }
        }
    }
}

/// What `results` says a key's value may be is what the node takes it from.
pub(super) proof fn lemma_is_of(
    s: Setting,
    k: Known,
    row: Record,
    keys: Seq<Named>,
    j: int,
    v: Value,
)
    requires
        0 <= j < keys.len(),
    ensures
        results::is_of(results::asked(s, k, row), results::has_list(keys), keys[j], v) <==> choices(
            key_term(s.env, keys[j], row),
            list_taken(s.env, keys),
        ).contains(v),
{
    let q = results::asked(s, k, row);
    let of = keys[j];
    let made = key_term(s.env, of, row);
    lemma_key_term(q, of);
    let own = results::grouping(q, of);
    assert(one(made) == own);
    let list = list_taken(s.env, keys);
    let from = choices(made, list);
    if results::has_list(keys) && !picks_second(s.env, "group_lists"@) && own is List {
        let items = own->List_0;
        assert(list == ListKey::Each);
        if items.len() == 0 {
            assert(from =~= seq![Value::Missing]);
            assert(from[0] == Value::Missing);
        } else {
            assert(from =~= items.map_values(|x: Value| one(x)));
            if results::is_of(q, results::has_list(keys), of, v) {
                let n = choose|n: int| 0 <= n < items.len() && one(#[trigger] items[n]) == v;
                assert(from[n] == v);
            }
            if from.contains(v) {
                let n = choose|n: int| 0 <= n < from.len() && from[n] == v;
                assert(one(items[n]) == v);
            }
        }
    } else {
        assert(from =~= seq![own]);
        assert(from[0] == own);
    }
}

/// The values that the key terms give on a row.
pub open spec fn key_terms(e: Env, keys: Seq<Named>, row: Record) -> Seq<Value> {
    Seq::new(keys.len(), |j: int| key_term(e, keys[j], row))
}

/// What a row that lacks a key does, of a group with these.
pub open spec fn missing_of(e: Env, once: bool, keys: Seq<Named>) -> MissingKey {
    if keys.len() == 0 {
        MissingKey::Same
    } else {
        missing_taken(e, once)
    }
}

/// The keys that the node takes of a row are those of the groups that `results` puts
/// it in.
pub proof fn lemma_keys_of_row(s: Setting, k: Known, once: bool, row: Record, keys: Seq<Named>)
    ensures
        ({
            let all = keys_in(
                missing_of(s.env, once, keys),
                list_taken(s.env, keys),
                key_terms(s.env, keys, row),
            );
            &&& forall|i: int|
                0 <= i < all.len() ==> results::is_in_group(
                    s,
                    k,
                    once,
                    row,
                    keys,
                    #[trigger] all[i],
                )
            &&& forall|i: int, j: int|
                0 <= i < all.len() && 0 <= j < keys.len() ==> one(#[trigger] all[i][j]) == all[i][j]
            &&& forall|v: Seq<Value>| #[trigger]
                results::is_in_group(s, k, once, row, keys, v) ==> has_key(all, v)
        }),
{
    let values = key_terms(s.env, keys, row);
    let list = list_taken(s.env, keys);
    let missing = missing_of(s.env, once, keys);
    let cols = values.map_values(|v: Value| choices(v, list));
    let ways = product(cols);
    let found = different_keys(ways);
    let stays = |of: Seq<Value>| !lacks(of);
    let all = keys_in(missing, list, values);
    assert(all == if missing is Drop {
        found.filter(stays)
    } else {
        found
    });
    lemma_different_has(ways);
    let lists = results::has_list(keys);
    assert forall|i: int| 0 <= i < all.len() implies results::is_in_group(
        s,
        k,
        once,
        row,
        keys,
        #[trigger] all[i],
    ) && forall|j: int| 0 <= j < keys.len() ==> one(#[trigger] all[i][j]) == all[i][j] by {
        let of = all[i];
        let m = if missing is Drop {
            found.lemma_filter_pred(stays, i);
            found.lemma_filter_contains_rev(stays, of);
            choose|m: int| 0 <= m < found.len() && found[m] == of
        } else {
            i
        };
        assert(found[m] == of);
        assert(ways.contains(found[m]));
        lemma_product_has(cols, of);
        assert forall|j: int| 0 <= j < keys.len() implies results::is_of(
            results::asked(s, k, row),
            lists,
            keys[j],
            #[trigger] of[j],
        ) && one(of[j]) == of[j] by {
            assert(cols[j].contains(of[j]));
            assert(cols[j] == choices(values[j], list));
            lemma_is_of(s, k, row, keys, j, of[j]);
            lemma_choices_settled(values[j], list);
        }
        if once && picks_second(s.env, "distinct_missing"@) {
            assert forall|j: int| 0 <= j < of.len() implies !((#[trigger] of[j]) is Missing) by {
                assert(!lacks(of));
            }
        }
    }
    assert forall|v: Seq<Value>| #[trigger]
        results::is_in_group(s, k, once, row, keys, v) implies has_key(all, v) by {
        assert forall|j: int| 0 <= j < cols.len() implies (#[trigger] cols[j]).contains(v[j]) by {
            assert(cols[j] == choices(values[j], list));
            assert(results::is_of(results::asked(s, k, row), lists, keys[j], v[j]));
            lemma_is_of(s, k, row, keys, j, v[j]);
        }
        lemma_product_has(cols, v);
        let m = choose|m: int| 0 <= m < ways.len() && ways[m] == v;
        assert(has_key(found, ways[m]));
        let g = choose|g: int| 0 <= g < found.len() && as_keys(#[trigger] found[g]) == as_keys(v);
        if missing is Drop {
            let of = found[g];
            assert(ways.contains(of));
            lemma_product_has(cols, of);
            assert forall|j: int| 0 <= j < of.len() implies !((#[trigger] of[j]) is Missing) by {
                assert(as_keys(of).len() == of.len());
                assert(as_keys(v).len() == v.len());
                assert(as_keys(of)[j] == key(of[j]));
                assert(as_keys(v)[j] == key(v[j]));
                assert(cols[j].contains(of[j]));
                assert(cols[j] == choices(values[j], list));
                lemma_choices_settled(values[j], list);
                let n = choose|n: int| 0 <= n < cols[j].len() && cols[j][n] == of[j];
                assert(one(of[j]) == of[j]);
                assert(results::is_of(results::asked(s, k, row), lists, keys[j], v[j]));
                assert(!(v[j] is Missing));
                lemma_is_of(s, k, row, keys, j, v[j]);
                lemma_choices_settled(values[j], list);
                let n2 = choose|n2: int| 0 <= n2 < cols[j].len() && cols[j][n2] == v[j];
                assert(one(v[j]) == v[j]);
                if of[j] is Missing {
                    lemma_only_missing(v[j]);
                }
            }
            assert(stays(of));
            found.lemma_filter_contains(stays, g);
            let h = choose|h: int| 0 <= h < all.len() && all[h] == of;
            assert(as_keys(all[h]) == as_keys(v));
        } else {
            assert(as_keys(all[g]) == as_keys(v));
        }
    }
}

/// Only what is missing has the key of it, of one value.
pub(super) proof fn lemma_only_missing(v: Value)
    requires
        one(v) == v,
        key(v) == Key::Missing,
    ensures
        v is Missing,
{
    lemma_one_is_settled(v);
}

/// A row belongs to the groups of the keys that the node takes of it.
pub proof fn lemma_belongs(
    s: Setting,
    k: Known,
    once: bool,
    row: Record,
    keys: Seq<Named>,
    of: Seq<Value>,
)
    ensures
        results::belongs(s, k, once, row, keys, of) <==> has_key(
            keys_in(
                missing_of(s.env, once, keys),
                list_taken(s.env, keys),
                key_terms(s.env, keys, row),
            ),
            of,
        ),
{
    let all = keys_in(
        missing_of(s.env, once, keys),
        list_taken(s.env, keys),
        key_terms(s.env, keys, row),
    );
    lemma_keys_of_row(s, k, once, row, keys);
    if results::belongs(s, k, once, row, keys, of) {
        let v = choose|v: Seq<Value>| #[trigger]
            results::is_in_group(s, k, once, row, keys, v) && results::same_key(v, of);
        assert(has_key(all, v));
        let i = choose|i: int| 0 <= i < all.len() && as_keys(#[trigger] all[i]) == as_keys(v);
        assert(as_keys(all[i]) == as_keys(of));
    }
    if has_key(all, of) {
        let i = choose|i: int| 0 <= i < all.len() && as_keys(#[trigger] all[i]) == as_keys(of);
        assert(results::is_in_group(s, k, once, row, keys, all[i]));
        assert(results::same_key(all[i], of));
    }
}

/// Where there are no keys, it is no matter what a row without one does.
pub(super) proof fn lemma_no_keys(a: MissingKey, b: MissingKey, list: ListKey)
    ensures
        keys_in(a, list, Seq::empty()) == keys_in(b, list, Seq::empty()),
{
    let cols = Seq::<Value>::empty().map_values(|v: Value| choices(v, list));
    let ways = product(cols);
    assert(ways =~= seq![Seq::<Value>::empty()]);
    let found = different_keys(ways);
    assert(different_keys(ways.drop_last()) =~= Seq::<Seq<Value>>::empty());
    assert(found =~= ways);
    let stays = |of: Seq<Value>| !lacks(of);
    assert(found.filter(stays) =~= found) by {
        reveal(Seq::filter);
        assert(found.drop_last() =~= Seq::<Seq<Value>>::empty());
        assert(found.drop_last().filter(stays) =~= Seq::<Seq<Value>>::empty());
        assert(stays(found.last()));
    }
}

// ---- The aggregates
/// What the aggregate of a column reads of a row, where it reads something.
pub open spec fn agg_value(e: Env, q: Asked, of: Selected) -> Option<spec_fn(Record) -> Value> {
    match of.shows {
        Shows::Aggregate(_, Some(field)) => Some(|row: Record| raw(e, field_of(q, field@), row)),
        _ => None,
    }
}

/// Whether an aggregate is the one of a function, of all its values.
pub open spec fn is_of_function(a: means::Agg, function: Function) -> bool {
    match function {
        Function::Count => a is Count,
        Function::Min => a is Min,
        Function::Max => a is Max,
        Function::Sum => a is Sum,
        Function::Avg => a is Avg,
    }
}

/// An aggregate as made is read as one of the function of its column, under its name.
pub proof fn lemma_agg_read(
    e: Env,
    q: Asked,
    column: Selected,
    name: Seq<char>,
    made: formal::Json,
    a: means::Aggregate,
)
    requires
        is_made_agg(q, column, name, made),
        says_aggregate(made, a),
    ensures
        column.shows matches Shows::Aggregate(function, field) && {
            &&& a.name == name
            &&& is_simple(a)
            &&& a.empty == Some(Value::Missing)
            &&& (field is None ==> a.of is None && a.agg is Count)
            &&& (field is Some ==> a.of is Some && is_of_function(a.agg, function))
            &&& (a.of is None <==> agg_value(e, q, column) is None)
            &&& forall|w: World, here: Scope|
                w.env == e && admits(w.module, w.env) && a.of is Some ==> #[trigger] gives(
                    w,
                    a.of->0,
                    here,
                    (agg_value(e, q, column)->0)(here.row),
                )
        },
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("skip_missing");
    reveal_strlit("empty");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("estimate");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    reveal_strlit("count");
    reveal_strlit("sum");
    reveal_strlit("avg");
    reveal_strlit("min");
    if let Shows::Aggregate(function, field) = column.shows {
        let named = match field {
            Some(field) => Some(field_of(q, field@)),
            None => None,
        };
        let agg = choose|agg: Agg| #[trigger]
            dressed(made, aggregate_json(name, agg)) && super::grouped_told::is_aggregate(
                agg,
                function,
                named,
            );
        let plain = aggregate_json(name, agg);
        let members = plain->Object_0;
        lemma_absent(members);
        assert(agg.says().1 =~= Seq::<(Seq<char>, formal::Json)>::empty());
        match agg.reads() {
            Some(of) => {
                assert(members =~= seq![
                    ("name"@, formal::Json::Str(name)),
                    ("agg"@, formal::Json::Str(agg.says().0)),
                    ("of"@, of.formal()),
                ]);
                lemma_there(members, 2);
            },
            None => {
                assert(members =~= seq![
                    ("name"@, formal::Json::Str(name)),
                    ("agg"@, formal::Json::Str(agg.says().0)),
                ]);
            },
        }
        lemma_there(members, 0);
        lemma_there(members, 1);
        assert(get(made, "name"@) == get(plain, "name"@));
        assert(get(made, "agg"@) == get(plain, "agg"@));
        assert(get(made, "of"@) == get(plain, "of"@));
        assert(get(made, "where"@) == get(plain, "where"@));
        assert(get(made, "elements"@) == get(plain, "elements"@));
        assert(get(made, "skip_missing"@) == get(plain, "skip_missing"@));
        assert(get(made, "empty"@) == get(plain, "empty"@));
        assert(get(made, "order"@) == get(plain, "order"@));
        assert(get(made, "max"@) == get(plain, "max"@));
        assert(get(made, "estimate"@) == get(plain, "estimate"@));
        lemma_aggregate_says(made, a);
        reveal(opentide_semantics::form::agg);
        if a.of is Some {
            let of = agg.reads()->0;
            assert forall|w: World, here: Scope|
                w.env == e && admits(w.module, w.env) && a.of is Some implies #[trigger] gives(
                w,
                a.of->0,
                here,
                (agg_value(e, q, column)->0)(here.row),
            ) by {
                assert(says_term(of.formal(), a.of->0));
                assert(worth(w, of, here, raw(w.env, named->0, here.row)));
            }
        }
    }
}

/// What a sum or a mean gives is one value.
pub(super) proof fn lemma_total_settled(of: Seq<Value>)
    ensures
        one(opentide_semantics::aggregate::total(of)) == opentide_semantics::aggregate::total(of),
        one(opentide_semantics::aggregate::mean(of)) == opentide_semantics::aggregate::mean(of),
{
}

/// The least and the greatest of single values are single.
pub(super) proof fn lemma_extreme_settled(of: Seq<Value>, greatest: bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> one(#[trigger] of[i]) == of[i],
    ensures
        one(opentide_semantics::function::extreme(of, greatest))
            == opentide_semantics::function::extreme(of, greatest),
    decreases of.len(),
{
    if of.len() > 1 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies one(#[trigger] rest[i]) == rest[i] by {
            assert(rest[i] == of[i]);
        }
        lemma_extreme_settled(rest, greatest);
        assert(one(of[of.len() - 1]) == of[of.len() - 1]);
    } else if of.len() == 1 {
        assert(one(of[0]) == of[0]);
    }
}

/// Whether a column's function gives this of some rows.
pub open spec fn gives_agg(
    s: Setting,
    k: Known,
    column: Selected,
    rows: Seq<Row>,
    members: Seq<int>,
    v: Value,
) -> bool {
    column.shows matches Shows::Aggregate(function, field) && results::gives_of(
        s,
        k,
        function,
        field,
        rows,
        members,
        v,
    )
}

/// What the aggregate of a column says of some rows is what `results` has its
/// function give, and one value.
pub(super) proof fn lemma_agg_said(
    s: Setting,
    k: Known,
    column: Selected,
    a: means::Aggregate,
    rows: Table,
    before: Seq<Row>,
    members: Seq<int>,
    v: Value,
)
    requires
        is_said(s.env, a, rows, members, agg_value(s.env, results::asked_names(k), column), v),
        column.shows matches Shows::Aggregate(function, field) && {
            &&& (field is None ==> a.agg is Count)
            &&& (field is Some ==> is_of_function(a.agg, function))
        },
        a.empty == Some(Value::Missing),
        before.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] before[i]).row == rows[i].row,
        forall|n: int| 0 <= n < members.len() ==> 0 <= #[trigger] members[n] < rows.len(),
    ensures
        gives_agg(s, k, column, before, members, v),
        one(v) == v,
{
    let q = results::asked_names(k);
    if let Shows::Aggregate(function, field) = column.shows {
        if let Some(field) = field {
            let value = agg_value(s.env, q, column)->0;
            let order = choose|order: Seq<int>| #[trigger]
                opentide_semantics::env::is_order(order, members.len()) && {
                    let every = order.map_values(|i: int| one(value(rows[members[i]].row)));
                    v == opentide_semantics::aggregate::aggregated(
                        s.env,
                        a,
                        every,
                        opentide_semantics::function::present(every),
                    )
                };
            let every = order.map_values(|i: int| one(value(rows[members[i]].row)));
            let read = |n: int|
                {
                    let q = results::asked(s, k, before[members[n]].row);
                    value_of(q, field_of(q, field@))
                };
            let named = field_of(q, field@);
            assert forall|i: int| 0 <= i < order.len() implies #[trigger] every[i] == read(
                order[i],
            ) by {
                let n = order[i];
                assert(0 <= n < members.len());
                let row = before[members[n]].row;
                assert(row == rows[members[n]].row);
                let there = results::asked(s, k, row);
                assert(field_of(there, field@) == named);
                lemma_key_term(there, named);
                assert(value(rows[members[n]].row) == raw(s.env, named, row));
            }
            assert(every =~= order.map_values(read));
            let got = opentide_semantics::function::present(every);
            assert forall|i: int| 0 <= i < got.len() implies one(#[trigger] got[i]) == got[i] by {
                let there = |v: Value| !(v is Missing);
                assert(got == every.filter(there));
                every.lemma_filter_contains_rev(there, got[i]);
                let m = choose|m: int| 0 <= m < every.len() && every[m] == got[i];
                lemma_one_is_settled(value(rows[members[order[m]]].row));
            }
            lemma_extreme_settled(got, false);
            lemma_extreme_settled(got, true);
            let numbers = opentide_semantics::function::present(
                got.map_values(
                    |v: Value|
                        match opentide_semantics::number::operand(v) {
                            Some(v) => v,
                            None => Value::Missing,
                        },
                ),
            );
            lemma_total_settled(numbers);
            assert(v == results::function_of(function, every));
            assert(results::gives_of(s, k, function, Some(field), before, members, v));
        }
    }
}

/// What a row of the node says of its group, as `results` has it.
pub(super) proof fn lemma_said(
    s: Setting,
    k: Known,
    columns: Seq<Selected>,
    counted: Seq<Seq<char>>,
    made: Seq<means::Aggregate>,
    rows: Table,
    before: Seq<Row>,
    members: Seq<int>,
    said: Seq<Value>,
)
    requires
        made.len() == counted.len(),
        counted.len() == agg_places(columns, columns.len() as int).len(),
        said.len() == made.len(),
        forall|n: int|
            0 <= n < made.len() ==> is_said(
                s.env,
                made[n],
                rows,
                members,
                agg_values(s.env, results::asked_names(k), columns)[n],
                #[trigger] said[n],
            ),
        forall|n: int|
            0 <= n < made.len() ==> {
                let column = columns[agg_places(columns, columns.len() as int)[n]];
                &&& (#[trigger] made[n]).empty == Some(Value::Missing)
                &&& column.shows matches Shows::Aggregate(function, field) && (field is None
                    ==> made[n].agg is Count) && (field is Some ==> is_of_function(
                    made[n].agg,
                    function,
                ))
            },
        before.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] before[i]).row == rows[i].row,
        forall|m: int| 0 <= m < members.len() ==> 0 <= #[trigger] members[m] < rows.len(),
    ensures
        forall|n: int|
            0 <= n < counted.len() ==> gives_agg(
                s,
                k,
                columns[agg_places(columns, columns.len() as int)[n]],
                before,
                members,
                #[trigger] said[n],
            ) && one(said[n]) == said[n],
{
    let places = agg_places(columns, columns.len() as int);
    assert forall|n: int| 0 <= n < counted.len() implies gives_agg(
        s,
        k,
        columns[places[n]],
        before,
        members,
        #[trigger] said[n],
    ) && one(said[n]) == said[n] by {
        let read = agg_values(s.env, results::asked_names(k), columns);
        assert(read[n] == agg_value(s.env, results::asked_names(k), columns[places[n]]));
        assert(is_said(s.env, made[n], rows, members, read[n], said[n]));
        lemma_agg_said(s, k, columns[places[n]], made[n], rows, before, members, said[n]);
    }
}

} // verus!

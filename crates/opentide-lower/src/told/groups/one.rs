//! What a `keep` of one row of each key gives, where a row that has no key stands alone.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::*;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::key;

use super::*;

verus! {

// ---- One row of each key, and all that have none
/// Whether these are the numbers of all rows that have no key, and of one row of each key.
pub open spec fn is_one_of_each(which: Seq<int>, key_at: spec_fn(int) -> Value, n: nat) -> bool {
    &&& are_rows(which, n)
    &&& forall|i: int| 0 <= i < n && #[trigger] key_at(i) is Missing ==> which.contains(i)
    &&& forall|i: int|
        0 <= i < n && !(#[trigger] key_at(i) is Missing) ==> exists|k: int|
            0 <= k < which.len() && !(key_at(#[trigger] which[k]) is Missing) && key(
                key_at(which[k]),
            ) == key(key_at(i))
    &&& forall|k: int, l: int|
        0 <= k < l < which.len() && !(key_at(which[k]) is Missing) && !(key_at(which[l]) is Missing)
            ==> key(key_at(#[trigger] which[k])) != key(key_at(#[trigger] which[l]))
}

/// The key of each row, whose one key term has this value.
pub open spec fn keys_at_rows(rows: Table, value: spec_fn(Record) -> Value) -> spec_fn(
    int,
) -> Value {
    |i: int| one(value(rows[i].row))
}

/// The same key options, but that a row without a key is left out.
spec fn dropping(per: means::Keyed) -> means::Keyed {
    means::Keyed { missing: Some(means::Choice::Set(MissingKey::Drop)), ..per }
}

/// What the options say, read by their environment.
proof fn lemma_dropping(w: World, per: means::Keyed)
    requires
        taken(w.env, per.list) is Whole,
        per.missing matches Some(missing) && taken(w.env, missing) is Alone,
    ensures
        keyed(w, per).missing is Alone,
        keyed(w, per).list is Whole,
        keyed(w, per).terms.len() == per.terms.len(),
        keyed(w, dropping(per)) == (KeyedBy { missing: MissingKey::Drop, ..keyed(w, per) }),
{
    reveal(keyed);
    reveal(opentide_semantics::meaning::reads);
    reveal(opentide_semantics::meaning::missing_key);
}

/// "The first row of each group" where nothing orders them and a row without its one key stands
/// alone: all of those, and of each key a row that the engine picks.
pub proof fn lemma_keep_one_tells(
    w: World,
    p: means::Plan,
    at: Scope,
    value: spec_fn(Record) -> Value,
)
    requires
        p matches means::Plan::Keep { n, per, order, ties, past, .. } && {
            &&& order == means::Choice::Set(Seq::<means::OrderKey>::empty())
            &&& ties == means::Choice::Set(KeepTies::Pick)
            &&& past == means::Choice::Set(PastKeep::Cut)
            &&& taken(w.env, n) == 1
            &&& taken(w.env, per.list) is Whole
            &&& per.missing matches Some(missing) && taken(w.env, missing) is Alone
            &&& per.terms.len() == 1
            &&& forall|here: Scope| #[trigger]
                within(here, at) ==> gives(w, per.terms[0], here, value(here.row))
        },
    ensures
        p matches means::Plan::Keep { input, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|which: Seq<int>| #[trigger]
                is_one_of_each(which, keys_at_rows(rows, value), rows.len()) && out == those(
                    rows,
                    which,
                ),
        },
{
    keep_is(w, p, at);
    if let means::Plan::Keep { input, n, per, order, ties, past } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let top = at.part(9);
            let by = keyed(w, per);
            let none = ordering(w, order);
            assert(none =~= Seq::<By>::empty()) by {
                reveal(opentide_semantics::meaning::ordering);
                reveal(opentide_semantics::meaning::by);
            }
            assert(within(top.part(0), at));
            let values = |row: Record| seq![value(row)];
            let less = dropping(per);
            assert forall|here: Scope, k: int|
                within(here, at) && 0 <= k < less.terms.len() implies #[trigger] gives(
                w,
                less.terms[k],
                here,
                values(here.row)[k],
            ) by {
                assert(k == 0);
            }
            lemma_rows_keys(w, less, top.part(0), rows, values);
            lemma_wide_keys(w.env, less, values);
            lemma_one_key(w.env, less, value, values);
            lemma_dropping(w, per);
            lemma_keep_one_node(
                w.env,
                rows,
                by,
                keyed(w, less),
                top,
                keys_by(w.env, less, values),
                keys_at_rows(rows, value),
            );
        }
    }
}

/// Of one key, it or nothing is left.
proof fn lemma_one_left(way: Seq<Value>, stays: spec_fn(Seq<Value>) -> bool)
    ensures
        seq![way].filter(stays) == (if stays(way) {
            seq![way]
        } else {
            Seq::<Seq<Value>>::empty()
        }),
{
    let ways = seq![way];
    reveal_with_fuel(Seq::filter, 2);
    assert(ways.drop_last() =~= Seq::<Seq<Value>>::empty());
    assert(ways.last() == way);
    assert(Seq::<Seq<Value>>::empty().push(way) =~= ways);
}

/// The keys of a row with one key term: its value, unless it has none.
proof fn lemma_one_key(
    e: Env,
    less: means::Keyed,
    value: spec_fn(Record) -> Value,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        less.missing == Some(means::Choice::Set(MissingKey::Drop)),
        taken(e, less.list) is Whole,
        forall|row: Record| #[trigger] values(row) == seq![value(row)],
    ensures
        forall|row: Record| #[trigger]
            keys_by(e, less, values)(row) == (if one(value(row)) is Missing {
                Seq::<Seq<Value>>::empty()
            } else {
                seq![seq![one(value(row))]]
            }),
{
    assert forall|row: Record| #[trigger]
        keys_by(e, less, values)(row) == (if one(value(row)) is Missing {
            Seq::<Seq<Value>>::empty()
        } else {
            seq![seq![one(value(row))]]
        }) by {
        assert(values(row) == seq![value(row)]);
        lemma_one_way(value(row));
        let way = seq![one(value(row))];
        lemma_one_left(way, |k: Seq<Value>| !lacks(k));
        assert(values(row).map_values(|v: Value| choices(v, ListKey::Whole)) =~= seq![
            value(row),
        ].map_values(|v: Value| choices(v, ListKey::Whole)));
        assert(way[0] == one(value(row)));
        if one(value(row)) is Missing {
            assert(lacks(way));
        }
    }
}

/// One value taken whole is one key.
proof fn lemma_one_way(v: Value)
    ensures
        different_keys(product(seq![v].map_values(|v: Value| choices(v, ListKey::Whole)))) == seq![
            seq![one(v)],
        ],
{
    let columns = seq![v].map_values(|v: Value| choices(v, ListKey::Whole));
    assert(columns =~= seq![seq![one(v)]]);
    let way = seq![one(v)];
    assert(columns.drop_last() =~= Seq::<Seq<Value>>::empty());
    reveal_with_fuel(product, 2);
    let nothing = Seq::<Value>::empty();
    let last = columns.last();
    let each = |front: Seq<Value>| last.map_values(|v: Value| front.push(v));
    assert(last.map_values(|v: Value| nothing.push(v)) =~= seq![way]) by {
        assert(nothing.push(one(v)) =~= way);
    }
    assert(seq![nothing].map_values(each) =~= seq![seq![way]]);
    seq![seq![way]].lemma_flatten_one_element();
    let all = product(columns);
    assert(all == seq![way]);
    reveal_with_fuel(different_keys, 2);
    assert(all.drop_last() =~= Seq::<Seq<Value>>::empty());
}

/// The keys of a row for which one without a key stands alone, beside those for which it is left out.
proof fn lemma_alone_keys(by: KeyedBy, less: KeyedBy, at: Scope, k: Seq<Seq<Value>>)
    requires
        less == (KeyedBy { missing: MissingKey::Drop, ..by }),
        by.missing is Alone,
        by.list is Whole,
        by.terms.len() == 1,
        row_keys(less, at) == Ok::<Seq<RowKey>, Stop>(k.map_values(|k: Seq<Value>| Some(k))),
    ensures
        row_keys(by, at) == Ok::<Seq<RowKey>, Stop>(
            if k.len() == 0 {
                seq![None::<Seq<Value>>]
            } else {
                k.map_values(|k: Seq<Value>| Some(k))
            },
        ),
{
    let values = read_all(by.terms, at)->Ok_0;
    crate::told::lemma_each(1, |i: int| (by.terms[i])(at.part(i as nat)));
    assert(values.len() == 1);
    let v = values[0];
    assert(values =~= seq![v]);
    lemma_one_way(v);
    let way = seq![one(v)];
    let ways = seq![way];
    lemma_one_left(way, |k: Seq<Value>| !lacks(k));
    let left = ways.filter(|k: Seq<Value>| !lacks(k));
    let some = |k: Seq<Value>| Some(k);
    assert(left.map_values(some) == k.map_values(some));
    assert(left.len() == k.map_values(some).len());
    if lacks(way) {
        assert(left =~= Seq::<Seq<Value>>::empty());
        assert(k.len() == 0);
        assert(keys_of(by, values) =~= seq![None::<Seq<Value>>]);
    } else {
        assert(left =~= ways);
        assert(k.len() == 1);
        assert(k.map_values(some)[0] == Some(k[0]));
        assert(left.map_values(some)[0] == Some(way));
        assert(k =~= ways);
        assert(keys_of(by, values) =~= k.map_values(some));
    }
}

/// The groups are those without the rows that stand alone, and these are beside them.
proof fn lemma_alone_grouped(
    by: KeyedBy,
    less: KeyedBy,
    rows: Table,
    at: Scope,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    n: nat,
)
    requires
        n <= rows.len(),
        less == (KeyedBy { missing: MissingKey::Drop, ..by }),
        by.missing is Alone,
        by.list is Whole,
        by.terms.len() == 1,
        forall|i: int|
            #![trigger rows[i]]
            0 <= i < rows.len() ==> row_keys(less, at.on(i as nat, rows[i].row)) == Ok::<
                Seq<RowKey>,
                Stop,
            >(keys(rows[i].row).map_values(|k: Seq<Value>| Some(k))),
    ensures
        grouped_by(less, rows, at, n) matches Ok(d) && grouped_by(by, rows, at, n) matches Ok(a)
            && a.groups == d.groups && d.alone == Seq::<int>::empty() && are_rows(a.alone, n)
            && forall|i: int| #[trigger]
            a.alone.contains(i) <==> 0 <= i < n && keys(rows[i].row).len() == 0,
    decreases n,
{
    if n > 0 {
        let i = (n - 1) as nat;
        lemma_alone_grouped(by, less, rows, at, keys, i);
        let here = at.on(i, rows[i as int].row);
        let k = keys(rows[i as int].row);
        lemma_alone_keys(by, less, here, k);
        let d = grouped_by(less, rows, at, i)->Ok_0;
        let a = grouped_by(by, rows, at, i)->Ok_0;
        let some = k.map_values(|k: Seq<Value>| Some(k));
        if k.len() == 0 {
            let none = seq![None::<Seq<Value>>];
            assert(some =~= Seq::<RowKey>::empty());
            assert(none.drop_last() =~= Seq::<RowKey>::empty());
            reveal_with_fuel(with_row, 2);
            let now = a.alone.push(i as int);
            assert(with_row(a, none, i as int) == (Groups { alone: now, ..a }));
            assert(!a.alone.contains(i as int));
            assert forall|j: int| #[trigger]
                now.contains(j) <==> 0 <= j < n && keys(rows[j].row).len() == 0 by {
                if a.alone.contains(j) {
                    let x = choose|x: int| 0 <= x < a.alone.len() && a.alone[x] == j;
                    assert(now[x] == j);
                }
                if j == i {
                    assert(now[a.alone.len() as int] == j);
                }
                if now.contains(j) && j != i {
                    let x = choose|x: int| 0 <= x < now.len() && now[x] == j;
                    assert(a.alone[x] == j);
                }
            }
            assert(are_rows(now, n)) by {
                assert forall|x: int, y: int| 0 <= x < y < now.len() implies now[x] != now[y] by {
                    assert(now[x] == a.alone[x]);
                }
            }
        } else {
            lemma_same_beside(a, d, some, i as int);
        }
    }
}

/// A row that has keys changes nothing of those that stand alone.
proof fn lemma_same_beside(a: Groups, d: Groups, k: Seq<RowKey>, row: int)
    requires
        a.groups == d.groups,
        forall|i: int| 0 <= i < k.len() ==> (#[trigger] k[i]) is Some,
    ensures
        with_row(a, k, row).groups == with_row(d, k, row).groups,
        with_row(a, k, row).alone == a.alone,
        with_row(d, k, row).alone == d.alone,
    decreases k.len(),
{
    if k.len() > 0 {
        assert forall|i: int| 0 <= i < k.drop_last().len() implies (
        #[trigger] k.drop_last()[i]) is Some by {
            assert(k.drop_last()[i] == k[i]);
        }
        lemma_same_beside(a, d, k.drop_last(), row);
        assert(k.last() is Some);
    }
}

/// One row of each are as many as there are, at the same places.
proof fn lemma_ones(picked: Seq<Seq<int>>)
    requires
        forall|g: int| 0 <= g < picked.len() ==> (#[trigger] picked[g]).len() == 1,
    ensures
        picked.flatten().len() == picked.len(),
        forall|g: int| 0 <= g < picked.len() ==> #[trigger] picked.flatten()[g] == picked[g][0],
    decreases picked.len(),
{
    if picked.len() == 0 {
        assert(picked.flatten() =~= Seq::<int>::empty());
    } else {
        let before = picked.drop_last();
        assert forall|g: int| 0 <= g < before.len() implies (#[trigger] before[g]).len() == 1 by {
            assert(before[g] == picked[g]);
        }
        lemma_ones(before);
        before.lemma_flatten_push(picked.last());
        assert(before.push(picked.last()) =~= picked);
        assert forall|g: int| 0 <= g < picked.len() implies #[trigger] picked.flatten()[g]
            == picked[g][0] by {
            if g < before.len() {
                assert(before[g] == picked[g]);
                assert(picked.flatten()[g] == before.flatten()[g]);
            }
        }
    }
}

/// The table of such a `keep`.
proof fn lemma_keep_one_node(
    e: Env,
    rows: Table,
    by: KeyedBy,
    less: KeyedBy,
    at: Scope,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    key_at: spec_fn(int) -> Value,
)
    requires
        less == (KeyedBy { missing: MissingKey::Drop, ..by }),
        by.missing is Alone,
        by.list is Whole,
        by.terms.len() == 1,
        forall|i: int|
            #![trigger rows[i]]
            0 <= i < rows.len() ==> row_keys(less, at.part(0).on(i as nat, rows[i].row)) == Ok::<
                Seq<RowKey>,
                Stop,
            >(keys(rows[i].row).map_values(|k: Seq<Value>| Some(k))),
        forall|row: Record| distinct_keys(#[trigger] keys(row)),
        forall|i: int|
            0 <= i < rows.len() ==> keys(rows[i].row) == (if (#[trigger] key_at(i)) is Missing {
                Seq::<Seq<Value>>::empty()
            } else {
                seq![seq![key_at(i)]]
            }),
    ensures
        nodes::keep(e, rows, 1, by, Seq::empty(), KeepTies::Pick, PastKeep::Cut, at) matches Ok(out)
            && exists|which: Seq<int>| #[trigger]
            is_one_of_each(which, key_at, rows.len()) && out == those(rows, which),
{
    lemma_all_grouped(less, rows, at.part(0), keys);
    lemma_alone_grouped(by, less, rows, at.part(0), keys, rows.len());
    let found = grouped_by(by, rows, at.part(0), rows.len())->Ok_0;
    let groups = found.groups;
    let chosen = chosen_of(e, rows, 1, at, groups);
    let f = keep_step(e, rows, 1, at, groups);
    lemma_keep_chosen(e, rows, 1, at, keys, groups);
    lemma_each_group(f, chosen, groups.len());
    assert(chosen.take(groups.len() as int) =~= chosen);
    lemma_keep_groups(e, rows, 1, by, at, found, f);
    let which = found.alone + chosen.flatten();
    assert(those(rows, found.alone) + those(rows, chosen.flatten()) =~= those(rows, which));
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] is_keyed(
        rows,
        keys,
        key_at,
        i,
    ) by {
        assert(key_at(i) == key_at(i));
    }
    lemma_chosen_keys(rows, keys, key_at, groups, chosen);
    assert forall|k: int| 0 <= k < found.alone.len() implies key_at(
        #[trigger] found.alone[k],
    ) is Missing by {
        assert(found.alone.contains(found.alone[k]));
        assert(is_keyed(rows, keys, key_at, found.alone[k]));
    }
    assert(all_alone(found.alone, key_at, rows.len()));
    lemma_alone_and_keyed(found.alone, chosen.flatten(), key_at, rows.len());
}

/// Whether some rows have a key each, no two the same.
spec fn all_keyed(ones: Seq<int>, key_at: spec_fn(int) -> Value, n: nat) -> bool {
    &&& forall|g: int|
        0 <= g < ones.len() ==> 0 <= #[trigger] ones[g] < n && !(key_at(ones[g]) is Missing)
    &&& forall|g: int, h: int|
        0 <= g < h < ones.len() ==> key(key_at(#[trigger] ones[g])) != key(
            key_at(#[trigger] ones[h]),
        )
}

/// Whether some rows are all that have no key.
spec fn all_alone(alone: Seq<int>, key_at: spec_fn(int) -> Value, n: nat) -> bool {
    &&& are_rows(alone, n)
    &&& forall|k: int| 0 <= k < alone.len() ==> key_at(#[trigger] alone[k]) is Missing
    &&& forall|i: int| 0 <= i < n && #[trigger] key_at(i) is Missing ==> alone.contains(i)
}

/// Whether the key of a row is that of one of some rows.
spec fn has_its_key(ones: Seq<int>, key_at: spec_fn(int) -> Value, i: int) -> bool {
    exists|g: int| 0 <= g < ones.len() && key(key_at(#[trigger] ones[g])) == key(key_at(i))
}

/// The key of a row, which is of one value.
spec fn is_keyed(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    key_at: spec_fn(int) -> Value,
    i: int,
) -> bool {
    keys(rows[i].row) == (if key_at(i) is Missing {
        Seq::<Seq<Value>>::empty()
    } else {
        seq![seq![key_at(i)]]
    })
}

/// A row of a group has the group's key.
proof fn lemma_key_of_group(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    key_at: spec_fn(int) -> Value,
    groups: Seq<Group>,
    g: int,
    i: int,
)
    requires
        is_grouped(rows, keys, groups),
        0 <= g < groups.len(),
        groups[g].rows.contains(i),
        0 <= i < rows.len() ==> is_keyed(rows, keys, key_at, i),
    ensures
        0 <= i < rows.len(),
        !(key_at(i) is Missing),
        as_keys(groups[g].values) == seq![key(key_at(i))],
{
    assert(has_key(keys(rows[i].row), groups[g].values));
    assert(as_keys(seq![key_at(i)]) =~= seq![key(key_at(i))]);
}

/// A row with a key has the key of one of the groups.
proof fn lemma_group_of_key(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    key_at: spec_fn(int) -> Value,
    groups: Seq<Group>,
    i: int,
) -> (g: int)
    requires
        is_grouped(rows, keys, groups),
        0 <= i < rows.len(),
        !(key_at(i) is Missing),
        is_keyed(rows, keys, key_at, i),
    ensures
        0 <= g < groups.len(),
        as_keys(groups[g].values) == seq![key(key_at(i))],
{
    let own = keys(rows[i].row);
    assert(own[0] == seq![key_at(i)]);
    assert(in_a_group(groups, own[0]));
    let g = choose|g: int|
        0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(own[0]);
    assert(as_keys(own[0]) =~= seq![key(key_at(i))]);
    g
}

/// One row of each group has each key once.
proof fn lemma_chosen_keys(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    key_at: spec_fn(int) -> Value,
    groups: Seq<Group>,
    chosen: Seq<Seq<int>>,
)
    requires
        is_grouped(rows, keys, groups),
        chosen.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_some_of(#[trigger] chosen[g], groups[g].rows, 1),
        forall|i: int| 0 <= i < rows.len() ==> #[trigger] is_keyed(rows, keys, key_at, i),
    ensures
        all_keyed(chosen.flatten(), key_at, rows.len()),
        forall|i: int|
            0 <= i < rows.len() && !(#[trigger] key_at(i) is Missing) ==> has_its_key(
                chosen.flatten(),
                key_at,
                i,
            ),
{
    assert forall|g: int| 0 <= g < chosen.len() implies (#[trigger] chosen[g]).len() == 1 by {
        assert(groups[g].rows.len() > 0);
    }
    lemma_ones(chosen);
    let ones = chosen.flatten();
    assert forall|g: int| 0 <= g < ones.len() implies {
        let i = #[trigger] ones[g];
        &&& 0 <= i < rows.len()
        &&& !(key_at(i) is Missing)
        &&& as_keys(groups[g].values) == seq![key(key_at(i))]
    } by {
        assert(chosen[g][0] == ones[g]);
        assert(groups[g].rows.contains(ones[g]));
        assert(0 <= ones[g] < rows.len());
        assert(is_keyed(rows, keys, key_at, ones[g]));
        lemma_key_of_group(rows, keys, key_at, groups, g, ones[g]);
    }
    assert forall|g: int, h: int| 0 <= g < h < ones.len() implies key(key_at(#[trigger] ones[g]))
        != key(key_at(#[trigger] ones[h])) by {
        assert(as_keys(groups[g].values) != as_keys(groups[h].values));
    }
    assert forall|i: int|
        0 <= i < rows.len() && !(#[trigger] key_at(i) is Missing) implies has_its_key(
        ones,
        key_at,
        i,
    ) by {
        assert(is_keyed(rows, keys, key_at, i));
        let g = lemma_group_of_key(rows, keys, key_at, groups, i);
        let j = ones[g];
        assert(seq![key(key_at(i))][0] == seq![key(key_at(j))][0]);
    }
}

/// Those without a key and one of each key are what is kept.
proof fn lemma_alone_and_keyed(
    alone: Seq<int>,
    ones: Seq<int>,
    key_at: spec_fn(int) -> Value,
    n: nat,
)
    requires
        all_alone(alone, key_at, n),
        all_keyed(ones, key_at, n),
        forall|i: int|
            0 <= i < n && !(#[trigger] key_at(i) is Missing) ==> has_its_key(ones, key_at, i),
    ensures
        is_one_of_each(alone + ones, key_at, n),
{
    let which = alone + ones;
    let m = alone.len() as int;
    assert forall|k: int| 0 <= k < which.len() implies #[trigger] which[k] == (if k < m {
        alone[k]
    } else {
        ones[k - m]
    }) by {}
    assert forall|k: int, l: int| 0 <= k < l < which.len() implies which[k] != which[l] by {
        if l >= m && k >= m {
            assert(key(key_at(ones[k - m])) != key(key_at(ones[l - m])));
        }
    }
    assert forall|i: int| 0 <= i < n && #[trigger] key_at(i) is Missing implies which.contains(
        i,
    ) by {
        assert(alone.contains(i));
        let k = choose|k: int| 0 <= k < alone.len() && alone[k] == i;
        assert(which[k] == i);
    }
    assert forall|i: int| 0 <= i < n && !(#[trigger] key_at(i) is Missing) implies exists|k: int|
        0 <= k < which.len() && !(key_at(#[trigger] which[k]) is Missing) && key(key_at(which[k]))
            == key(key_at(i)) by {
        assert(has_its_key(ones, key_at, i));
        let g = choose|g: int|
            0 <= g < ones.len() && key(key_at(#[trigger] ones[g])) == key(key_at(i));
        assert(which[m + g] == ones[g]);
    }
    assert forall|k: int, l: int|
        0 <= k < l < which.len() && !(key_at(which[k]) is Missing) && !(key_at(
            which[l],
        ) is Missing) implies key(key_at(#[trigger] which[k])) != key(
        key_at(#[trigger] which[l]),
    ) by {
        assert(k >= m);
        assert(key(key_at(ones[k - m])) != key(key_at(ones[l - m])));
    }
}

} // verus!

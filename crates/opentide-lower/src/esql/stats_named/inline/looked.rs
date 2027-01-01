//! What a row of an `INLINE STATS` is of the rows of its `STATS`: the groups that it is in are
//! those whose keys are among its own, and under each name it has what the meaning says.
//!
//! Verus: proved in #5242
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Field, Stats};
use opentide_semantics::env::{Table, Tuple, as_map, behind};
use opentide_semantics::function::present;
use opentide_semantics::keys::{
    Group, as_keys, choices, different_keys, product, those, with_ints,
};
use opentide_semantics::module as means;
use opentide_semantics::nodes::merged;
use opentide_semantics::value::{
    Record, Text, Value, column, holds, in_order, key, one, over, value_at, with,
};
use opentide_semantics::words::{Clash, ListKey, MissingKey};
use vstd::prelude::*;

use super::super::super::columns_proof::{
    flat, flat_row, lemma_doubled_one, lemma_flat_reads, lemma_one_one,
};
use super::super::super::meaning::Columns;
use super::super::super::stages::{
    Told, all_titled, group_values, in_any_order, key_term, keyed_row, of_its_groups, on, put_all,
    read_values, row_keys_of, stats_groups, titles,
};
use super::super::super::stats_over_proof::{lemma_put_all_at, lemma_rendered_at, reads_alike};
use super::super::super::stats_proof::{
    is_categorize, is_key, names_differ, names_once, rendered,
};
use super::super::super::value::doubled;
use super::found::{
    at_name, has_these, is_among, is_found, lemma_places_agree, meets_all, places_of, values_at,
};
use crate::told::applied::{
    lemma_keys, lemma_less_map, lemma_over_in_order, lemma_staying_dropped, lemma_with_map, less,
};
use crate::told::groups::{has_key, is_grouped, keys_in, lemma_different};
use crate::told::joined::lemma_pair_columns;
use crate::told::rows::set_on;
use crate::told::unordered::lemma_product_has;

verus! {

// The groups of a row ----------------------------------------------------------------
/// The ways to take a key are each among the different ones.
proof fn lemma_different_has(all: Seq<Seq<Value>>, w: Seq<Value>)
    requires
        all.contains(w),
    ensures
        has_key(different_keys(all), w),
    decreases all.len(),
{
    let rest = all.drop_last();
    let (before, now) = (different_keys(rest), different_keys(all));
    let i = choose|i: int| 0 <= i < all.len() && all[i] == w;
    if i < rest.len() {
        assert(rest[i] == w);
        lemma_different_has(rest, w);
        let k = choose|k: int| 0 <= k < before.len() && as_keys(#[trigger] before[k]) == as_keys(w);
        assert(now[k] == before[k]);
    } else if exists|i: int| 0 <= i < before.len() && as_keys(#[trigger] before[i]) == as_keys(w) {
    } else {
        assert(now[before.len() as int] == w);
    }
}

/// A row has a key where each part of it is among what the row has of that part.
proof fn lemma_key_met(values: Seq<Value>, k: Seq<Value>)
    requires
        k.len() == values.len(),
    ensures
        has_key(keys_in(MissingKey::Same, ListKey::Each, values), k) <==> forall|c: int|
            0 <= c < k.len() ==> is_among(#[trigger] k[c], values[c]),
{
    let columns = values.map_values(|v: Value| choices(v, ListKey::Each));
    let ways = product(columns);
    let found = different_keys(ways);
    assert(found == keys_in(MissingKey::Same, ListKey::Each, values));
    lemma_different(ways);
    if has_key(found, k) {
        let i = choose|i: int| 0 <= i < found.len() && as_keys(#[trigger] found[i]) == as_keys(k);
        let w = found[i];
        assert(ways.contains(w));
        lemma_product_has(columns, w);
        assert(as_keys(w).len() == as_keys(k).len());
        assert forall|c: int| 0 <= c < k.len() implies is_among(#[trigger] k[c], values[c]) by {
            assert(as_keys(w)[c] == key(w[c]) && as_keys(k)[c] == key(k[c]));
            assert(columns[c].contains(w[c]));
            let n = choose|n: int| 0 <= n < columns[c].len() && columns[c][n] == w[c];
            assert(key(choices(values[c], ListKey::Each)[n]) == key(k[c]));
        }
    }
    if forall|c: int| 0 <= c < k.len() ==> is_among(#[trigger] k[c], values[c]) {
        let pick = |c: int|
            choose|i: int|
                0 <= i < choices(values[c], ListKey::Each).len() && key(
                    #[trigger] choices(values[c], ListKey::Each)[i],
                ) == key(k[c]);
        let w = Seq::new(k.len(), |c: int| choices(values[c], ListKey::Each)[pick(c)]);
        assert forall|c: int| 0 <= c < w.len() implies columns[c].contains(#[trigger] w[c])
            && key(w[c]) == key(k[c]) by {
            assert(is_among(k[c], values[c]));
            assert(columns[c][pick(c)] == w[c]);
        }
        lemma_product_has(columns, w);
        lemma_different_has(ways, w);
        assert(as_keys(w) =~= as_keys(k));
        let i = choose|i: int| 0 <= i < found.len() && as_keys(#[trigger] found[i]) == as_keys(w);
        assert(as_keys(found[i]) == as_keys(k));
    }
}

/// What each of some keys is on a row.
pub(super) open spec fn key_values(t: Told, cols: Columns, by: Seq<Field>, row: Record) -> Seq<
    Value,
> {
    by.map_values(|f: Field| on(t, cols, row, f.value))
}

/// The names of the module for some columns.
pub(super) open spec fn stored_all(names: Seq<Text>) -> Seq<Text> {
    names.map_values(|name: Text| doubled(name))
}

/// Whether some rows read as those of a `STATS`, of these groups, each with what the meaning
/// says of its aggregates.
pub(super) open spec fn are_those(
    t: Told,
    cols: Columns,
    rows: Table,
    of: Stats,
    groups: Seq<Group>,
    said: Seq<Seq<Value>>,
    given: Table,
) -> bool {
    &&& stats_groups(t, cols, rows, of.by@, of.gives@, groups)
    &&& said.len() == groups.len() && given.len() == groups.len()
    &&& forall|g: int|
        0 <= g < groups.len() ==> {
            &&& group_values(t, cols, rows, of.by@, of.gives@, groups[g], #[trigger] said[g])
            &&& given[g].behind == behind(those(rows, groups[g].rows))
            &&& flat_row(given[g].row)
            &&& reads_alike(
                given[g].row,
                put_all(
                    put_all(Seq::empty(), titles(t, of.by@), groups[g].values),
                    titles(t, of.gives@),
                    said[g],
                ),
                titles(t, of.by@),
            )
        }
}

/// What is asked of the names of a `STATS` here: each field has one, and no two one.
pub(super) open spec fn well_named(t: Told, of: Stats) -> bool {
    &&& all_titled(t, of.by@) && all_titled(t, of.gives@)
    &&& names_once(t, of.by@) && names_once(t, of.gives@) && names_differ(t, of.by@, of.gives@)
    &&& forall|k: int| 0 <= k < of.by@.len() ==> !is_categorize((#[trigger] of.by@[k]).value)
}

/// The names of fields that are each once.
pub(super) proof fn lemma_titles(t: Told, of: Stats)
    requires
        well_named(t, of),
    ensures
        forall|i: int, j: int|
            0 <= i < j < of.by@.len() ==> #[trigger] titles(t, of.by@)[i] != #[trigger] titles(
                t,
                of.by@,
            )[j],
        forall|i: int, j: int|
            0 <= i < j < of.gives@.len() ==> #[trigger] titles(t, of.gives@)[i]
                != #[trigger] titles(t, of.gives@)[j],
        forall|i: int, j: int|
            0 <= i < of.by@.len() && 0 <= j < of.gives@.len() ==> #[trigger] titles(t, of.by@)[i]
                != #[trigger] titles(t, of.gives@)[j],
{
}

/// What a row of a `STATS` reads under the name of a key and of an aggregate.
proof fn lemma_group_reads(
    t: Told,
    of: Stats,
    values: Seq<Value>,
    said: Seq<Value>,
    row: Record,
)
    requires
        well_named(t, of),
        values.len() == of.by@.len(),
        said.len() == of.gives@.len(),
        flat_row(row),
        reads_alike(
            row,
            put_all(
                put_all(Seq::empty(), titles(t, of.by@), values),
                titles(t, of.gives@),
                said,
            ),
            titles(t, of.by@),
        ),
    ensures
        forall|k: int|
            0 <= k < of.by@.len() ==> #[trigger] at_name(stored_all(titles(t, of.by@))[k])(row)
                == one(with_ints(values[k])),
        forall|k: int|
            0 <= k < of.gives@.len() ==> #[trigger] at_name(
                stored_all(titles(t, of.gives@))[k],
            )(row) == one(said[k]),
{
    lemma_titles(t, of);
    let (by, gives) = (titles(t, of.by@), titles(t, of.gives@));
    let none: Record = Seq::empty();
    let keys = put_all(none, by, values);
    let bare = put_all(keys, gives, said);
    assert(in_order(none));
    assert forall|k: int| 0 <= k < of.by@.len() implies #[trigger] at_name(stored_all(by)[k])(row)
        == one(with_ints(values[k])) by {
        let s = doubled(by[k]);
        assert(stored_all(by)[k] == s);
        lemma_put_all_at(none, by, values, s);
        assert forall|i: int| 0 <= i < gives.len() implies doubled(#[trigger] gives[i]) != s by {
            lemma_doubled_one(gives[i], by[k]);
        }
        lemma_put_all_at(keys, gives, said, s);
        lemma_rendered_at(bare, by, s);
        lemma_flat_reads(row, s);
        assert(is_key(by, s));
        assert(!holds(bare, s) ==> value_at(bare, s) is Missing);
        assert(one(value_at(row, s)) == one(with_ints(values[k])));
    }
    assert forall|k: int| 0 <= k < of.gives@.len() implies #[trigger] at_name(
        stored_all(gives)[k],
    )(row) == one(said[k]) by {
        let s = doubled(gives[k]);
        assert(stored_all(gives)[k] == s);
        lemma_put_all_at(none, by, values, s);
        lemma_put_all_at(keys, gives, said, s);
        lemma_rendered_at(bare, by, s);
        lemma_flat_reads(row, s);
        assert(!is_key(by, s)) by {
            if is_key(by, s) {
                let i = choose|i: int| 0 <= i < by.len() && doubled(#[trigger] by[i]) == s;
                lemma_doubled_one(by[i], gives[k]);
            }
        }
        assert(one(value_at(row, s)) == one(said[k]));
    }
}

/// A group has a value for each key.
proof fn lemma_group_keys(t: Told, cols: Columns, rows: Table, of: Stats, groups: Seq<Group>, g: int)
    requires
        of.by@.len() > 0,
        stats_groups(t, cols, rows, of.by@, of.gives@, groups),
        0 <= g < groups.len(),
    ensures
        groups[g].values.len() == of.by@.len(),
{
    let keys = |r: Record| row_keys_of(t, cols, rows, of.by@, r);
    assert(is_grouped(rows, keys, groups));
    let first = groups[g].rows[0];
    assert(groups[g].rows.contains(first));
    let values = of.by@.map_values(|f: Field| key_term(t, cols, rows, f.value, rows[first].row));
    assert(keys(rows[first].row).contains(groups[g].values));
    crate::told::groups::each::lemma_key_parts(
        MissingKey::Same,
        ListKey::Each,
        values,
        groups[g].values,
    );
}

/// What a key is on a row, which is no `CATEGORIZE`.
proof fn lemma_key_terms(t: Told, cols: Columns, rows: Table, of: Stats, row: Record)
    requires
        well_named(t, of),
    ensures
        of.by@.map_values(|f: Field| key_term(t, cols, rows, f.value, row)) == key_values(
            t,
            cols,
            of.by@,
            row,
        ),
{
    assert(of.by@.map_values(|f: Field| key_term(t, cols, rows, f.value, row)) =~= key_values(
        t,
        cols,
        of.by@,
        row,
    )) by {
        assert forall|k: int| 0 <= k < of.by@.len() implies key_term(
            t,
            cols,
            rows,
            (#[trigger] of.by@[k]).value,
            row,
        ) == on(t, cols, row, of.by@[k].value) by {
            assert(!is_categorize(of.by@[k].value));
        }
    }
}

/// A row is in the groups whose keys are among its own.
#[verifier::spinoff_prover]
proof fn lemma_row_met(
    t: Told,
    cols: Columns,
    rows: Table,
    of: Stats,
    groups: Seq<Group>,
    said: Seq<Seq<Value>>,
    given: Table,
    i: int,
    g: int,
)
    requires
        of.by@.len() > 0,
        well_named(t, of),
        are_those(t, cols, rows, of, groups, said, given),
        0 <= i < rows.len(),
        0 <= g < groups.len(),
    ensures
        groups[g].rows.contains(i) <==> meets_all(
            given[g].row,
            stored_all(titles(t, of.by@)),
            key_values(t, cols, of.by@, rows[i].row),
        ),
{
    hide(reads_alike);
    hide(is_among);
    let keys = |r: Record| row_keys_of(t, cols, rows, of.by@, r);
    let own = key_values(t, cols, of.by@, rows[i].row);
    let names = stored_all(titles(t, of.by@));
    let values = groups[g].values;
    assert(is_grouped(rows, keys, groups));
    lemma_group_keys(t, cols, rows, of, groups, g);
    assert(group_values(t, cols, rows, of.by@, of.gives@, groups[g], said[g]));
    lemma_group_reads(t, of, values, said[g], given[g].row);
    lemma_key_terms(t, cols, rows, of, rows[i].row);
    assert(keys(rows[i].row) == keys_in(MissingKey::Same, ListKey::Each, own));
    lemma_key_met(own, values);
    assert(groups[g].rows.contains(i) <==> has_key(keys(rows[i].row), groups[g].values));
    assert forall|k: int| 0 <= k < names.len() implies is_among(
        #[trigger] at_name(names[k])(given[g].row),
        own[k],
    ) == is_among(values[k], own[k]) by {
        opentide_semantics::value::lemma_one_is_the_same_key(with_ints(values[k]));
        opentide_semantics::keys::lemma_ints_are_the_same_key(values[k]);
        lemma_among_key(at_name(names[k])(given[g].row), values[k], own[k]);
    }
    if meets_all(given[g].row, names, own) {
        assert forall|c: int| 0 <= c < values.len() implies is_among(
            #[trigger] values[c],
            own[c],
        ) by {
            assert(is_among(at_name(names[c])(given[g].row), own[c]));
        }
    }
    if groups[g].rows.contains(i) {
        assert forall|k: int| 0 <= k < names.len() implies is_among(
            #[trigger] at_name(names[k])(given[g].row),
            own[k],
        ) by {
            assert(is_among(values[k], own[k]));
        }
    }
}

/// Values of one key are among some others alike.
proof fn lemma_among_key(a: Value, b: Value, v: Value)
    requires
        key(a) == key(b),
    ensures
        is_among(a, v) == is_among(b, v),
{
}

/// The places of the groups of a row.
proof fn lemma_places(
    t: Told,
    cols: Columns,
    rows: Table,
    of: Stats,
    groups: Seq<Group>,
    said: Seq<Seq<Value>>,
    given: Table,
    i: int,
)
    requires
        of.by@.len() > 0,
        well_named(t, of),
        are_those(t, cols, rows, of, groups, said, given),
        0 <= i < rows.len(),
    ensures
        places_of(
            given,
            stored_all(titles(t, of.by@)),
            key_values(t, cols, of.by@, rows[i].row),
        ) == Seq::new(groups.len(), |g: int| g).filter(|g: int| groups[g].rows.contains(i)),
{
    let names = stored_all(titles(t, of.by@));
    let own = key_values(t, cols, of.by@, rows[i].row);
    let all = Seq::new(groups.len(), |g: int| g);
    let a = |g: int| meets_all(given[g].row, names, own);
    let b = |g: int| groups[g].rows.contains(i);
    assert forall|n: int| 0 <= n < all.len() implies a(#[trigger] all[n]) == b(all[n]) by {
        lemma_row_met(t, cols, rows, of, groups, said, given, i, n);
    }
    lemma_places_agree(all, a, b);
}

/// Values that read alike give the same.
proof fn lemma_read_alike(a: Seq<Value>, b: Seq<Value>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> one(#[trigger] a[i]) == one(b[i]),
    ensures
        read_values(a) == read_values(b),
    decreases a.len(),
{
    if a.len() > 0 {
        let (less, fewer) = (a.drop_last(), b.drop_last());
        assert forall|i: int| 0 <= i < less.len() implies one(#[trigger] less[i]) == one(
            fewer[i],
        ) by {
            assert(less[i] == a[i] && fewer[i] == b[i]);
        }
        lemma_read_alike(less, fewer);
        assert(one(a[a.len() - 1]) == one(b[b.len() - 1]));
    } else {
        assert(a =~= b);
    }
}

/// What a filter keeps is among what it had.
proof fn lemma_filtered_within(s: Seq<int>, pred: spec_fn(int) -> bool)
    ensures
        forall|i: int|
            0 <= i < s.filter(pred).len() ==> s.contains(#[trigger] s.filter(pred)[i]),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let less = s.drop_last();
        lemma_filtered_within(less, pred);
        let (out, fewer) = (s.filter(pred), less.filter(pred));
        assert forall|i: int| 0 <= i < out.len() implies s.contains(#[trigger] out[i]) by {
            if i < fewer.len() {
                assert(out[i] == fewer[i]);
                let k = choose|k: int| 0 <= k < less.len() && less[k] == fewer[i];
                assert(s[k] == out[i]);
            } else {
                assert(out[i] == s[s.len() - 1]);
            }
        }
    }
}

/// What a row finds under the name of an aggregate is what the meaning has of its groups.
proof fn lemma_of_groups(
    t: Told,
    cols: Columns,
    rows: Table,
    of: Stats,
    groups: Seq<Group>,
    said: Seq<Seq<Value>>,
    given: Table,
    i: int,
    k: int,
    v: Value,
)
    requires
        of.by@.len() > 0,
        well_named(t, of),
        are_those(t, cols, rows, of, groups, said, given),
        0 <= i < rows.len(),
        0 <= k < of.gives@.len(),
        has_these(
            values_at(
                given,
                places_of(
                    given,
                    stored_all(titles(t, of.by@)),
                    key_values(t, cols, of.by@, rows[i].row),
                ),
                stored_all(titles(t, of.gives@))[k],
            ),
            v,
        ),
    ensures
        exists|x: Value| #[trigger]
            in_any_order(of_its_groups(groups, said, i, k), x) && one(x) == one(v),
{
    let names = stored_all(titles(t, of.gives@));
    let all = Seq::new(groups.len(), |g: int| g);
    let has = |g: int| groups[g].rows.contains(i);
    let places = all.filter(has);
    lemma_places(t, cols, rows, of, groups, said, given, i);
    lemma_filtered_within(all, has);
    let a = values_at(given, places, names[k]);
    let b = places.map_values(|g: int| said[g][k]);
    assert forall|n: int| 0 <= n < a.len() implies one(#[trigger] a[n]) == one(b[n]) by {
        assert(all.contains(places[n]));
        let g = places[n];
        let at = choose|at: int| 0 <= at < all.len() && all[at] == g;
        assert(0 <= g < groups.len());
        lemma_group_keys(t, cols, rows, of, groups, g);
        assert(group_values(t, cols, rows, of.by@, of.gives@, groups[g], said[g]));
        lemma_group_reads(t, of, groups[g].values, said[g], given[g].row);
        assert(a[n] == at_name(names[k])(given[g].row));
        lemma_one_one(said[g][k]);
    }
    lemma_read_alike(a, b);
    assert(present(read_values(b)) == of_its_groups(groups, said, i, k));
    let x = choose|x: Value| #[trigger]
        in_any_order(present(read_values(a)), x) && one(v) == one(x);
    assert(in_any_order(of_its_groups(groups, said, i, k), x));
}

// The events behind a row ---------------------------------------------------------------
/// An event behind some rows is behind one of them.
pub(super) proof fn lemma_behind_one(rows: Table, e: Text)
    requires
        behind(rows).contains(e),
    ensures
        exists|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).behind.contains(e),
    decreases rows.len(),
{
    if rows.len() > 0 {
        if behind(rows.drop_last()).contains(e) {
            lemma_behind_one(rows.drop_last(), e);
            let i = choose|i: int|
                0 <= i < rows.drop_last().len() && (#[trigger] rows.drop_last()[i]).behind.contains(
                    e,
                );
            assert(rows[i].behind.contains(e));
        } else {
            assert(rows[rows.len() - 1].behind.contains(e));
        }
    }
}

// What a row has under a name --------------------------------------------------------
/// What some columns set over a row leave under a name.
pub(super) proof fn lemma_over_at(r: Record, names: Seq<Text>, values: Seq<Value>, s: Text)
    requires
        forall|i: int, j: int|
            0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j],
    ensures
        forall|i: int|
            0 <= i < names.len() && #[trigger] names[i] == s ==> value_at(
                over(r, Seq::new(names.len(), |k: int| (names[k], values[k]))),
                s,
            ) == values[i],
        (forall|i: int| 0 <= i < names.len() ==> #[trigger] names[i] != s) ==> value_at(
            over(r, Seq::new(names.len(), |k: int| (names[k], values[k]))),
            s,
        ) == value_at(r, s),
    decreases names.len(),
{
    let set = Seq::new(names.len(), |k: int| (names[k], values[k]));
    if names.len() > 0 {
        let n = names.len() - 1;
        let fewer = names.drop_last();
        let less = Seq::new(fewer.len(), |k: int| (fewer[k], values[k]));
        assert(set.drop_last() =~= less);
        assert forall|i: int, j: int| 0 <= i < j < fewer.len() implies #[trigger] fewer[i]
            != #[trigger] fewer[j] by {
            assert(names[i] != names[j]);
        }
        lemma_over_at(r, fewer, values, s);
        lemma_with_map(over(r, less), names[n], values[n]);
        lemma_keys(over(r, set), s);
        lemma_keys(over(r, less), s);
        lemma_missing_there(over(r, set), s);
        lemma_missing_there(over(r, less), s);
        assert(over(r, set) == with(over(r, less), names[n], values[n]));
        assert(names[n] == s ==> value_at(over(r, set), s) == values[n]);
        assert(names[n] != s ==> value_at(over(r, set), s) == value_at(over(r, less), s));
        assert forall|i: int| 0 <= i < names.len() && #[trigger] names[i] == s implies value_at(
            over(r, set),
            s,
        ) == values[i] by {
            if i < n {
                assert(fewer[i] == names[i]);
                assert(names[i] != names[n]);
            }
        }
        if forall|i: int| 0 <= i < names.len() ==> #[trigger] names[i] != s {
            assert forall|i: int| 0 <= i < fewer.len() implies #[trigger] fewer[i] != s by {
                assert(fewer[i] == names[i]);
            }
        }
    } else {
        assert(set =~= Seq::empty());
    }
}

/// A name that a row does not have gives nothing.
proof fn lemma_missing_there(r: Record, s: Text)
    ensures
        !holds(r, s) ==> value_at(r, s) is Missing,
{
    opentide_semantics::demand::lemma_place(r, s);
}

/// What is under a name of a row once some columns are gone and the keys are set.
pub(super) proof fn lemma_based_at(
    r: Record,
    keys: Seq<Text>,
    values: Seq<Value>,
    names: Seq<Text>,
    set: Seq<(Text, means::Term)>,
    drop: means::Naming,
    s: Text,
)
    requires
        forall|i: int, j: int|
            0 <= i < j < keys.len() ==> #[trigger] keys[i] != #[trigger] keys[j],
        set.len() == keys.len(),
        forall|k: int| 0 <= k < keys.len() ==> (#[trigger] set[k]).0 == keys[k],
        drop.names == names && drop.like.len() == 0,
    ensures
        forall|i: int|
            0 <= i < keys.len() && #[trigger] keys[i] == s ==> value_at(
                set_on(r, set, None, drop, values),
                s,
            ) == values[i],
        (forall|i: int| 0 <= i < keys.len() ==> #[trigger] keys[i] != s) ==> value_at(
            set_on(r, set, None, drop, values),
            s,
        ) == if names.contains(s) {
            Value::Missing
        } else {
            value_at(r, s)
        },
{
    let gone = |name: Text| drop.names.contains(name);
    lemma_staying_dropped(r, drop);
    lemma_less_map(r, gone);
    lemma_keys(less(r, gone), s);
    lemma_keys(r, s);
    lemma_missing_there(less(r, gone), s);
    lemma_missing_there(r, s);
    lemma_over_at(less(r, gone), keys, values, s);
    assert(Seq::new(set.len(), |k: int| (set[k].0, values[k])) =~= Seq::new(
        keys.len(),
        |k: int| (keys[k], values[k]),
    ));
}

/// What a row that is given the values of its groups has under a name: what the meaning says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_row_reads(
    t: Told,
    cols: Columns,
    rows: Table,
    of: Stats,
    row: Record,
    found: Seq<Value>,
    values: Seq<Value>,
    set: Seq<(Text, means::Term)>,
    drop: means::Naming,
)
    requires
        well_named(t, of),
        in_order(row),
        found.len() == of.gives@.len() && values.len() == of.gives@.len(),
        forall|k: int| 0 <= k < values.len() ==> one(#[trigger] values[k]) == one(found[k]),
        set.len() == of.by@.len(),
        forall|k: int|
            0 <= k < set.len() ==> (#[trigger] set[k]).0 == stored_all(titles(t, of.by@))[k],
        drop.names == stored_all(titles(t, of.gives@)) && drop.like.len() == 0,
    ensures
        reads_alike(
            merged(
                set_on(row, set, None, drop, key_values(t, cols, of.by@, row)),
                over(
                    over(Seq::empty(), Seq::empty()),
                    Seq::new(
                        found.len(),
                        |k: int| (stored_all(titles(t, of.gives@))[k], found[k]),
                    ),
                ),
            ),
            put_all(keyed_row(t, cols, rows, of.by@, row), titles(t, of.gives@), values),
            Seq::empty(),
        ),
{
    lemma_titles(t, of);
    lemma_key_terms(t, cols, rows, of, row);
    let (by, gives) = (titles(t, of.by@), titles(t, of.gives@));
    let (keys, names) = (stored_all(by), stored_all(gives));
    let own = key_values(t, cols, of.by@, row);
    let base = set_on(row, set, None, drop, own);
    let none: Record = Seq::empty();
    let more = over(over(none, none), Seq::new(names.len(), |k: int| (names[k], found[k])));
    let meant = put_all(put_all(row, by, own), gives, values);
    assert(over(none, none) == none);
    assert forall|i: int, j: int| 0 <= i < j < keys.len() implies #[trigger] keys[i]
        != #[trigger] keys[j] by {
        lemma_doubled_one(by[i], by[j]);
    }
    assert forall|i: int, j: int| 0 <= i < j < names.len() implies #[trigger] names[i]
        != #[trigger] names[j] by {
        lemma_doubled_one(gives[i], gives[j]);
    }
    assert forall|i: int, j: int| 0 <= i < keys.len() && 0 <= j < names.len() implies #[trigger]
        keys[i] != #[trigger] names[j] by {
        lemma_doubled_one(by[i], gives[j]);
    }
    assert forall|s: Text| #[trigger] one(value_at(merged(base, more), s)) == one(
        value_at(rendered(meant, Seq::empty()), s),
    ) by {
        lemma_rendered_at(meant, Seq::empty(), s);
        assert(!is_key(Seq::empty(), s));
        lemma_pair_columns(base, more, Clash::Right, s);
        lemma_over_at(none, names, found, s);
        lemma_missing_there(none, s);
        lemma_based_at(row, keys, own, names, set, drop, s);
        lemma_put_all_at(row, by, own, s);
        lemma_put_all_at(put_all(row, by, own), gives, values, s);
        if exists|k: int| 0 <= k < names.len() && #[trigger] names[k] == s {
            let k = choose|k: int| 0 <= k < names.len() && #[trigger] names[k] == s;
            assert(doubled(gives[k]) == s);
            assert(value_at(more, s) == found[k]);
            assert(value_at(meant, s) == values[k]);
            assert(names.contains(s));
            assert(one(values[k]) == one(found[k]));
        } else {
            assert(value_at(more, s) is Missing);
            assert forall|i: int| 0 <= i < gives.len() implies doubled(#[trigger] gives[i])
                != s by {
                assert(names[i] == doubled(gives[i]));
            }
            assert(!names.contains(s));
            if exists|k: int| 0 <= k < keys.len() && #[trigger] keys[k] == s {
                let k = choose|k: int| 0 <= k < keys.len() && #[trigger] keys[k] == s;
                assert(doubled(by[k]) == s);
                assert(value_at(meant, s) == own[k]);
            } else {
                assert forall|i: int| 0 <= i < by.len() implies doubled(#[trigger] by[i]) != s by {
                    assert(keys[i] == doubled(by[i]));
                }
            }
        }
    }
}

} // verus!

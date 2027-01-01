//! What the `window` and the `map` of an `INLINE STATS` of which no key is a list give of a
//! whole table: the rows of [`stages::inline_command`](super::stages::inline_command), in the
//! order of the `SORT` before. [`inline_proof`](super::inline_proof) has the statement and
//! what is proved of one group, of one record and of the nodes.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #5242
use opentide_esql::reading::{Field, Stats};
use opentide_semantics::env::{Env, Table, is_order};
use opentide_semantics::keys::{Group, as_keys};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, in_order, one, value_at};
use vstd::prelude::*;

use super::columns_proof::{
    apart, flat, flat_row, lemma_doubled_one, lemma_flat_reads, lemma_sort_own, lemma_stored_kinds,
    lemma_unsorted_at, tidy_row,
};
use super::fits::{said_single, singles_hold};
use super::inline_proof::{
    agg_names, beside_row, fields_told, gives_mind_no_sort, lemma_window_carried,
    lemma_window_group, lemma_window_mapped, lemma_window_tidy, no_aggregates, said_well, set_to,
    stands_under, stats_minds_no_sort, with_named,
};
use super::meaning::{Columns, read, single, stored, type_of};
use super::sorted_proof::{in_turn, sort_column, unsorted};
use super::stages::{
    Told, all_titled, asked, column_of, given_columns, group_values, key_columns, on, over_single,
    put_all, single_keys, stats_groups, title, titles,
};
use super::stats_named::inline::looked::{lemma_based_at, lemma_over_at};
use super::stats_over_proof::{lemma_given_at, lemma_put_all_at, lemma_rendered_at, reads_alike};
use super::stats_proof::ends::gives_one;
use super::stats_proof::{
    call_in, counts_rows, field_ready, key_ready, key_values, lemma_ready_titled, names_once,
    only_of, rows_cols, stats_ready, value_of,
};
use super::stats_whole::wide::is_of_field;
use super::stats_whole::{lemma_over_types, rows_ok};
use super::unsorted_proof::{lemma_same_kept, lemma_same_value};
use super::value::doubled;
use crate::told::groups::each::is_told;
use crate::told::groups::{counted, has_key, is_grouped, keys_by};
use crate::told::rows::set_on;
use crate::told::windowed::{lemma_one_key, lemma_whole_ways, ones};
use crate::words::{ListKey, MissingKey};

pub(super) mod gives;
pub(super) mod tables;

verus! {

// Without the keys of a sort ------------------------------------------------------------
/// The keys of a `STATS` are worth the same on a row with and without the keys of a `SORT`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_keys_unsorted(t: Told, cols: Columns, of: Stats, row: Record)
    requires
        apart(cols),
        tidy_row(cols, row),
        stats_ready(t, cols, of),
        stats_minds_no_sort(t, cols, of),
    ensures
        key_values(t, cols, of.by@)(unsorted(row)) == key_values(t, cols, of.by@)(row),
{
    let (a, b) = (key_values(t, cols, of.by@)(unsorted(row)), key_values(t, cols, of.by@)(row));
    assert forall|k: int| 0 <= k < of.by@.len() implies a[k] == b[k] by {
        assert(key_ready(t, cols, of.by@[k]));
        lemma_same_value(t, cols, of.by@[k].value, row);
    }
    assert(a =~= b);
}

/// So are what an aggregate reads and its condition.
#[verifier::spinoff_prover]
proof fn lemma_field_unsorted(t: Told, cols: Columns, of: Stats, i: int, row: Record)
    requires
        apart(cols),
        tidy_row(cols, row),
        stats_ready(t, cols, of),
        stats_minds_no_sort(t, cols, of),
        0 <= i < of.gives@.len(),
    ensures
        value_of(t, cols, call_in(of.gives@[i].value)) matches Some(read) ==> read(unsorted(row))
            == read(row),
        only_of(t, cols, of.gives@[i]) matches Some(says) ==> says(unsorted(row)) == says(row),
{
    let f = of.gives@[i];
    let c = call_in(f.value);
    assert(field_ready(t, cols, of, f));
    assert(gives_mind_no_sort(t, cols, f));
    if !counts_rows(c) {
        lemma_same_value(t, cols, c.args@[0], row);
        if super::stats_proof::ends::ends(c) {
            if super::stats_proof::ends::named(c) {
                lemma_same_value(t, cols, c.args@[1], row);
            } else {
                lemma_stored_kinds(cols, "@timestamp"@);
                lemma_unsorted_at(row, super::meaning::stored(cols, "@timestamp"@));
            }
        }
    }
    if f.only is Some {
        lemma_same_value(t, cols, f.only->Some_0, row);
        lemma_same_kept(t, cols, f.only->Some_0, row);
    }
}

/// A row without the keys of a sort, with columns set, is the row with them without the keys
/// of the sort.
pub(super) proof fn lemma_unsorted_put(r: Record, names: Seq<Text>, values: Seq<Value>, s: Text)
    requires
        in_order(r),
        names.len() == values.len(),
        forall|i: int, j: int|
            0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j],
    ensures
        in_order(unsorted(r)),
        value_at(put_all(unsorted(r), names, values), s) == if sort_column(s) {
            Value::Missing
        } else {
            value_at(put_all(r, names, values), s)
        },
{
    let keep = |c: (Text, Value)| !sort_column(c.0);
    crate::told::applied::lemma_filter_in_order(r, keep);
    opentide_semantics::kept_columns::lemma_left(r, keep, s);
    lemma_put_all_at(r, names, values, s);
    lemma_put_all_at(unsorted(r), names, values, s);
    lemma_unsorted_at(r, s);
    lemma_sort_own(s);
}

// The groups in the order of the rows -----------------------------------------------------
/// A row whose keys are no lists is in one group.
pub(super) proof fn lemma_one_group(
    rows: Table,
    e: Env,
    partition: means::Keyed,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    i: int,
    g: int,
    h: int,
)
    requires
        partition.list == means::Choice::Set(ListKey::Whole),
        is_grouped(rows, keys_by(e, partition, values), groups),
        0 <= i < rows.len(),
        0 <= g < groups.len(),
        0 <= h < groups.len(),
        groups[g].rows.contains(i),
        groups[h].rows.contains(i),
    ensures
        g == h,
{
    let keys = keys_by(e, partition, values);
    let row = rows[i].row;
    lemma_whole_ways(ListKey::Whole, values(row));
    lemma_one_key(ones(values(row)));
    assert(keys(row).len() == 1);
    assert(has_key(keys(row), groups[h].values));
    assert(has_key(keys(row), groups[g].values));
    assert(as_keys(groups[h].values) == as_keys(groups[g].values));
}

/// Whether the aggregates of the fields say this of a group.
pub(super) open spec fn group_said(
    e: Env,
    rows: Table,
    aggs: Seq<means::Aggregate>,
    place: Seq<int>,
    reads: Seq<Option<spec_fn(Record) -> Value>>,
    onlys: Seq<Option<spec_fn(Record) -> bool>>,
    members: Seq<int>,
    said: Seq<Value>,
) -> bool {
    &&& said.len() == aggs.len()
    &&& forall|n: int|
        #![trigger place[n]]
        0 <= n < place.len() ==> is_told(
            e,
            aggs[place[n]],
            rows,
            counted(rows, members, onlys[place[n]]),
            reads[place[n]],
            said[place[n]],
        )
}

/// The groups of the rows in an order, without the keys of the sort, are those of the
/// `STATS`, and the aggregates that the `window` has for a group are what its fields give.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_groups_in_turn(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    partition: means::Keyed,
    aggs: Seq<means::Aggregate>,
    place: Seq<int>,
    reads: Seq<Option<spec_fn(Record) -> Value>>,
    onlys: Seq<Option<spec_fn(Record) -> bool>>,
    groups: Seq<Group>,
    said: Seq<Seq<Value>>,
    p: Seq<int>,
) -> (r: Seq<Group>)
    requires
        t.env == e,
        apart(cols),
        forall|i: int| 0 <= i < rows.len() ==> tidy_row(cols, (#[trigger] rows[i]).row),
        stats_ready(t, cols, of),
        stats_minds_no_sort(t, cols, of),
        is_order(p, rows.len()),
        rows_ok(t, cols, of, in_turn(rows, p)),
        reads.len() == aggs.len() && onlys.len() == aggs.len(),
        place.len() == of.gives@.len(),
        forall|n: int|
            0 <= n < place.len() ==> is_of_field(
                t,
                cols,
                of,
                aggs,
                reads,
                onlys,
                n,
                #[trigger] place[n],
            ),
        partition.missing == Some(means::Choice::Set(MissingKey::Same)) || of.by@.len() == 0
            && partition.missing is None,
        partition.list == means::Choice::Set(ListKey::Whole),
        forall|n: int, k: int|
            #![trigger rows[n], of.by@[k]]
            0 <= n < rows.len() && 0 <= k < of.by@.len() ==> !(on(
                t,
                cols,
                rows[n].row,
                of.by@[k].value,
            ) is List),
        is_grouped(rows, keys_by(e, partition, key_values(t, cols, of.by@)), groups),
        rows.len() > 0 || of.by@.len() > 0,
        said.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> group_said(
                e,
                rows,
                aggs,
                place,
                reads,
                onlys,
                groups[g].rows,
                #[trigger] said[g],
            ),
    ensures
        r.len() == groups.len(),
        is_grouped(in_turn(rows, p), keys_by(e, partition, key_values(t, cols, of.by@)), r),
        stats_groups(t, cols, in_turn(rows, p), of.by@, of.gives@, r),
        forall|g: int, k: int|
            0 <= g < r.len() ==> (#[trigger] r[g].rows.contains(k) <==> 0 <= k < rows.len()
                && groups[g].rows.contains(p[k])),
        forall|g: int|
            0 <= g < r.len() ==> group_values(
                t,
                cols,
                in_turn(rows, p),
                of.by@,
                of.gives@,
                r[g],
                fields_told(of, place, #[trigger] said[g]),
            ),
        forall|g: int, n: int|
            #![trigger said[g], place[n]]
            0 <= g < r.len() && 0 <= n < of.gives@.len() ==> said_well(
                cols,
                call_in(of.gives@[n].value),
                said[g][place[n]],
            ),
{
    hide(stats_ready);
    hide(rows_ok);
    hide(stats_groups);
    hide(group_values);
    hide(is_told);
    hide(is_grouped);
    hide(said_well);
    hide(fields_told);
    hide(value_of);
    hide(only_of);
    let next = in_turn(rows, p);
    let keys = keys_by(e, partition, key_values(t, cols, of.by@));
    assert forall|k: int| 0 <= k < next.len() implies keys((#[trigger] next[k]).row) == keys(
        rows[p[k]].row,
    ) by {
        lemma_keys_unsorted(t, cols, of, rows[p[k]].row);
    }
    let r = lemma_window_carried(e, rows, next, p, keys, groups);
    assert forall|i: int, k: int|
        #![trigger next[i], of.by@[k]]
        0 <= i < next.len() && 0 <= k < of.by@.len() implies !(on(
        t,
        cols,
        next[i].row,
        of.by@[k].value,
    ) is List) by {
        let row = rows[p[i]].row;
        lemma_keys_unsorted(t, cols, of, row);
        assert(key_values(t, cols, of.by@)(unsorted(row))[k] == key_values(t, cols, of.by@)(
            row,
        )[k]);
    }
    assert forall|g: int| 0 <= g < r.len() implies group_values(
        t,
        cols,
        next,
        of.by@,
        of.gives@,
        r[g],
        fields_told(of, place, #[trigger] said[g]),
    ) && forall|n: int|
        #![trigger place[n]]
        0 <= n < of.gives@.len() ==> said_well(
            cols,
            call_in(of.gives@[n].value),
            said[g][place[n]],
        ) by {
        assert(group_said(e, rows, aggs, place, reads, onlys, groups[g].rows, said[g]));
        assert forall|n: int| #![trigger place[n]] 0 <= n < place.len() implies is_told(
            e,
            aggs[place[n]],
            next,
            counted(next, r[g].rows, onlys[place[n]]),
            reads[place[n]],
            said[g][place[n]],
        ) by {
            let m = place[n];
            assert(is_of_field(t, cols, of, aggs, reads, onlys, n, m));
            assert forall|k: int| 0 <= k < next.len() implies (reads[m] matches Some(read) ==> read(
                (#[trigger] next[k]).row,
            ) == read(rows[p[k]].row)) && (onlys[m] matches Some(says) ==> says(next[k].row)
                == says(rows[p[k]].row)) by {
                lemma_field_unsorted(t, cols, of, n, rows[p[k]].row);
            }
        }
        lemma_window_group(
            t,
            cols,
            of,
            next,
            e,
            partition,
            aggs,
            place,
            reads,
            onlys,
            r,
            g,
            said[g],
        );
    }
    lemma_window_group(
        t,
        cols,
        of,
        next,
        e,
        partition,
        aggs,
        place,
        reads,
        onlys,
        r,
        -1,
        Seq::empty(),
    );
    r
}

// One row ---------------------------------------------------------------------------------
/// What the columns of some keys are, each of its own row: one under each name, and the
/// others as they were.
proof fn lemma_keyed_at(t: Told, cols: Columns, by: Seq<Field>, to: Columns, name: Text)
    requires
        all_titled(t, by),
        names_once(t, by),
    ensures
        ({
            let c = key_columns(t, cols, by, false, to);
            &&& c.clock == to.clock && c.open == to.open && c.ecs == to.ecs
            &&& forall|i: int|
                0 <= i < by.len() && title(t, #[trigger] by[i]) == Some(name)
                    ==> c.known.contains_key(name) && c.known[name] == column_of(
                    name,
                    type_of(cols, by[i].value),
                    single(cols, by[i].value),
                )
            &&& (forall|i: int| 0 <= i < by.len() ==> title(t, #[trigger] by[i]) != Some(name))
                ==> c.known.contains_key(name) == to.known.contains_key(name) && c.known[name]
                == to.known[name]
        }),
    decreases by.len(),
{
    hide(type_of);
    hide(single);
    if by.len() > 0 {
        let less = by.drop_last();
        let last = by.len() - 1;
        assert(all_titled(t, less) && names_once(t, less)) by {
            assert forall|i: int| 0 <= i < less.len() implies title(
                t,
                #[trigger] less[i],
            ) is Some by {
                assert(less[i] == by[i]);
            }
            assert forall|i: int, j: int| 0 <= i < j < less.len() implies title(
                t,
                #[trigger] less[i],
            ) != title(t, #[trigger] less[j]) by {
                assert(less[i] == by[i] && less[j] == by[j]);
            }
        }
        lemma_keyed_at(t, cols, less, to, name);
        let c = key_columns(t, cols, by, false, to);
        assert(by.last() == by[last]);
        assert(title(t, by[last]) is Some);
        assert forall|i: int|
            0 <= i < by.len() && title(t, #[trigger] by[i]) == Some(
                name,
            ) implies c.known.contains_key(name) && c.known[name] == column_of(
            name,
            type_of(cols, by[i].value),
            single(cols, by[i].value),
        ) by {
            if i < last {
                assert(less[i] == by[i]);
                assert(title(t, by[i]) != title(t, by[last]));
            }
        }
        if forall|i: int| 0 <= i < by.len() ==> title(t, #[trigger] by[i]) != Some(name) {
            assert forall|i: int| 0 <= i < less.len() implies title(t, #[trigger] less[i]) != Some(
                name,
            ) by {
                assert(less[i] == by[i]);
            }
            assert(title(t, by[last]) != Some(name));
        }
    }
}

/// The columns after an `INLINE STATS`.
pub(super) open spec fn inline_cols(t: Told, cols: Columns, of: Stats) -> Columns {
    let kc = key_columns(t, cols, of.by@, false, cols);
    given_columns(t, kc, of.gives@, single_keys(cols, of.by@), kc)
}

/// The names that it sets.
pub(super) open spec fn inline_names(t: Told, of: Stats) -> Seq<Text> {
    titles(t, of.by@) + titles(t, of.gives@)
}

/// What is said of each column after it: a key and a field have a column of their own, which
/// is said to hold no list where no list is given, and the others stay.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_inline_cols(t: Told, cols: Columns, of: Stats)
    requires
        stats_ready(t, cols, of),
        single_keys(cols, of.by@),
    ensures
        with_named(cols, inline_cols(t, cols, of), inline_names(t, of)),
        forall|n: int|
            0 <= n < of.gives@.len() ==> inline_cols(t, cols, of).known[title(
                t,
                #[trigger] of.gives@[n],
            )->Some_0].single ==> gives_one(cols, call_in(of.gives@[n].value)),
{
    hide(type_of);
    hide(single);
    hide(over_single);
    hide(key_ready);
    hide(field_ready);
    lemma_ready_titled(t, cols, of);
    assert(names_once(t, of.by@)) by {
        reveal(stats_ready);
    }
    let kc = key_columns(t, cols, of.by@, false, cols);
    let after = inline_cols(t, cols, of);
    let named = inline_names(t, of);
    let (by, gives) = (titles(t, of.by@), titles(t, of.gives@));
    assert forall|name: Text| #[trigger] named.contains(name) implies after.known.contains_key(name)
        && after.known[name].stored == doubled(name) by {
        lemma_keyed_at(t, cols, of.by@, cols, name);
        lemma_given_at(t, kc, of.gives@, kc, name);
        let j = choose|j: int| 0 <= j < named.len() && named[j] == name;
        if j < by.len() {
            assert(by[j] == name);
            assert(title(t, of.by@[j]) == Some(name));
        } else {
            assert(gives[j - by.len()] == name);
            assert(title(t, of.gives@[j - by.len()]) == Some(name));
        }
    }
    assert forall|name: Text| !#[trigger] named.contains(name) implies after.known.contains_key(
        name,
    ) == cols.known.contains_key(name) && after.known[name] == cols.known[name] by {
        lemma_keyed_at(t, cols, of.by@, cols, name);
        lemma_given_at(t, kc, of.gives@, kc, name);
        assert forall|i: int| 0 <= i < of.by@.len() implies title(t, #[trigger] of.by@[i]) != Some(
            name,
        ) by {
            assert(named[i] == by[i]);
        }
        assert forall|i: int| 0 <= i < of.gives@.len() implies title(t, #[trigger] of.gives@[i])
            != Some(name) by {
            assert(named[by.len() + i] == gives[i]);
        }
    }
    lemma_keyed_at(t, cols, of.by@, cols, Seq::empty());
    lemma_given_at(t, kc, of.gives@, kc, Seq::empty());
    assert forall|n: int|
        0 <= n < of.gives@.len() && after.known[title(
            t,
            #[trigger] of.gives@[n],
        )->Some_0].single implies gives_one(cols, call_in(of.gives@[n].value)) by {
        let f = of.gives@[n];
        assert(field_ready(t, cols, of, f));
        lemma_given_single(t, kc, of.gives@, kc, n);
        assert(over_single(kc, f.value) == gives_one(cols, call_in(f.value))) by {
            reveal(field_ready);
            assert(kc == rows_cols(t, cols, of));
            lemma_over_types(cols, kc, f);
        }
    }
}

/// Whether the column of a field is said to hold no list.
proof fn lemma_given_single(t: Told, kc: Columns, gives: Seq<Field>, to: Columns, n: int)
    requires
        0 <= n < gives.len(),
        all_titled(t, gives),
        names_once(t, gives),
    ensures
        given_columns(t, kc, gives, true, to).known[title(t, gives[n])->Some_0].single
            == over_single(kc, gives[n].value),
    decreases gives.len(),
{
    hide(over_single);
    let less = gives.drop_last();
    let last = gives.len() - 1;
    assert(title(t, gives[n]) is Some && title(t, gives[last]) is Some);
    if n < last {
        assert(title(t, gives[n]) != title(t, gives[last]));
        assert(all_titled(t, less) && names_once(t, less)) by {
            assert forall|i: int| 0 <= i < less.len() implies title(
                t,
                #[trigger] less[i],
            ) is Some by {
                assert(less[i] == gives[i]);
            }
            assert forall|i: int, j: int| 0 <= i < j < less.len() implies title(
                t,
                #[trigger] less[i],
            ) != title(t, #[trigger] less[j]) by {
                assert(less[i] == gives[i] && less[j] == gives[j]);
            }
        }
        lemma_given_single(t, kc, less, to, n);
        assert(less[n] == gives[n]);
    }
}

/// What the `map` after the `window` sets and drops: the keys at `picks` and then each field,
/// each under its own name, and the columns of the aggregates.
pub(super) open spec fn is_window_map(
    t: Told,
    of: Stats,
    set: Seq<(Text, means::Term)>,
    picks: Seq<int>,
    drop: means::Naming,
    more: Seq<Text>,
) -> bool {
    &&& set.len() == picks.len() + of.gives@.len()
    &&& forall|i: int, j: int|
        0 <= i < j < picks.len() ==> #[trigger] picks[i] != #[trigger] picks[j]
    &&& forall|j: int|
        0 <= j < picks.len() ==> 0 <= #[trigger] picks[j] < of.by@.len() && set[j].0 == doubled(
            title(t, of.by@[picks[j]])->Some_0,
        )
    &&& forall|n: int|
        0 <= n < of.gives@.len() ==> set[picks.len() + n].0 == doubled(
            title(t, #[trigger] of.gives@[n])->Some_0,
        )
    &&& drop.like.len() == 0
    &&& forall|s: Text| #[trigger] drop.names.contains(s) <==> more.contains(s)
}

/// What the terms of that `map` are worth: the keys at `picks` of `own`, then `values`.
pub(super) open spec fn window_vals(own: Seq<Value>, picks: Seq<int>, values: Seq<Value>) -> Seq<
    Value,
> {
    Seq::new(
        picks.len() + values.len(),
        |j: int|
            if j < picks.len() {
                own[picks[j]]
            } else {
                values[j - picks.len()]
            },
    )
}

/// What is known of a row, of what the aggregates say beside it and of the `map`: `own_keys` is
/// what the keys are worth on the row, and `values` what each field gives.
#[verifier::opaque]
pub(super) open spec fn row_ready(
    t: Told,
    cols: Columns,
    of: Stats,
    row: Record,
    more: Seq<Text>,
    said: Seq<Value>,
    set: Seq<(Text, means::Term)>,
    picks: Seq<int>,
    drop: means::Naming,
    own_keys: Seq<Value>,
    values: Seq<Value>,
) -> bool {
    &&& apart(cols)
    &&& tidy_row(cols, row)
    &&& in_order(row)
    &&& no_aggregates(row)
    &&& singles_hold(asked(t, cols, row))
    &&& stats_ready(t, cols, of)
    &&& single_keys(cols, of.by@)
    &&& agg_names(more)
    &&& said.len() == more.len()
    &&& is_window_map(t, of, set, picks, drop, more)
    &&& own_keys.len() == of.by@.len()
    &&& values.len() == of.gives@.len()
    &&& forall|b: int|
        0 <= b < of.by@.len() ==> flat(#[trigger] own_keys[b]) && !(one(own_keys[b]) is List)
    &&& forall|n: int| 0 <= n < of.gives@.len() ==> flat(#[trigger] values[n])
    &&& forall|n: int|
        0 <= n < of.gives@.len() && one(#[trigger] values[n]) is List ==> !gives_one(
            cols,
            call_in(of.gives@[n].value),
        )
    &&& forall|b: int|
        0 <= b < of.by@.len() ==> picks.contains(b) || one(
            value_at(row, doubled(title(t, #[trigger] of.by@[b])->Some_0)),
        ) == one(own_keys[b])
}

/// The row that the `map` gives.
pub(super) open spec fn window_row(
    row: Record,
    more: Seq<Text>,
    said: Seq<Value>,
    set: Seq<(Text, means::Term)>,
    picks: Seq<int>,
    drop: means::Naming,
    own_keys: Seq<Value>,
    values: Seq<Value>,
) -> Record {
    set_on(beside_row(row, more, said), set, None, drop, window_vals(own_keys, picks, values))
}

/// The `map` sets each column once.
#[verifier::spinoff_prover]
proof fn lemma_sets_once(
    t: Told,
    cols: Columns,
    of: Stats,
    row: Record,
    more: Seq<Text>,
    said: Seq<Value>,
    set: Seq<(Text, means::Term)>,
    picks: Seq<int>,
    drop: means::Naming,
    own_keys: Seq<Value>,
    values: Seq<Value>,
)
    requires
        row_ready(t, cols, of, row, more, said, set, picks, drop, own_keys, values),
    ensures
        forall|i: int, j: int|
            0 <= i < j < set.len() ==> (#[trigger] set[i]).0 != (#[trigger] set[j]).0,
        forall|i: int| 0 <= i < more.len() ==> drop.names.contains(#[trigger] more[i]),
        forall|j: int|
            0 <= j < set.len() ==> stands_under(inline_names(t, of), (#[trigger] set[j]).0),
{
    hide(stats_ready);
    hide(tidy_row);
    hide(single_keys);
    hide(singles_hold);
    hide(gives_one);
    reveal(row_ready);
    let vals = window_vals(own_keys, picks, values);
    let (by, gives) = (titles(t, of.by@), titles(t, of.gives@));
    lemma_names_apart(t, cols, of);
    let named = inline_names(t, of);
    assert forall|i: int| 0 <= i < more.len() implies drop.names.contains(#[trigger] more[i]) by {
        assert(more.contains(more[i]));
    }
    assert forall|i: int, j: int| 0 <= i < j < set.len() implies (#[trigger] set[i]).0 != (
    #[trigger] set[j]).0 by {
        let k = picks.len();
        if j < k {
            assert(doubled(by[picks[i]]) != doubled(by[picks[j]]));
        } else if i < k {
            assert(set[k + (j - k)].0 == doubled(title(t, of.gives@[j - k])->Some_0));
            assert(doubled(by[picks[i]]) != doubled(gives[j - k]));
        } else {
            assert(set[k + (j - k)].0 == doubled(title(t, of.gives@[j - k])->Some_0));
            assert(set[k + (i - k)].0 == doubled(title(t, of.gives@[i - k])->Some_0));
            assert(doubled(gives[i - k]) != doubled(gives[j - k]));
        }
    }
    assert forall|j: int| 0 <= j < set.len() implies stands_under(
        inline_names(t, of),
        (#[trigger] set[j]).0,
    ) by {
        let k = picks.len();
        if j < k {
            assert(inline_names(t, of)[picks[j]] == by[picks[j]]);
        } else {
            assert(set[k + (j - k)].0 == doubled(title(t, of.gives@[j - k])->Some_0));
            assert(inline_names(t, of)[by.len() + (j - k)] == gives[j - k]);
        }
    }
}

/// The `map` gives of a row what the meaning says: the keys and the fields under their names.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_window_like(
    t: Told,
    cols: Columns,
    of: Stats,
    row: Record,
    more: Seq<Text>,
    said: Seq<Value>,
    set: Seq<(Text, means::Term)>,
    picks: Seq<int>,
    drop: means::Naming,
    own_keys: Seq<Value>,
    values: Seq<Value>,
)
    requires
        row_ready(t, cols, of, row, more, said, set, picks, drop, own_keys, values),
    ensures
        reads_alike(
            window_row(row, more, said, set, picks, drop, own_keys, values),
            put_all(put_all(row, titles(t, of.by@), own_keys), titles(t, of.gives@), values),
            Seq::empty(),
        ),
{
    hide(stats_ready);
    hide(tidy_row);
    hide(reads_alike);
    hide(single_keys);
    hide(singles_hold);
    hide(gives_one);
    reveal(row_ready);
    let vals = window_vals(own_keys, picks, values);
    let (by, gives) = (titles(t, of.by@), titles(t, of.gives@));
    lemma_names_apart(t, cols, of);
    lemma_sets_once(t, cols, of, row, more, said, set, picks, drop, own_keys, values);
    assert forall|n: int| 0 <= n < gives.len() implies set_to(
        set,
        vals,
        doubled(#[trigger] gives[n]),
        values[n],
    ) by {
        let j = picks.len() + n;
        assert(set[j].0 == doubled(title(t, of.gives@[n])->Some_0));
        assert(one(vals[j]) == one(values[n]));
    }
    assert forall|j: int| 0 <= j < set.len() implies stands_under(by, (#[trigger] set[j]).0)
        || stands_under(gives, set[j].0) by {
        let k = picks.len();
        if j < k {
            assert(doubled(by[picks[j]]) == set[j].0);
        } else {
            assert(set[k + (j - k)].0 == doubled(title(t, of.gives@[j - k])->Some_0));
            assert(doubled(gives[j - k]) == set[j].0);
        }
    }
    assert forall|s: Text| #[trigger] drop.names.contains(s) implies value_at(row, s) is Missing
        && (forall|b: int| 0 <= b < by.len() ==> doubled(#[trigger] by[b]) != s) && (forall|k: int|
        0 <= k < gives.len() ==> doubled(#[trigger] gives[k]) != s) by {
        assert(more.contains(s));
        let i = choose|i: int| 0 <= i < more.len() && more[i] == s;
        assert("$agg."@.is_prefix_of(more[i]));
        lemma_sort_own(s);
    }
    assert forall|b: int| 0 <= b < by.len() implies set_to(
        set,
        vals,
        doubled(#[trigger] by[b]),
        own_keys[b],
    ) || {
        &&& forall|j: int| 0 <= j < set.len() ==> (#[trigger] set[j]).0 != doubled(by[b])
        &&& one(value_at(row, doubled(by[b]))) == one(own_keys[b])
        &&& !drop.names.contains(doubled(by[b]))
    } by {
        assert(title(t, of.by@[b])->Some_0 == by[b]);
        if picks.contains(b) {
            let j = choose|j: int| 0 <= j < picks.len() && picks[j] == b;
            assert(set[j].0 == doubled(by[b]));
            assert(one(vals[j]) == one(own_keys[b]));
        } else {
            assert forall|j: int| 0 <= j < set.len() implies (#[trigger] set[j]).0 != doubled(
                by[b],
            ) by {
                let k = picks.len();
                if j < k {
                    assert(picks[j] != b);
                    assert(doubled(by[picks[j]]) == set[j].0);
                } else {
                    assert(set[k + (j - k)].0 == doubled(title(t, of.gives@[j - k])->Some_0));
                    assert(doubled(by[b]) != doubled(gives[j - k]));
                }
            }
        }
    }
    lemma_window_mapped(row, more, said, set, vals, drop, by, own_keys, gives, values);
}

/// Such a row is tidy.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_window_kept(
    t: Told,
    cols: Columns,
    of: Stats,
    row: Record,
    more: Seq<Text>,
    said: Seq<Value>,
    set: Seq<(Text, means::Term)>,
    picks: Seq<int>,
    drop: means::Naming,
    own_keys: Seq<Value>,
    values: Seq<Value>,
)
    requires
        row_ready(t, cols, of, row, more, said, set, picks, drop, own_keys, values),
    ensures
        apart(inline_cols(t, cols, of)),
        tidy_row(
            inline_cols(t, cols, of),
            window_row(row, more, said, set, picks, drop, own_keys, values),
        ),
{
    hide(stats_ready);
    hide(tidy_row);
    hide(single_keys);
    hide(inline_cols);
    hide(singles_hold);
    hide(gives_one);
    reveal(row_ready);
    let vals = window_vals(own_keys, picks, values);
    let (by, gives) = (titles(t, of.by@), titles(t, of.gives@));
    lemma_names_apart(t, cols, of);
    lemma_sets_once(t, cols, of, row, more, said, set, picks, drop, own_keys, values);
    lemma_inline_cols(t, cols, of);
    assert forall|j: int| 0 <= j < vals.len() implies flat(#[trigger] vals[j]) by {
        if j < picks.len() {
            assert(flat(own_keys[picks[j]]));
        } else {
            assert(flat(values[j - picks.len()]));
        }
    }
    lemma_window_tidy(
        cols,
        inline_cols(t, cols, of),
        inline_names(t, of),
        row,
        more,
        said,
        set,
        vals,
        drop,
    );
}

/// What stands under a name in such a row that it does not set: what the row had.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_window_other(
    t: Told,
    cols: Columns,
    of: Stats,
    row: Record,
    more: Seq<Text>,
    said: Seq<Value>,
    set: Seq<(Text, means::Term)>,
    picks: Seq<int>,
    drop: means::Naming,
    own_keys: Seq<Value>,
    values: Seq<Value>,
    s: Text,
)
    requires
        row_ready(t, cols, of, row, more, said, set, picks, drop, own_keys, values),
        forall|k: int|
            0 <= k < inline_names(t, of).len() ==> doubled(#[trigger] inline_names(t, of)[k]) != s,
    ensures
        value_at(window_row(row, more, said, set, picks, drop, own_keys, values), s) == value_at(
            row,
            s,
        ),
{
    hide(stats_ready);
    hide(tidy_row);
    hide(single_keys);
    hide(singles_hold);
    hide(gives_one);
    reveal(row_ready);
    let vals = window_vals(own_keys, picks, values);
    let (by, gives) = (titles(t, of.by@), titles(t, of.gives@));
    lemma_names_apart(t, cols, of);
    lemma_sets_once(t, cols, of, row, more, said, set, picks, drop, own_keys, values);
    let keys = Seq::new(set.len(), |k: int| set[k].0);
    assert forall|i: int, j: int| 0 <= i < j < keys.len() implies #[trigger] keys[i]
        != #[trigger] keys[j] by {
        assert(set[i].0 != set[j].0);
    }
    assert forall|i: int| 0 <= i < keys.len() implies #[trigger] keys[i] != s by {
        assert(set[i].0 == keys[i]);
    }
    lemma_based_at(beside_row(row, more, said), keys, vals, drop.names, set, drop, s);
    lemma_over_at(row, more, said, s);
    if drop.names.contains(s) {
        assert(more.contains(s));
        let i = choose|i: int| 0 <= i < more.len() && more[i] == s;
        assert("$agg."@.is_prefix_of(more[i]));
    } else {
        assert forall|i: int| 0 <= i < more.len() implies #[trigger] more[i] != s by {
            assert(more.contains(more[i]));
        }
    }
}

/// A column that is said to hold no list after it holds none in such a row.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_window_singles(
    t: Told,
    cols: Columns,
    of: Stats,
    row: Record,
    more: Seq<Text>,
    said: Seq<Value>,
    set: Seq<(Text, means::Term)>,
    picks: Seq<int>,
    drop: means::Naming,
    own_keys: Seq<Value>,
    values: Seq<Value>,
)
    requires
        row_ready(t, cols, of, row, more, said, set, picks, drop, own_keys, values),
    ensures
        singles_hold(
            asked(
                t,
                inline_cols(t, cols, of),
                window_row(row, more, said, set, picks, drop, own_keys, values),
            ),
        ),
{
    hide(stats_ready);
    hide(tidy_row);
    hide(reads_alike);
    hide(single_keys);
    hide(inline_cols);
    hide(singles_hold);
    hide(gives_one);
    reveal(row_ready);
    let vals = window_vals(own_keys, picks, values);
    let (by, gives) = (titles(t, of.by@), titles(t, of.gives@));
    lemma_names_apart(t, cols, of);
    let out = window_row(row, more, said, set, picks, drop, own_keys, values);
    let after = inline_cols(t, cols, of);
    let named = inline_names(t, of);
    lemma_inline_cols(t, cols, of);
    lemma_window_like(t, cols, of, row, more, said, set, picks, drop, own_keys, values);
    lemma_window_kept(t, cols, of, row, more, said, set, picks, drop, own_keys, values);
    assert(flat_row(out) && flat_row(row)) by {
        reveal(tidy_row);
    }
    assert forall|name: Text| said_single(after, name) implies !(#[trigger] read(
        asked(t, after, out),
        name,
    ) is List) by {
        let s = stored(after, name);
        lemma_flat_reads(out, s);
        if named.contains(name) {
            assert(s == doubled(name));
            let j = choose|j: int| 0 <= j < named.len() && named[j] == name;
            let first = put_all(row, by, own_keys);
            lemma_put_all_at(row, by, own_keys, s);
            lemma_put_all_at(first, gives, values, s);
            let bare = put_all(first, gives, values);
            assert(one(value_at(out, s)) == one(value_at(bare, s))) by {
                reveal(reads_alike);
                lemma_rendered_at(bare, Seq::empty(), s);
            }
            if j >= by.len() {
                let n = j - by.len();
                assert(gives[n] == name);
                assert(title(t, of.gives@[n]) == Some(gives[n]));
                assert(value_at(bare, s) == values[n]);
            } else {
                assert(by[j] == name);
                assert forall|i: int| 0 <= i < gives.len() implies doubled(#[trigger] gives[i])
                    != s by {
                    assert(by[j] != gives[i]);
                }
                assert(value_at(bare, s) == own_keys[j]);
            }
        } else {
            assert(stored(after, name) == stored(cols, name) && said_single(cols, name));
            lemma_stored_kinds(cols, name);
            lemma_stored_kinds(after, name);
            assert forall|k: int| 0 <= k < named.len() implies doubled(#[trigger] named[k])
                != s by {
                assert(named.contains(named[k]));
                if doubled(named[k]) == s {
                    lemma_sort_own(s);
                    assert(s == doubled(name));
                    lemma_doubled_one(named[k], name);
                }
            }
            lemma_window_other(t, cols, of, row, more, said, set, picks, drop, own_keys, values, s);
            lemma_flat_reads(row, s);
            assert(!(read(asked(t, cols, row), name) is List)) by {
                reveal(singles_hold);
            }
        }
    }
    reveal(singles_hold);
}

/// The names of the keys and of the fields are apart, also as they are stored.
pub(super) proof fn lemma_names_apart(t: Told, cols: Columns, of: Stats)
    requires
        stats_ready(t, cols, of),
    ensures
        ({
            let (by, gives) = (titles(t, of.by@), titles(t, of.gives@));
            &&& by.len() == of.by@.len() && gives.len() == of.gives@.len()
            &&& forall|k: int| 0 <= k < by.len() ==> title(t, of.by@[k]) == Some(#[trigger] by[k])
            &&& forall|k: int|
                0 <= k < gives.len() ==> title(t, of.gives@[k]) == Some(#[trigger] gives[k])
            &&& forall|i: int, j: int|
                0 <= i < j < by.len() ==> #[trigger] by[i] != #[trigger] by[j] && doubled(by[i])
                    != doubled(by[j])
            &&& forall|i: int, j: int|
                0 <= i < j < gives.len() ==> #[trigger] gives[i] != #[trigger] gives[j] && doubled(
                    gives[i],
                ) != doubled(gives[j])
            &&& forall|b: int, k: int|
                0 <= b < by.len() && 0 <= k < gives.len() ==> #[trigger] by[b]
                    != #[trigger] gives[k] && doubled(by[b]) != doubled(gives[k])
        }),
{
    hide(key_ready);
    hide(field_ready);
    let (by, gives) = (titles(t, of.by@), titles(t, of.gives@));
    assert forall|i: int, j: int| 0 <= i < j < by.len() implies #[trigger] by[i] != #[trigger] by[j]
        && doubled(by[i]) != doubled(by[j]) by {
        assert(title(t, of.by@[i]) != title(t, of.by@[j]));
        lemma_doubled_one(by[i], by[j]);
    }
    assert forall|i: int, j: int| 0 <= i < j < gives.len() implies #[trigger] gives[i]
        != #[trigger] gives[j] && doubled(gives[i]) != doubled(gives[j]) by {
        assert(title(t, of.gives@[i]) != title(t, of.gives@[j]));
        lemma_doubled_one(gives[i], gives[j]);
    }
    assert forall|b: int, k: int| 0 <= b < by.len() && 0 <= k < gives.len() implies #[trigger] by[b]
        != #[trigger] gives[k] && doubled(by[b]) != doubled(gives[k]) by {
        assert(title(t, of.by@[b]) != title(t, of.gives@[k]));
        lemma_doubled_one(by[b], gives[k]);
    }
}

} // verus!

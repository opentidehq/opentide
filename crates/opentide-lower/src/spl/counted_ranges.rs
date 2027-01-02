//! `range` in a table of groups: the `map` after the `group`.
//!
//! What is proved: the `group` has the greatest number of a `range` in the column of its name, and
//! the least in a column that no field has ([`low_name`]). The `map` takes the least from the
//! greatest and takes its column away. So its rows are those of a `group` that has Splunk's `range`
//! ([`lemma_lowered_table`]), and what is proved of such rows is proved of these.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Table as Tuples, Tuple, as_map};
use opentide_semantics::keys::Group;
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{names_it, staying};
use opentide_semantics::value::{
    Record, Text, Value, column as column_at, holds, in_order, one, over, with,
};
use vstd::prelude::*;

use super::counted_flow::{core, is_lowered, kept_told, low_names, lowered, mains};
use super::counted_range::{end_given, is_ranged, lemma_range, lemma_ranges, low_name, ranges};
use super::counted_said::{columns_of, is_said, keyed_groups, rows_at, well};
use super::counted_table::turned_told;
use super::meaning::stages::Searched;
use super::meaning::stages::statistics::{Asked, held_in, keys_said, names_of, numbers_in};
use super::meaning::{Layout, column_of};
use crate::told::applied::{
    lemma_column_there, lemma_filter_in_order, lemma_keys, lemma_same_columns, lemma_with_in_order,
    lemma_with_map,
};
use crate::told::groups::key_columns;
use crate::told::repeated::{are_groups, is_group_row, is_group_table, rows_of, ways_of};
use crate::told::rows::{lemma_map_on, set_on, within};

verus! {

// ---- Records
/// Whether one of some columns has a name.
spec fn among(of: Record, n: Text) -> bool {
    exists|j: int| 0 <= j < of.len() && (#[trigger] of[j]).0 == n
}

/// What a record has with some columns more, each of another name.
proof fn lemma_over(r: Record, of: Record)
    requires
        in_order(r),
        forall|i: int, j: int|
            0 <= i < j < of.len() ==> (#[trigger] of[i]).0 != (#[trigger] of[j]).0,
    ensures
        in_order(over(r, of)),
        forall|j: int|
            0 <= j < of.len() ==> as_map(over(r, of)).contains_key((#[trigger] of[j]).0) && as_map(
                over(r, of),
            )[of[j].0] == of[j].1,
        forall|n: Text|
            !among(of, n) ==> #[trigger] as_map(over(r, of)).contains_key(n) == as_map(
                r,
            ).contains_key(n) && (as_map(r).contains_key(n) ==> as_map(over(r, of))[n] == as_map(
                r,
            )[n]),
    decreases of.len(),
{
    if of.len() > 0 {
        let (less, x) = (of.drop_last(), of.last());
        assert forall|i: int, j: int| 0 <= i < j < less.len() implies (#[trigger] less[i]).0 != (
        #[trigger] less[j]).0 by {
            assert(less[i] == of[i] && less[j] == of[j]);
        }
        lemma_over(r, less);
        let was = over(r, less);
        lemma_with_in_order(was, x.0, x.1);
        lemma_with_map(was, x.0, x.1);
        assert(over(r, of) == with(was, x.0, x.1));
        assert(of[of.len() - 1] == x);
        assert forall|j: int| 0 <= j < of.len() implies as_map(over(r, of)).contains_key(
            (#[trigger] of[j]).0,
        ) && as_map(over(r, of))[of[j].0] == of[j].1 by {
            if j < less.len() {
                assert(less[j] == of[j]);
                assert(of[j].0 != of[of.len() - 1].0);
            }
        }
        assert forall|n: Text| !among(of, n) implies #[trigger] as_map(over(r, of)).contains_key(n)
            == as_map(r).contains_key(n) && (as_map(r).contains_key(n) ==> as_map(over(r, of))[n]
            == as_map(r)[n]) by {
            assert(!among(less, n)) by {
                if among(less, n) {
                    let j = choose|j: int| 0 <= j < less.len() && (#[trigger] less[j]).0 == n;
                    assert(of[j] == less[j]);
                }
            }
            assert(n != x.0);
        }
    }
}

/// What stays is what that filter leaves.
proof fn lemma_staying_is(
    r: Record,
    left: Option<means::Naming>,
    drop: means::Naming,
    keep: spec_fn((Text, Value)) -> bool,
)
    requires
        left is None,
        drop.like.len() == 0,
        forall|c: (Text, Value)| #[trigger] keep(c) == !drop.names.contains(c.0),
    ensures
        staying(r, left, drop) == r.filter(keep),
{
    let same = |c: (Text, Value)|
        !names_it(drop, c.0) && match left {
            Some(of) => names_it(of, c.0),
            None => true,
        };
    assert(staying(r, left, drop) == r.filter(same));
    super::cells::lemma_same_filter(r, keep, same);
}

/// What a record has of which some columns are gone.
proof fn lemma_without(r: Record, drop: means::Naming)
    requires
        in_order(r),
        drop.like.len() == 0,
    ensures
        in_order(staying(r, None, drop)),
        forall|n: Text| #[trigger]
            as_map(staying(r, None, drop)).contains_key(n) == (as_map(r).contains_key(n)
                && !drop.names.contains(n)),
        forall|n: Text|
            as_map(staying(r, None, drop)).contains_key(n) ==> #[trigger] as_map(
                staying(r, None, drop),
            )[n] == as_map(r)[n],
{
    let keep = |c: (Text, Value)| !drop.names.contains(c.0);
    lemma_staying_is(r, None, drop, keep);
    lemma_filter_in_order(r, keep);
    assert forall|n: Text|
        #![trigger as_map(r.filter(keep)).contains_key(n)]
        #![trigger as_map(r.filter(keep))[n]]
        as_map(r.filter(keep)).contains_key(n) == (as_map(r).contains_key(n)
            && !drop.names.contains(n)) && (as_map(r.filter(keep)).contains_key(n) ==> as_map(
            r.filter(keep),
        )[n] == as_map(r)[n]) by {
        opentide_semantics::kept_columns::lemma_left(r, keep, n);
        lemma_keys(r, n);
        lemma_keys(r.filter(keep), n);
    }
}

// ---- Names
/// The column of a least number is no field's, and each name has its own.
proof fn lemma_low_names(a: Text, b: Text)
    ensures
        low_name(a) != column_of(b),
        low_name(a) == low_name(b) ==> a == b,
{
    reveal_strlit("$low:");
    let low = "$low:"@;
    assert(low_name(a)[0] == '$' && low_name(a)[1] == 'l');
    if low_name(a) == low_name(b) {
        assert(a =~= low_name(a).skip(5));
        assert(b =~= low_name(b).skip(5));
    }
    super::cells::lemma_column_of(a, b);
    assert(column_of(b).len() > 1 && column_of(b)[0] == '$' ==> column_of(b)[1] == '$');
}

/// What the `group` of a row has of each aggregate: those that are asked, and the least numbers.
spec fn cells_had(asks: Seq<Asked>, said: Seq<Value>) -> Record {
    Seq::new(
        (asks.len() + ranges(asks).len()) as nat,
        |k: int|
            (
                if k < asks.len() {
                    column_of(asks[k].name)
                } else {
                    low_name(asks[ranges(asks)[k - asks.len()]].name)
                },
                said[k],
            ),
    )
}

/// What the `map` gives of each aggregate that is asked.
spec fn cells_after(asks: Seq<Asked>, last: Seq<Value>) -> Record {
    Seq::new(asks.len(), |j: int| (column_of(asks[j].name), last[j]))
}

/// The names of all are different, and none is a key's.
#[verifier::spinoff_prover]
proof fn lemma_apart(by: Seq<Text>, asks: Seq<Asked>, said: Seq<Value>)
    requires
        by.no_duplicates(),
        names_of(asks).no_duplicates(),
        forall|j: int| 0 <= j < asks.len() ==> !by.contains((#[trigger] asks[j]).name),
    ensures
        forall|i: int, j: int|
            0 <= i < j < cells_had(asks, said).len() ==> (#[trigger] cells_had(asks, said)[i]).0
                != (#[trigger] cells_had(asks, said)[j]).0,
        forall|i: int, j: int|
            0 <= i < j < by.len() ==> column_of(#[trigger] by[i]) != column_of(#[trigger] by[j]),
        forall|i: int, j: int|
            0 <= i < by.len() && 0 <= j < asks.len() ==> column_of(#[trigger] by[i]) != column_of(
                (#[trigger] asks[j]).name,
            ),
{
    lemma_ranges(asks);
    let all = cells_had(asks, said);
    let n = asks.len();
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies (#[trigger] all[i]).0 != (
    #[trigger] all[j]).0 by {
        let a = if i < n {
            i
        } else {
            ranges(asks)[i - n]
        };
        let b = if j < n {
            j
        } else {
            ranges(asks)[j - n]
        };
        assert(names_of(asks)[a] == asks[a].name && names_of(asks)[b] == asks[b].name);
        lemma_low_names(asks[a].name, asks[b].name);
        lemma_low_names(asks[b].name, asks[a].name);
        super::cells::lemma_column_of(asks[a].name, asks[b].name);
    }
    assert forall|i: int, j: int| 0 <= i < j < by.len() implies column_of(#[trigger] by[i])
        != column_of(#[trigger] by[j]) by {
        super::cells::lemma_column_of(by[i], by[j]);
    }
    assert forall|i: int, j: int| 0 <= i < by.len() && 0 <= j < asks.len() implies column_of(
        #[trigger] by[i],
    ) != column_of((#[trigger] asks[j]).name) by {
        super::cells::lemma_column_of(by[i], asks[j].name);
    }
}

// ---- One row
/// The values of the columns that are asked, after the `map`.
spec fn said_after(asks: Seq<Asked>, said: Seq<Value>) -> Seq<Value> {
    Seq::new(
        asks.len(),
        |j: int|
            if asks[j].function is Range {
                opentide_semantics::number::arithmetic(
                    opentide_semantics::number::Operation::Subtract,
                    one(said[j]),
                    one(said[asks.len() + ranges(asks).index_of(j)]),
                )
            } else {
                said[j]
            },
    )
}

/// The place of a `range` among them.
proof fn lemma_its_place(asks: Seq<Asked>, m: int)
    requires
        0 <= m < ranges(asks).len(),
    ensures
        ranges(asks).index_of(ranges(asks)[m]) == m,
{
    lemma_ranges(asks);
    let all = ranges(asks);
    assert(all.contains(all[m]));
    let n = all.index_of(all[m]);
    assert(0 <= n < all.len() && all[n] == all[m]);
    if n < m {
        assert(all[n] < all[m]);
    } else if m < n {
        assert(all[m] < all[n]);
    }
}

/// The `map` makes of the row of a group the row that a `group` with Splunk's `range` has.
#[verifier::spinoff_prover]
proof fn lemma_lowered_row(
    by: Seq<Text>,
    asks: Seq<Asked>,
    base: Record,
    k: Seq<Value>,
    said: Seq<Value>,
    p: means::Plan,
    values: Seq<Value>,
)
    requires
        by.no_duplicates(),
        names_of(asks).no_duplicates(),
        forall|j: int| 0 <= j < asks.len() ==> !by.contains((#[trigger] asks[j]).name),
        is_lowered(asks, p),
        ranges(asks).len() > 0,
        base == over(Seq::empty(), key_columns(columns_of(by), k)),
        said.len() == asks.len() + ranges(asks).len(),
        values == Seq::new(
            p->Map_set.len(),
            |m: int| lowered(over(base, cells_had(asks, said)), asks[ranges(asks)[m]].name),
        ),
    ensures
        set_on(over(base, cells_had(asks, said)), p->Map_set, p->Map_keep, p->Map_drop, values)
            == over(base, cells_after(asks, said_after(asks, said))),
{
    let (set, drop) = (p->Map_set, p->Map_drop);
    let (had, after) = (cells_had(asks, said), cells_after(asks, said_after(asks, said)));
    let n = asks.len() as int;
    let keyed = key_columns(columns_of(by), k);
    let late = ranges(asks);
    lemma_ranges(asks);
    lemma_apart(by, asks, said);
    assert(in_order(Seq::<(Text, Value)>::empty()));
    assert forall|i: int, j: int| 0 <= i < j < keyed.len() implies (#[trigger] keyed[i]).0 != (
    #[trigger] keyed[j]).0 by {
        assert(keyed[i].0 == column_of(by[i]) && keyed[j].0 == column_of(by[j]));
    }
    lemma_over(Seq::empty(), keyed);
    lemma_over(base, had);
    let row = over(base, had);
    lemma_without(row, drop);
    let less = staying(row, None, drop);
    let new = Seq::new(set.len(), |m: int| (set[m].0, values[m]));
    assert forall|i: int, j: int| 0 <= i < j < new.len() implies (#[trigger] new[i]).0 != (
    #[trigger] new[j]).0 by {
        assert(set[i].0 == had[late[i]].0 && set[j].0 == had[late[j]].0);
        assert(late[i] < late[j]);
    }
    lemma_over(less, new);
    assert forall|i: int, j: int| 0 <= i < j < after.len() implies (#[trigger] after[i]).0 != (
    #[trigger] after[j]).0 by {
        assert(had[i].0 != had[j].0);
    }
    lemma_over(base, after);
    let (one_way, other) = (over(less, new), over(base, after));
    assert forall|name: Text| #[trigger]
        as_map(one_way).contains_key(name) == as_map(other).contains_key(name) && (as_map(
            other,
        ).contains_key(name) ==> as_map(one_way)[name] == as_map(other)[name]) by {
        if among(after, name) {
            let j = choose|j: int| 0 <= j < after.len() && (#[trigger] after[j]).0 == name;
            assert(had[j].0 == name && had[j].1 == said[j]);
            if asks[j].function is Range {
                let m = choose|m: int| 0 <= m < late.len() && late[m] == j;
                lemma_its_place(asks, m);
                assert(set[m].0 == name);
                assert(new[m].0 == name);
                assert(had[n + m].0 == low_name(asks[j].name) && had[n + m].1 == said[n + m]);
                lemma_column_there(row, had[j].0);
                lemma_column_there(row, had[n + m].0);
                assert(new[m].1 == after[j].1);
            } else {
                assert(!among(new, name)) by {
                    if among(new, name) {
                        let m = choose|m: int| 0 <= m < new.len() && (#[trigger] new[m]).0 == name;
                        assert(set[m].0 == had[late[m]].0);
                        assert(late[m] != j);
                        if late[m] < j {
                            assert(had[late[m]].0 != had[j].0);
                        } else {
                            assert(had[j].0 != had[late[m]].0);
                        }
                    }
                }
                assert(!drop.names.contains(name)) by {
                    if drop.names.contains(name) {
                        let m = choose|m: int| 0 <= m < drop.names.len() && drop.names[m] == name;
                        lemma_low_names(asks[late[m]].name, asks[j].name);
                    }
                }
                assert(as_map(less)[name] == as_map(row)[name]);
            }
        } else {
            assert(!among(new, name)) by {
                if among(new, name) {
                    let m = choose|m: int| 0 <= m < new.len() && (#[trigger] new[m]).0 == name;
                    assert(set[m].0 == after[late[m]].0);
                }
            }
            if among(had, name) {
                let i = choose|i: int| 0 <= i < had.len() && (#[trigger] had[i]).0 == name;
                assert(i >= n) by {
                    if i < n {
                        assert(after[i].0 == name);
                    }
                }
                assert(drop.names[i - n] == name);
                assert(!as_map(base).contains_key(name)) by {
                    if among(keyed, name) {
                        let q = choose|q: int|
                            0 <= q < keyed.len() && (#[trigger] keyed[q]).0 == name;
                        lemma_low_names(asks[late[i - n]].name, by[q]);
                    }
                    assert(!as_map(Seq::<(Text, Value)>::empty()).contains_key(name));
                }
            } else {
                assert(!drop.names.contains(name)) by {
                    if drop.names.contains(name) {
                        let m = choose|m: int| 0 <= m < drop.names.len() && drop.names[m] == name;
                        assert(had[n + m].0 == name);
                    }
                }
            }
        }
    }
    assert(as_map(one_way) =~= as_map(other));
    lemma_same_columns(one_way, other);
    assert(Seq::new(set.len(), |k: int| (set[k].0, values[k])) =~= new);
}

/// What is said of the columns after the `map` is what is asked.
#[verifier::spinoff_prover]
proof fn lemma_said_after(
    s: Searched,
    cols: Layout,
    asks: Seq<Asked>,
    found: Seq<int>,
    table: Tuples,
    members: Seq<int>,
    said: Seq<Value>,
    j: int,
)
    requires
        0 <= j < asks.len(),
        said.len() == asks.len() + ranges(asks).len(),
        asks[j].function is Range ==> is_said(cols, asks[j]),
        forall|k: int|
            0 <= k < said.len() ==> kept_told(s, cols, asks, found)(
                k,
                table,
                members,
                #[trigger] said[k],
            ),
    ensures
        turned_told(s, cols, asks, found)(j, table, members, said_after(asks, said)[j]),
{
    hide(held_in);
    hide(numbers_in);
    hide(end_given);
    hide(opentide_semantics::number::arithmetic);
    hide(super::counted_range::range_fits);
    hide(super::meaning::stages::statistics::spread_over);
    lemma_ranges(asks);
    let n = asks.len() as int;
    assert(kept_told(s, cols, asks, found)(j, table, members, said[j]));
    if asks[j].function is Range {
        assert(is_ranged(cols, asks[j]));
        let m = ranges(asks).index_of(j);
        assert(ranges(asks).contains(j));
        assert(0 <= m < ranges(asks).len() && ranges(asks)[m] == j);
        assert(kept_told(s, cols, asks, found)(n + m, table, members, said[n + m]));
        let held = held_in(s, cols, rows_at(table, members), asks[j].of);
        let numbers = numbers_in(held, false);
        super::counted_sums::lemma_numbers_in(held);
        lemma_range(numbers, said[j], said[n + m]);
        assert(one(said[j]) == said[j] && one(said[n + m]) == said[n + m]) by {
            reveal(end_given);
        }
    }
}

// ---- The table
/// The rows after the `map` are those of a `group` that has what is asked.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_lowered_table(
    w: World,
    p: means::Plan,
    at: Scope,
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    table: Tuples,
    values: spec_fn(Record) -> Seq<Value>,
    found: Seq<int>,
    one_row: bool,
    fine: spec_fn(Seq<Value>) -> bool,
    mid: Tuples,
)
    requires
        p is Map,
        core(p) is Group,
        ranges(asks).len() > 0,
        is_lowered(asks, p),
        keyed_groups(cols, by, asks),
        core(p)->Group_names == columns_of(by),
        core(p)->Group_aggs.len() == asks.len() + ranges(asks).len(),
        forall|j: int|
            0 <= j < asks.len() ==> (#[trigger] core(p)->Group_aggs[j]).name == column_of(
                asks[j].name,
            ),
        forall|m: int|
            0 <= m < ranges(asks).len() ==> (#[trigger] core(p)->Group_aggs[asks.len() + m]).name
                == low_name(asks[ranges(asks)[m]].name),
        gives_table(w, core(p), at.part(0)) == Ok::<Tuples, opentide_semantics::env::Stop>(mid),
        is_group_table(
            table,
            core(p)->Group_names,
            core(p)->Group_aggs,
            values,
            kept_told(s, cols, asks, found),
            one_row,
            fine,
            mid,
        ),
    ensures
        gives_table(w, p, at) matches Ok(out) && is_group_table(
            table,
            core(p)->Group_names,
            mains(p, asks),
            values,
            turned_told(s, cols, asks, found),
            one_row,
            fine,
            out,
        ),
{
    hide(kept_told);
    hide(turned_told);
    hide(lowered);
    hide(is_said);
    hide(is_group_row);
    let (kept, told) = (kept_told(s, cols, asks, found), turned_told(s, cols, asks, found));
    let (names, aggs) = (core(p)->Group_names, core(p)->Group_aggs);
    let late = ranges(asks);
    let (set, keep, drop) = (p->Map_set, p->Map_keep, p->Map_drop);
    let read = |row: Record| Seq::new(set.len(), |m: int| lowered(row, asks[late[m]].name));
    let good = |row: Record| true;
    assert forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k
            < set.len() implies #[trigger] crate::told::gives(
        w,
        set[k].1,
        here,
        read(here.row)[k],
    ) by {
        assert(set[k].0 == column_of(asks[late[k]].name));
        assert(crate::told::gives(w, set[k].1, here, lowered(here.row, asks[late[k]].name)));
    }
    lemma_map_on(w, p, at, read, good);
    let out = gives_table(w, p, at)->Ok_0;
    let groups = choose|groups: Seq<Group>|
        #![trigger groups.len()]
        {
            &&& mid.len() == groups.len()
            &&& if table.len() == 0 && names.len() == 0 && one_row {
                groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
            } else {
                are_groups(
                    groups,
                    |k: Seq<opentide_semantics::value::Key>|
                        rows_of(ways_of(table, values), table.len(), k),
                    fine,
                )
            }
            &&& forall|g: int|
                0 <= g < groups.len() ==> is_group_row(
                    table,
                    names,
                    aggs,
                    kept,
                    groups[g],
                    (#[trigger] mid[g]).row,
                )
        };
    assert forall|g: int| 0 <= g < groups.len() implies is_group_row(
        table,
        names,
        mains(p, asks),
        told,
        groups[g],
        (#[trigger] out[g]).row,
    ) by {
        assert(out[g].row == set_on(mid[g].row, set, keep, drop, read(mid[g].row)));
        assert(is_group_row(table, names, aggs, kept, groups[g], mid[g].row));
        lemma_row_lowered(
            s,
            cols,
            by,
            asks,
            p,
            table,
            found,
            groups[g],
            mid[g].row,
            read(mid[g].row),
        );
    }
    assert(out.len() == groups.len());
}

/// One of its rows.
#[verifier::spinoff_prover]
proof fn lemma_row_lowered(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    p: means::Plan,
    table: Tuples,
    found: Seq<int>,
    g: Group,
    row: Record,
    values: Seq<Value>,
)
    requires
        p is Map,
        core(p) is Group,
        ranges(asks).len() > 0,
        is_lowered(asks, p),
        keyed_groups(cols, by, asks),
        core(p)->Group_aggs.len() == asks.len() + ranges(asks).len(),
        forall|j: int|
            0 <= j < asks.len() ==> (#[trigger] core(p)->Group_aggs[j]).name == column_of(
                asks[j].name,
            ),
        forall|m: int|
            0 <= m < ranges(asks).len() ==> (#[trigger] core(p)->Group_aggs[asks.len() + m]).name
                == low_name(asks[ranges(asks)[m]].name),
        is_group_row(
            table,
            columns_of(by),
            core(p)->Group_aggs,
            kept_told(s, cols, asks, found),
            g,
            row,
        ),
        values == Seq::new(p->Map_set.len(), |m: int| lowered(row, asks[ranges(asks)[m]].name)),
    ensures
        is_group_row(
            table,
            columns_of(by),
            mains(p, asks),
            turned_told(s, cols, asks, found),
            g,
            set_on(row, p->Map_set, p->Map_keep, p->Map_drop, values),
        ),
{
    hide(kept_told);
    hide(turned_told);
    hide(lowered);
    hide(is_said);
    hide(is_lowered);
    hide(set_on);
    let aggs = core(p)->Group_aggs;
    let kept = kept_told(s, cols, asks, found);
    let base = over(Seq::empty(), key_columns(columns_of(by), g.values));
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> kept(k, table, g.rows, #[trigger] said[k])) && row == over(
            base,
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    assert(Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])) =~= cells_had(asks, said)) by {
        assert forall|k: int| 0 <= k < aggs.len() implies (#[trigger] aggs[k]).name == cells_had(
            asks,
            said,
        )[k].0 by {
            if k >= asks.len() {
                assert(aggs[asks.len() + (k - asks.len())].name == low_name(
                    asks[ranges(asks)[k - asks.len()]].name,
                ));
            }
        }
    }
    lemma_lowered_row(by, asks, base, g.values, said, p, values);
    let last = said_after(asks, said);
    assert forall|j: int| 0 <= j < asks.len() implies turned_told(s, cols, asks, found)(
        j,
        table,
        g.rows,
        #[trigger] last[j],
    ) by {
        assert(is_said(cols, asks[j]));
        lemma_said_after(s, cols, asks, found, table, g.rows, said, j);
    }
    let all = mains(p, asks);
    assert(Seq::new(all.len(), |k: int| (all[k].name, last[k])) =~= cells_after(asks, last));
    assert(last.len() == all.len());
}

} // verus!

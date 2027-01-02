//! A `window` over the whole of each group gives each row, beside its columns, what a `group`
//! gives of the rows with its key.
//!
//! What is proved: [`super::lemma_group_each`] for a `window` with no order of its own and the
//! frame `all`, whose keys are read whole ([`lemma_window_each`]). The rows come out in any
//! order. Each aggregate reads the rows of the group in an order that the engine picks, which
//! [`lemma_told_turned`] shows to be one of those that a `group` may read them in.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{aggregate, aggregated, own_scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Crumb, Site, Table, each, is_order, picked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::window_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{By, Group, grouped_by, in_picked_order, ordered};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{agg, aggs as aggs_of, frame, keyed, ordering, says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{FrameOf, framed, parts, windowed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, over};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::seq_lib::{group_seq_properties, group_to_multiset_ensures};

#[cfg(verus_keep_ghost)]
use super::super::super::rows::within;
#[cfg(verus_keep_ghost)]
use super::super::super::sequences::lemma_each_row_is;
#[cfg(verus_keep_ghost)]
use super::super::super::windowed::{
    gathered, lemma_each_row_ones, lemma_filter_once, lemma_gathered_once, lemma_gathered_pairs,
    lemma_one_key, lemma_one_part, lemma_whole_ways, lemma_window_is, ones, unplaced, window_alone,
    window_group, window_row,
};
#[cfg(verus_keep_ghost)]
use super::super::super::*;
#[cfg(verus_keep_ghost)]
use super::super::*;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

// Rows in another order ---------------------------------------------------------------
/// Values that are the same but for their order are some order of each other.
pub(crate) proof fn lemma_order_between(a: Seq<Value>, b: Seq<Value>) -> (p: Seq<int>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        is_order(p, b.len()),
        a == p.map_values(|i: int| b[i]),
    decreases a.len(),
{
    broadcast use group_to_multiset_ensures;

    assert(a.len() == b.len()) by {
        assert(a.to_multiset().len() == a.len() && b.to_multiset().len() == b.len());
    }
    if a.len() == 0 {
        let p = Seq::<int>::empty();
        assert(a =~= p.map_values(|i: int| b[i]));
        p
    } else {
        let x = a.last();
        let less = a.drop_last();
        assert(a =~= less.push(x));
        assert(a.contains(x)) by {
            assert(a[a.len() - 1] == x);
        }
        assert(a.to_multiset().count(x) > 0);
        assert(b.contains(x));
        let j = b.index_of(x);
        let rest = b.remove(j);
        assert(rest.to_multiset() =~= b.to_multiset().remove(x));
        assert(a.to_multiset() =~= less.to_multiset().insert(x));
        assert(less.to_multiset() =~= rest.to_multiset());
        let q = lemma_order_between(less, rest);
        let up = |i: int|
            if i < j {
                i
            } else {
                i + 1
            };
        let p = q.map_values(up).push(j);
        assert forall|k: int| 0 <= k < a.len() implies a[k] == p.map_values(|i: int| b[i])[k] by {
            if k < less.len() {
                assert(less[k] == q.map_values(|i: int| rest[i])[k]);
                assert(0 <= q[k] < rest.len());
                assert(p[k] == up(q[k]));
            } else {
                assert(p[k] == j);
            }
        }
        assert(a =~= p.map_values(|i: int| b[i]));
        assert forall|k: int| 0 <= k < b.len() implies 0 <= #[trigger] p[k] < b.len() by {
            if k < less.len() {
                assert(0 <= q[k] < rest.len());
                assert(p[k] == up(q[k]));
            }
        }
        assert forall|k: int, l: int| 0 <= k < l < b.len() implies #[trigger] p[k]
            != #[trigger] p[l] by {
            assert(p[k] == up(q[k]));
            assert(0 <= q[k] < rest.len());
            if l < less.len() {
                assert(p[l] == up(q[l]));
                assert(q[k] != q[l]);
            }
        }
        p
    }
}

/// What is read of some rows without one of them, and of that one.
proof fn lemma_read_without(
    each: bool,
    rows: Table,
    members: Seq<int>,
    value: spec_fn(Record) -> Value,
    j: int,
)
    requires
        0 <= j < members.len(),
    ensures
        read_of(each, rows, members, value).to_multiset() == read_of(
            each,
            rows,
            members.remove(j),
            value,
        ).to_multiset().add(elements_of(each, value(rows[members[j]].row)).to_multiset()),
    decreases members.len(),
{
    let less = members.drop_last();
    let last = members.len() - 1;
    let end = elements_of(each, value(rows[members.last()].row));
    let one = elements_of(each, value(rows[members[j]].row));
    vstd::seq_lib::lemma_multiset_commutative(read_of(each, rows, less, value), end);
    if j == last {
        assert(members.remove(j) =~= less);
    } else {
        let rest = members.remove(j);
        assert(rest.drop_last() =~= less.remove(j));
        assert(rest.last() == members.last());
        assert(less[j] == members[j]);
        lemma_read_without(each, rows, less, value, j);
        let inner = read_of(each, rows, less.remove(j), value);
        vstd::seq_lib::lemma_multiset_commutative(inner, end);
        assert(read_of(each, rows, rest, value) == inner + end);
        assert(read_of(each, rows, members, value).to_multiset() =~= read_of(
            each,
            rows,
            rest,
            value,
        ).to_multiset().add(one.to_multiset()));
    }
}

/// What is read of some rows is the same in any order of them, but for its order.
proof fn lemma_read_turned(
    each: bool,
    rows: Table,
    a: Seq<int>,
    b: Seq<int>,
    value: spec_fn(Record) -> Value,
)
    requires
        a.no_duplicates(),
        b.no_duplicates(),
        forall|i: int| #[trigger] a.contains(i) <==> b.contains(i),
    ensures
        read_of(each, rows, a, value).to_multiset() == read_of(each, rows, b, value).to_multiset(),
    decreases a.len(),
{
    if a.len() == 0 {
        if b.len() > 0 {
            assert(b.contains(b[0]));
            assert(a.contains(b[0]));
        }
        assert(a =~= b);
    } else {
        let x = a.last();
        let less = a.drop_last();
        assert(a.contains(a[a.len() - 1]));
        assert(b.contains(x));
        let j = b.index_of(x);
        let rest = b.remove(j);
        assert forall|i: int| #[trigger] less.contains(i) <==> rest.contains(i) by {
            if less.contains(i) {
                let k = less.index_of(i);
                assert(a[k] == i && a[a.len() - 1] == x && i != x);
                assert(a.contains(i));
                assert(b.contains(i));
                let m = b.index_of(i);
                assert(rest[if m < j {
                    m
                } else {
                    m - 1
                }] == i);
            }
            if rest.contains(i) {
                let m = rest.index_of(i);
                let n = if m < j {
                    m
                } else {
                    m + 1
                };
                assert(b[n] == i && i != x);
                assert(b.contains(i));
                assert(a.contains(i));
                let k = a.index_of(i);
                assert(less[k] == i);
            }
        }
        assert(rest.no_duplicates()) by {
            assert forall|m: int, n: int|
                0 <= m < rest.len() && 0 <= n < rest.len() && m != n implies rest[m] != rest[n] by {
                let up = |i: int|
                    if i < j {
                        i
                    } else {
                        i + 1
                    };
                assert(rest[m] == b[up(m)] && rest[n] == b[up(n)]);
            }
        }
        lemma_read_turned(each, rows, less, rest, value);
        lemma_read_without(each, rows, b, value, j);
        lemma_read_without(each, rows, a, value, a.len() - 1);
        assert(a.remove(a.len() - 1) =~= less);
    }
}

/// What an aggregate says of some rows it says of them in any order.
pub proof fn lemma_told_turned(
    e: Env,
    a: means::Aggregate,
    rows: Table,
    one: Seq<int>,
    two: Seq<int>,
    value: Option<spec_fn(Record) -> Value>,
    v: Value,
)
    requires
        one.no_duplicates(),
        two.no_duplicates(),
        forall|i: int| #[trigger] one.contains(i) <==> two.contains(i),
        is_told(e, a, rows, one, value, v),
    ensures
        is_told(e, a, rows, two, value, v),
{
    let exact = choose|exact: Value| #[trigger]
        is_exactly(e, a, rows, one, value, exact) && (v == exact || (a.estimate is Some && exists|
            site: Site,
        |
            v == #[trigger] (e.estimates)(site, exact)));
    lemma_same_length(one, two);
    assert(is_exactly(e, a, rows, two, value, exact)) by {
        if let Some(read) = value {
            if is_ranked(a) {
                let (mine, theirs) = (pairs_of(rows, one, read), pairs_of(rows, two, read));
                let last = a.agg is Last;
                if mine.len() > 0 {
                    let k = choose|k: int|
                        0 <= k < mine.len() && exact == opentide_semantics::value::one(
                            (#[trigger] mine[k]).0,
                        ) && forall|j: int|
                            0 <= j < mine.len() ==> !is_past(
                                (#[trigger] mine[j]).1,
                                mine[k].1,
                                last,
                            );
                    assert(one.contains(one[k]));
                    assert(two.contains(one[k]));
                    let n = two.index_of(one[k]);
                    assert(theirs[n] == mine[k]);
                    assert forall|j: int| 0 <= j < theirs.len() implies !is_past(
                        (#[trigger] theirs[j]).1,
                        theirs[n].1,
                        last,
                    ) by {
                        assert(two.contains(two[j]));
                        assert(one.contains(two[j]));
                        let m = one.index_of(two[j]);
                        assert(mine[m] == theirs[j]);
                    }
                }
            } else {
                let (mine, theirs) = (
                    read_of(a.each, rows, one, read),
                    read_of(a.each, rows, two, read),
                );
                let order = choose|order: Seq<int>| #[trigger]
                    is_order(order, mine.len()) && {
                        let every = order.map_values(|i: int| read_of(a.each, rows, one, read)[i]);
                        &&& is_arranged(a) ==> in_turn(every, is_falling(a))
                        &&& exact == aggregated(e, a, every, present(every))
                    };
                let every = order.map_values(|i: int| mine[i]);
                assert(every =~= order.map_values(|i: int| read_of(a.each, rows, one, read)[i]));
                lemma_read_turned(a.each, rows, one, two, read);
                lemma_order_same(mine, order);
                let next = lemma_order_between(every, theirs);
                assert(next.map_values(|i: int| theirs[i]) =~= next.map_values(
                    |i: int| read_of(a.each, rows, two, read)[i],
                ));
                assert(is_order(next, read_of(a.each, rows, two, read).len()));
            }
        }
    }
}

/// Some values in an order are those values.
proof fn lemma_order_same(of: Seq<Value>, order: Seq<int>)
    requires
        is_order(order, of.len()),
    ensures
        order.map_values(|i: int| of[i]).to_multiset() == of.to_multiset(),
    decreases of.len(),
{
    broadcast use group_to_multiset_ensures;

    let out = order.map_values(|i: int| of[i]);
    if of.len() == 0 {
        assert(out =~= of);
    } else {
        let j = order.last();
        assert(j == order[order.len() - 1]);
        let rest = of.remove(j);
        let down = |i: int|
            if i < j {
                i
            } else {
                i - 1
            };
        let less = order.drop_last().map_values(down);
        assert forall|k: int| 0 <= k < rest.len() implies 0 <= #[trigger] less[k] < rest.len() by {
            assert(order[k] != order[order.len() - 1]);
            assert(0 <= order[k] < of.len());
        }
        assert forall|k: int, l: int| 0 <= k < l < rest.len() implies #[trigger] less[k]
            != #[trigger] less[l] by {
            assert(order[k] != order[l]);
            assert(order[k] != order[order.len() - 1]);
            assert(order[l] != order[order.len() - 1]);
        }
        lemma_order_same(rest, less);
        let before = less.map_values(|i: int| rest[i]);
        assert(out =~= before.push(of[j])) by {
            assert forall|k: int| 0 <= k < before.len() implies out[k] == before[k] by {
                assert(order[k] != order[order.len() - 1]);
                assert(0 <= order[k] < of.len());
            }
        }
        assert(rest.to_multiset() =~= of.to_multiset().remove(of[j]));
        assert(of.contains(of[j]));
        assert(out.to_multiset() =~= of.to_multiset());
    }
}

/// Rows that are the same, each once, are as many.
proof fn lemma_same_length(a: Seq<int>, b: Seq<int>)
    requires
        a.no_duplicates(),
        b.no_duplicates(),
        forall|i: int| #[trigger] a.contains(i) <==> b.contains(i),
    ensures
        a.len() == b.len(),
{
    a.unique_seq_to_set();
    b.unique_seq_to_set();
    assert(a.to_set() =~= b.to_set()) by {
        assert forall|i: int| a.to_set().contains(i) <==> b.to_set().contains(i) by {
            assert(a.contains(i) <==> b.contains(i));
        }
    }
}

// A window ----------------------------------------------------------------------------
/// Whether a row is another with what each aggregate says of some rows beside its columns.
pub open spec fn is_beside(
    e: Env,
    rows: Table,
    aggs: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    members: Seq<int>,
    i: int,
    t: Tuple,
) -> bool {
    &&& t.behind == rows[i].behind
    &&& exists|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_told(
                e,
                aggs[k],
                rows,
                counted(rows, members, only[k]),
                read[k],
                #[trigger] said[k],
            )) && t.row == over(rows[i].row, Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])))
}

/// Where an aggregate of a `window` over the whole of each group is read, for one row: `at` is
/// where the `window` is.
pub open spec fn row_site(at: Site, row: nat, name: Text) -> Site {
    at.at(Crumb::Part(3)).at(Crumb::Part(row)).at(Crumb::Part(1)).at(Crumb::Aggregate(name))
}

/// Held of an engine that computes an aggregate once for the rows of a group, and gives each
/// row of the group that value: the order in which the aggregate reads the rows and the
/// estimate that is made of them are the same for each row. Without it a `window` may read the
/// rows of a group in one order for one row and in another for the next.
pub open spec fn computes_once(e: Env) -> bool {
    forall|at: Site, i: nat, j: nat, name: Text|
        #![trigger row_site(at, i, name), row_site(at, j, name)]
        {
            &&& forall|n: nat| #[trigger]
                picked(e, row_site(at, i, name), n) == picked(e, row_site(at, j, name), n)
            &&& forall|v: Value| #[trigger]
                (e.estimates)(row_site(at, i, name), v) == (e.estimates)(row_site(at, j, name), v)
        }
}

/// What the aggregates of a `window` say of a row of a group, whose rows are read as `part`.
spec fn row_told(
    w: World,
    aggs: Seq<means::Aggregate>,
    table: Table,
    part: Seq<int>,
    at: Scope,
    row: int,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
) -> Seq<Value> {
    Seq::new(
        aggs.len(),
        |k: int|
            aggregate_as(
                w,
                aggs[k],
                table,
                counted(table, part, only[k]),
                at.part(1).site,
                row_site(at.site, row as nat, aggs[k].name),
                read[k],
            ),
    )
}

/// It is the same of each row, of such an engine.
proof fn lemma_told_once(
    w: World,
    aggs: Seq<means::Aggregate>,
    table: Table,
    part: Seq<int>,
    at: Scope,
    i: int,
    j: int,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
)
    requires
        computes_once(w.env),
    ensures
        row_told(w, aggs, table, part, at, i, read, only) == row_told(
            w,
            aggs,
            table,
            part,
            at,
            j,
            read,
            only,
        ),
{
    let a = row_told(w, aggs, table, part, at, i, read, only);
    let b = row_told(w, aggs, table, part, at, j, read, only);
    assert forall|k: int| 0 <= k < aggs.len() implies a[k] == b[k] by {
        let (x, y) = (
            row_site(at.site, i as nat, aggs[k].name),
            row_site(at.site, j as nat, aggs[k].name),
        );
        assert(forall|n: nat| #[trigger] picked(w.env, x, n) == picked(w.env, y, n));
        assert(forall|v: Value| #[trigger] (w.env.estimates)(x, v) == (w.env.estimates)(y, v));
    }
    assert(a =~= b);
}

/// [`is_beside`] with these values of the aggregates.
pub open spec fn is_beside_told(
    e: Env,
    rows: Table,
    aggs: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    members: Seq<int>,
    i: int,
    t: Tuple,
    said: Seq<Value>,
) -> bool {
    &&& t.behind == rows[i].behind
    &&& said.len() == aggs.len()
    &&& forall|k: int|
        0 <= k < aggs.len() ==> is_told(
            e,
            aggs[k],
            rows,
            counted(rows, members, only[k]),
            read[k],
            #[trigger] said[k],
        )
    &&& t.row == over(rows[i].row, Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])))
}

/// Whether an aggregate is one of a group too, and not the place of a row or another row.
pub open spec fn is_of_group(a: means::Aggregate) -> bool {
    !(a.agg is RowNumber || a.agg is Rank || a.agg is Lag || a.agg is Lead)
}

/// The frame `all`.
spec fn whole_frame() -> FrameOf {
    FrameOf { rows: (None, None), span: None }
}

/// A row of a window, whose part is the rows of a group in the order that the engine picks.
#[verifier::spinoff_prover]
proof fn lemma_beside_row(
    w: World,
    list: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
    table: Table,
    members: Seq<int>,
    part: Seq<int>,
    i: int,
    at: Scope,
    top: Scope,
) -> (t: Tuple)
    requires
        read_each(w, list, top, read, only, good),
        within(at, top),
        forall|k: int| 0 <= k < list.len() ==> is_of_group(#[trigger] list[k]),
        forall|k: int| 0 <= k < table.len() ==> good(#[trigger] table[k].row),
        are_rows(members, table.len()),
        are_rows(part, table.len()),
        forall|k: int| #[trigger] part.contains(k) <==> members.contains(k),
        0 <= i < part.len(),
    ensures
        window_row(w, aggs_of(w, list), whole_frame(), table, unplaced(part), i, at) == Ok::<
            Table,
            Stop,
        >(seq![t]),
        is_beside(w.env, table, list, read, only, members, part[i], t),
        is_beside_told(
            w.env,
            table,
            list,
            read,
            only,
            members,
            part[i],
            t,
            row_told(w, list, table, part, at, part[i], read, only),
        ),
{
    hide(is_told);
    hide(reads_as);
    hide(aggregate_as);
    reveal(opentide_semantics::meaning::aggs);
    reveal(agg);
    let by = aggs_of(w, list);
    let placed = unplaced(part);
    let here = at.part(3).part(part[i] as nat);
    let turn = at.part(1).site;
    assert(by.len() == list.len());
    assert(placed[i].row == part[i]);
    let f = |a: int|
        windowed(w.env, by[a], whole_frame(), Seq::<By>::empty(), table, placed, i, turn, here);
    assert(framed(whole_frame(), table, placed, i, here.part(0)) == Ok::<Seq<int>, Stop>(part)) by {
        assert(placed.subrange(0, placed.len() as int) =~= placed);
        assert(placed.map_values(|p: opentide_semantics::keys::Placed| p.row) =~= part);
    }
    assert(within(here.part(1), top)) by {
        assert(within(at.part(3), top));
        assert(within(here, top));
    }
    assert forall|a: int| 0 <= a < by.len() implies (#[trigger] f(a)) is Ok && by[a].agg == list[a]
        && is_told(w.env, list[a], table, counted(table, members, only[a]), read[a], f(a)->Ok_0)
        && f(a)->Ok_0 == row_told(w, list, table, part, at, part[i], read, only)[a] by {
        assert(by[a] == agg(w, list[a]));
        assert(by[a].agg == list[a]);
        assert(is_of_group(list[a]));
        assert(f(a) == aggregate(w.env, by[a], table, part, turn, here.part(1)));
        assert(reads_as(w, list[a], top, read[a], only[a], good));
        lemma_reads_below(w, list[a], top, here.part(1), read[a], only[a], good);
        lemma_aggregate_each(w, list[a], table, part, turn, here.part(1), read[a], only[a], good);
        assert(own_scope(list[a], here.part(1)).site == row_site(
            at.site,
            part[i] as nat,
            list[a].name,
        ));
        if let Some(holds) = only[a] {
            lemma_filter_once(part, |i: int| holds(table[i].row));
            lemma_filter_once(members, |i: int| holds(table[i].row));
        }
        lemma_told_turned(
            w.env,
            list[a],
            table,
            counted(table, part, only[a]),
            counted(table, members, only[a]),
            read[a],
            f(a)->Ok_0,
        );
    }
    lemma_each(by.len(), f);
    let said = each(by.len(), f)->Ok_0;
    let t = Tuple {
        row: over(table[part[i]].row, Seq::new(by.len(), |a: int| (by[a].agg.name, said[a]))),
        ..table[part[i]]
    };
    assert(Seq::new(by.len(), |a: int| (by[a].agg.name, said[a])) =~= Seq::new(
        list.len(),
        |k: int| (list[k].name, said[k]),
    )) by {
        assert forall|k: int| 0 <= k < list.len() implies by[k].agg.name == (
        #[trigger] list[k]).name by {
            assert(f(k) is Ok);
        }
    }
    assert forall|k: int| 0 <= k < list.len() implies is_told(
        w.env,
        list[k],
        table,
        counted(table, members, only[k]),
        read[k],
        #[trigger] said[k],
    ) by {
        assert(f(k) == Ok::<Value, Stop>(said[k]));
        assert(f(k) is Ok);
    }
    assert(said.len() == list.len());
    assert(said =~= row_told(w, list, table, part, at, part[i], read, only)) by {
        assert forall|k: int| 0 <= k < said.len() implies #[trigger] said[k] == row_told(
            w,
            list,
            table,
            part,
            at,
            part[i],
            read,
            only,
        )[k] by {
            assert(f(k) == Ok::<Value, Stop>(said[k]));
            assert(f(k) is Ok);
        }
    }
    assert(window_row(w, by, whole_frame(), table, placed, i, at) == Ok::<Table, Stop>(seq![t]))
        by {
        broadcast use opentide_semantics::lineage::each_same;

    }
    t
}

/// What an aggregate reads in a scope it reads in one below.
proof fn lemma_reads_below(
    w: World,
    a: means::Aggregate,
    at: Scope,
    here: Scope,
    value: Option<spec_fn(Record) -> Value>,
    only: Option<spec_fn(Record) -> bool>,
    good: spec_fn(Record) -> bool,
)
    requires
        reads_as(w, a, at, value, only, good),
        within(here, at),
    ensures
        reads_as(w, a, here, value, only, good),
{
    assert forall|there: Scope| #[trigger] within(there, here) implies within(there, at) by {}
    if is_ranked(a) {
        assert forall|there: Scope, x: Value|
            #![trigger there.element(0, "value"@, x)]
            within(there, here) && good(there.row) implies gives(
            w,
            a.order->Some_0->Set_0[0].by,
            there.element(0, "value"@, x),
            pair_in((value->Some_0)(there.row)).1,
        ) by {
            assert(within(there, at));
        }
    }
}

/// Whether a row is that of a row of one of some groups.
pub open spec fn is_of_groups(
    e: Env,
    rows: Table,
    aggs: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    groups: Seq<Group>,
    i: int,
    t: Tuple,
) -> bool {
    exists|g: int|
        0 <= g < groups.len() && (#[trigger] groups[g]).rows.contains(i) && is_beside(
            e,
            rows,
            aggs,
            read,
            only,
            groups[g].rows,
            i,
            t,
        )
}

/// What the aggregates of a `window` say of the rows of a group, as of its first row.
spec fn group_told(
    w: World,
    aggs: Seq<means::Aggregate>,
    table: Table,
    members: Seq<int>,
    at: Scope,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
) -> Seq<Value> {
    let part = in_picked_order(w.env, table, members, at.part(1));
    row_told(w, aggs, table, part, at, part[0], read, only)
}

/// Whether a row is that of a row of one of some groups, with the values that the aggregates
/// have for the group.
pub open spec fn is_of_groups_told(
    e: Env,
    rows: Table,
    aggs: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    groups: Seq<Group>,
    said: Seq<Seq<Value>>,
    i: int,
    t: Tuple,
) -> bool {
    exists|g: int|
        0 <= g < groups.len() && (#[trigger] groups[g]).rows.contains(i) && is_beside_told(
            e,
            rows,
            aggs,
            read,
            only,
            groups[g].rows,
            i,
            t,
            said[g],
        )
}

/// The rows of a group in a window.
#[verifier::spinoff_prover]
proof fn lemma_beside_group(
    w: World,
    list: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
    table: Table,
    members: Seq<int>,
    at: Scope,
    top: Scope,
) -> (out: Table)
    requires
        read_each(w, list, top, read, only, good),
        within(at, top),
        forall|k: int| 0 <= k < list.len() ==> is_of_group(#[trigger] list[k]),
        forall|k: int| 0 <= k < table.len() ==> good(#[trigger] table[k].row),
        are_rows(members, table.len()),
    ensures
        window_group(w, aggs_of(w, list), whole_frame(), None, None, table, members, at) == Ok::<
            Table,
            Stop,
        >(out),
        ({
            let part = in_picked_order(w.env, table, members, at.part(1));
            &&& part.len() == out.len()
            &&& part.no_duplicates()
            &&& forall|i: int| #[trigger] part.contains(i) <==> members.contains(i)
            &&& forall|k: int|
                0 <= k < part.len() ==> is_beside(
                    w.env,
                    table,
                    list,
                    read,
                    only,
                    members,
                    #[trigger] part[k],
                    out[k],
                )
            &&& computes_once(w.env) ==> forall|k: int|
                0 <= k < part.len() ==> is_beside_told(
                    w.env,
                    table,
                    list,
                    read,
                    only,
                    members,
                    #[trigger] part[k],
                    out[k],
                    group_told(w, list, table, members, at, read, only),
                )
        }),
{
    hide(window_row);
    hide(is_beside);
    hide(is_beside_told);
    hide(row_told);
    hide(read_each);
    hide(in_picked_order);
    let by = aggs_of(w, list);
    let part = in_picked_order(w.env, table, members, at.part(1));
    lemma_picked_rows(w.env, table, members, at.part(1));
    assert(are_rows(part, table.len())) by {
        assert forall|k: int| 0 <= k < part.len() implies 0 <= #[trigger] part[k] < table.len() by {
            assert(members.contains(part[k]));
        }
    }
    let placed = unplaced(part);
    lemma_unordered(w.env, table, members, at.part(1));
    assert(part.map_values(
        |r: int| opentide_semantics::keys::Placed { row: r, place: Seq::empty() },
    ) =~= placed);
    lemma_one_part(table, placed, at.part(2));
    let f = |i: int| window_row(w, by, whole_frame(), table, placed, i, at);
    let made = |i: int| f(i)->Ok_0[0];
    assert forall|i: int| 0 <= i < part.len() implies #[trigger] f(i) == Ok::<Table, Stop>(
        seq![made(i)],
    ) && is_beside(w.env, table, list, read, only, members, part[i], made(i)) && (computes_once(
        w.env,
    ) ==> is_beside_told(
        w.env,
        table,
        list,
        read,
        only,
        members,
        part[i],
        made(i),
        group_told(w, list, table, members, at, read, only),
    )) by {
        let t = lemma_beside_row(w, list, read, only, good, table, members, part, i, at, top);
        if computes_once(w.env) {
            lemma_told_once(w, list, table, part, at, part[i], part[0], read, only);
        }
        assert(f(i) == Ok::<Table, Stop>(seq![t]));
        assert(seq![t][0] == t);
    }
    lemma_each_row_ones(placed.len(), f, made);
    let out = Seq::new(placed.len(), made);
    let whole = |p: int|
        opentide_semantics::env::each_row(
            seq![placed][p].len(),
            |i: int| window_row(w, by, whole_frame(), table, seq![placed][p], i, at),
        );
    assert(whole(0) == Ok::<Table, Stop>(out)) by {
        assert(seq![placed][0] == placed);
        broadcast use opentide_semantics::reading::each_row_same;

        assert(whole(0) == opentide_semantics::env::each_row(placed.len(), f));
    }
    let once = |p: int| out;
    assert forall|p: int| 0 <= p < 1 implies #[trigger] whole(p) == Ok::<Table, Stop>(once(p)) by {}
    lemma_each_row_is(1, whole, once);
    assert(gathered(1, once) =~= out) by {
        reveal_with_fuel(gathered, 2);
    }
    assert(window_group(w, by, whole_frame(), None, None, table, members, at) == Ok::<Table, Stop>(
        out,
    )) by {
        broadcast use opentide_semantics::reading::each_row_same;

    }
    assert forall|k: int| 0 <= k < part.len() implies is_beside(
        w.env,
        table,
        list,
        read,
        only,
        members,
        #[trigger] part[k],
        out[k],
    ) by {
        assert(f(k) == Ok::<Table, Stop>(seq![made(k)]));
    }
    assert forall|k: int| computes_once(w.env) && 0 <= k < part.len() implies is_beside_told(
        w.env,
        table,
        list,
        read,
        only,
        members,
        #[trigger] part[k],
        out[k],
        group_told(w, list, table, members, at, read, only),
    ) by {
        assert(f(k) == Ok::<Table, Stop>(seq![made(k)]));
    }
    out
}

/// Numbers that are all those below `n`, each once, are an order of them.
proof fn lemma_all_below(of: Seq<int>, n: nat)
    requires
        of.no_duplicates(),
        forall|i: int| #[trigger] of.contains(i) <==> 0 <= i < n,
    ensures
        is_order(of, n),
{
    let all = Seq::new(n, |i: int| i);
    assert forall|i: int| #[trigger] of.contains(i) <==> all.contains(i) by {
        if 0 <= i < n {
            assert(all[i] == i);
        }
    }
    lemma_same_length(of, all);
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] of[i] < n by {
        assert(of.contains(of[i]));
    }
}

/// A `window` over the whole of each group, whose keys are read whole, a null like another:
/// it gives each row, in any order, with what the aggregates say of the rows of its group. Of
/// an engine that computes each aggregate once, that is the same for each row of a group.
#[verifier::spinoff_prover]
pub proof fn lemma_window_each(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Window { partition, order, frame, before, after, aggs, .. } && {
            &&& order == means::Choice::Set(Seq::<means::OrderKey>::empty())
            &&& frame is All && before is None && after is None
            &&& taken(w.env, partition.list) is Whole
            &&& partition.missing matches Some(missing) ==> taken(w.env, missing) is Same
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < partition.terms.len()
                    ==> #[trigger] gives(w, partition.terms[k], here, values(here.row)[k])
            &&& forall|row: Record| (#[trigger] values(row)).len() == partition.terms.len()
            &&& read_each(w, aggs, at, read, only, good)
            &&& forall|k: int| 0 <= k < aggs.len() ==> is_of_group(#[trigger] aggs[k])
        },
        table(w, *p->Window_input, at.part(0)) matches Ok(rows) && forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        table(w, *p->Window_input, at.part(0)) matches Ok(rows) && table(w, p, at) matches Ok(out)
            && out.len() == rows.len() && exists|
            groups: Seq<Group>,
            which: Seq<int>,
            said: Seq<Seq<Value>>,
        |
            #![trigger groups.len(), which.len(), said.len()]
            {
                &&& said.len() == groups.len()
                &&& computes_once(w.env) ==> forall|k: int|
                    0 <= k < rows.len() ==> is_of_groups_told(
                        w.env,
                        rows,
                        p->Window_aggs,
                        read,
                        only,
                        groups,
                        said,
                        #[trigger] which[k],
                        out[k],
                    )
                &&& is_grouped(rows, keys_by(w.env, p->Window_partition, values), groups)
                &&& is_order(which, rows.len())
                &&& forall|k: int|
                    0 <= k < rows.len() ==> is_of_groups(
                        w.env,
                        rows,
                        p->Window_aggs,
                        read,
                        only,
                        groups,
                        #[trigger] which[k],
                        out[k],
                    )
            },
{
    hide(is_beside);
    hide(is_beside_told);
    hide(group_told);
    hide(read_each);
    hide(window_group);
    hide(window_alone);
    window_is(w, p, at);
    let (keys, list) = (p->Window_partition, p->Window_aggs);
    let rows = table(w, *p->Window_input, at.part(0))->Ok_0;
    let top = at.part(9);
    let by = keyed(w, keys);
    let of = keys_by(w.env, keys, values);
    assert(within(top, at));
    assert(within(top.part(0), at));
    lemma_rows_keys(w, keys, top.part(0), rows, values, good);
    lemma_wide_keys(w.env, keys, values);
    lemma_all_grouped(by, rows, top.part(0), of);
    let found = grouped_by(by, rows, top.part(0), rows.len())->Ok_0;
    let groups = found.groups;
    let n = groups.len();
    assert(ordering(w, p->Window_order) =~= Seq::<By>::empty()) by {
        reveal(ordering);
        reveal(opentide_semantics::meaning::by);
    }
    assert(says(w, None) is None) by {
        reveal(says);
    }
    assert(frame(w, p->Window_frame) == whole_frame()) by {
        reveal(frame);
    }
    lemma_window_is(w, rows, by, whole_frame(), aggs_of(w, list), top);
    let f = |g: int|
        window_group(w, aggs_of(w, list), whole_frame(), None, None, rows, groups[g].rows, top);
    let outs = |g: int| f(g)->Ok_0;
    let whichs = |g: int| in_picked_order(w.env, rows, groups[g].rows, top.part(1));
    let said = Seq::new(n, |g: int| group_told(w, list, rows, groups[g].rows, top, read, only));
    let pair = |i: int, t: Tuple|
        is_of_groups(w.env, rows, list, read, only, groups, i, t) && (computes_once(w.env)
            ==> is_of_groups_told(w.env, rows, list, read, only, groups, said, i, t));
    assert forall|g: int| 0 <= g < n implies #[trigger] f(g) == Ok::<Table, Stop>(outs(g)) && {
        &&& whichs(g).len() == outs(g).len()
        &&& whichs(g).no_duplicates()
        &&& forall|i: int| #[trigger] whichs(g).contains(i) <==> groups[g].rows.contains(i)
        &&& forall|k: int|
            0 <= k < whichs(g).len() ==> pair(#[trigger] whichs(g)[k], #[trigger] outs(g)[k])
    } by {
        lemma_members(rows, of, groups, g);
        let out = lemma_beside_group(w, list, read, only, good, rows, groups[g].rows, top, at);
        assert forall|k: int| 0 <= k < whichs(g).len() implies pair(
            #[trigger] whichs(g)[k],
            #[trigger] outs(g)[k],
        ) by {
            assert(whichs(g).contains(whichs(g)[k]));
            assert(groups[g].rows.contains(whichs(g)[k]));
            assert(said[g] == group_told(w, list, rows, groups[g].rows, top, read, only));
        }
    }
    lemma_each_row_is(n, f, outs);
    assert(window_alone(aggs_of(w, list), rows, found.alone) =~= Seq::empty()) by {
        reveal(window_alone);
    }
    let (out, which) = (gathered(n, outs), gathered(n, whichs));
    assert(Seq::<Tuple>::empty() + out =~= out);
    assert(table(w, p, at) == Ok::<Table, Stop>(out)) by {
        broadcast use opentide_semantics::reading::each_row_same;

    }
    assert forall|row: Record| #[trigger] of(row) == seq![ones(values(row))] by {
        lemma_whole_ways(ListKey::Whole, values(row));
        lemma_one_key(ones(values(row)));
    }
    assert forall|g: int| 0 <= g < n implies (#[trigger] whichs(g)).no_duplicates() && whichs(
        g,
    ).len() == outs(g).len() by {
        assert(f(g) is Ok);
    }
    assert forall|g: int, h: int, x: int|
        0 <= g < n && 0 <= h < n && #[trigger] whichs(g).contains(x) && #[trigger] whichs(
            h,
        ).contains(x) implies g == h by {
        assert(f(g) is Ok && f(h) is Ok);
        assert(groups[g].rows.contains(x) && groups[h].rows.contains(x));
        assert(has_key(of(rows[x].row), groups[g].values));
        assert(has_key(of(rows[x].row), groups[h].values));
        assert(as_keys(groups[g].values) == as_keys(groups[h].values));
    }
    lemma_gathered_once(n, whichs);
    assert forall|g: int, k: int| 0 <= g < n && 0 <= k < whichs(g).len() implies pair(
        #[trigger] whichs(g)[k],
        #[trigger] outs(g)[k],
    ) by {
        assert(f(g) is Ok);
    }
    lemma_gathered_pairs(n, whichs, outs, pair);
    assert forall|i: int| #[trigger] which.contains(i) <==> 0 <= i < rows.len() by {
        if which.contains(i) {
            let g = choose|g: int| 0 <= g < n && #[trigger] whichs(g).contains(i);
            assert(f(g) is Ok);
            assert(groups[g].rows.contains(i));
        }
        if 0 <= i < rows.len() {
            let key = of(rows[i].row)[0];
            assert(in_a_group(groups, key));
            let g = choose|g: int|
                0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(key);
            assert(has_key(of(rows[i].row), groups[g].values));
            assert(groups[g].rows.contains(i));
            assert(f(g) is Ok);
            assert(whichs(g).contains(i));
        }
    }
    lemma_all_below(which, rows.len());
    assert(groups.len() >= 0 && which.len() == rows.len() && said.len() == n);
    assert forall|k: int| computes_once(w.env) && 0 <= k < rows.len() implies is_of_groups_told(
        w.env,
        rows,
        list,
        read,
        only,
        groups,
        said,
        #[trigger] which[k],
        out[k],
    ) by {
        assert(pair(which[k], out[k]));
    }
    assert forall|k: int| 0 <= k < rows.len() implies is_of_groups(
        w.env,
        rows,
        list,
        read,
        only,
        groups,
        #[trigger] which[k],
        out[k],
    ) by {
        assert(pair(which[k], out[k]));
    }
}

} // verus!

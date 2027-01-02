//! What the nodes give that put rows of their inputs together: a `keep` that takes
//! the first rows of each group in an order, and a `sequence`.
//!
//! What is proved: a `keep` with a `per` and an order gives, of the rows of each
//! key, the first `n` as the order has them; a `sequence` that picks every match
//! gives a row for each way to take one row of each step that shares the key, is
//! within the span, stands in the order of the steps where that is asked, and meets
//! each step's `where`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Crumb, Env, Site, Table, behind, both, is_order, picked, shuffled, taken_if,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{ending, keep_is, sequence_is};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::extreme;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    By, Group, Groups, KeyedBy, Placed, Reads, RowKey, as_keys, choices, different_keys, distance,
    grouped_by, in_picked_order, keys_of, lacks, ordered, past, place_of, places, product,
    row_keys, those,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{keyed, missing_key, ordering, sequence_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::prefixed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{
    Entry, Found, Search, SequenceOf, Shared, Slot, StepOf, Who, allowed, before, beside, cut_off,
    end_of, entries, every, extends, fits, has_settled, near, none_forbidden, once_each, output,
    rows_of, slots, stands as stands_of, who,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Record, key, numbers as ranked, one, over, turned, with};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Edge, Edges, MissingKey, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::groups::{
    are_rows, is_grouped, is_some_of, keys_by, lemma_all_grouped, lemma_members, lemma_order_has,
    lemma_picked_rows, lemma_rows_keys, lemma_same_rows, lemma_wide_keys,
};
#[cfg(verus_keep_ghost)]
use super::rows::{
    by_places, directions, is_sorted, lemma_placed_sorted, lemma_places_order, lemma_places_stand,
    lemma_read_values, lemma_sorted_order, stands, within,
};
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

// ---- The first of each group, in an order
/// The first `n` of some, or all there are.
pub open spec fn upto(of: Seq<int>, n: nat) -> Seq<int> {
    if n < of.len() {
        of.take(n as int)
    } else {
        of
    }
}

/// Whether this is the first `n` rows of each group, in an order. The rows of a
/// table by key are `groups`; `turns` has all rows of each group, each once, as the
/// order has them, rows that tie either way; and what is given is the first `n` of
/// each, one group after the other.
pub open spec fn is_first_of_each(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    n: nat,
    out: Table,
) -> bool {
    exists|groups: Seq<Group>, turns: Seq<Seq<int>>|
        #![trigger groups.len(), turns.len()]
        {
            &&& is_grouped(rows, keys, groups)
            &&& turns.len() == groups.len()
            &&& forall|g: int|
                0 <= g < groups.len() ==> is_some_of(
                    #[trigger] turns[g],
                    groups[g].rows,
                    groups[g].rows.len(),
                ) && is_sorted(rows, turns[g], by, values)
            &&& out == those(rows, Seq::new(groups.len(), |g: int| upto(turns[g], n)).flatten())
        }
}

/// "The first n rows of each `per` group in `order`": a `keep` that lets no tie stay
/// gives, of the rows of each key, the first `n` as the order has them, the engine
/// picking between those that tie. `keys` says what the terms of `per` give on a row,
/// `values` what those of the order do, each on the rows of which `good` holds.
pub proof fn lemma_keep_first_of_each_on(
    w: World,
    p: means::Plan,
    at: Scope,
    keys: spec_fn(Record) -> Seq<Value>,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Keep { per, order, ties, past, .. } && {
            &&& ties == means::Choice::Set(KeepTies::Pick)
            &&& past == means::Choice::Set(PastKeep::Cut)
            &&& order is Set
            &&& !(taken(w.env, per.list) is Every)
            &&& per.missing matches Some(missing) ==> !(taken(w.env, missing) is Alone)
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < per.terms.len() ==> #[trigger] gives(
                    w,
                    per.terms[k],
                    here,
                    keys(here.row)[k],
                )
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < order->Set_0.len()
                    ==> #[trigger] gives(w, order->Set_0[k].by, here, values(here.row)[k])
            &&& forall|row: Record| (#[trigger] keys(row)).len() == per.terms.len()
            &&& forall|row: Record| (#[trigger] values(row)).len() == order->Set_0.len()
        },
        table(w, *p->Keep_input, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Keep { input, n, per, order, .. } && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && is_first_of_each(
                rows,
                keys_by(w.env, per, keys),
                directions(w.env, order->Set_0),
                values,
                taken(w.env, n),
                out,
            ),
        },
{
    keep_is(w, p, at);
    if let means::Plan::Keep { input, n, per, order, ties, past } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let top = at.part(9);
            let by = keyed(w, per);
            let of = order->Set_0;
            let sorts = ordering(w, order);
            assert(sorts =~= opentide_semantics::meaning::by(w, of)) by {
                reveal(opentide_semantics::meaning::ordering);
                reveal(opentide_semantics::meaning::by);
            }
            let keys_of_row = keys_by(w.env, per, keys);
            assert(within(top.part(0), at));
            lemma_rows_keys(w, per, top.part(0), rows, keys, good);
            lemma_wide_keys(w.env, per, keys);
            lemma_all_grouped(by, rows, top.part(0), keys_of_row);
            let found = grouped_by(by, rows, top.part(0), rows.len())->Ok_0;
            let groups = found.groups;
            let here = top.part(1);
            let number = taken(w.env, n);
            let step = keep_step(w.env, rows, number, sorts, here, groups);
            let turns = turns_of(w.env, rows, sorts, here, groups);
            assert(within(here, at));
            lemma_keep_turns(w, of, rows, number, at, here, values, good, keys_of_row, groups);
            let lists = Seq::new(groups.len(), |g: int| upto(turns[g], number));
            lemma_node_parts(w.env, rows, number, by, sorts, top, found, step);
            let out = those(rows, lists.flatten());
            assert(those(rows, found.alone) =~= Seq::<Tuple>::empty());
            assert(Seq::<Tuple>::empty() + out =~= out);
            assert(table(w, p, at) == Ok::<Table, Stop>(out));
            assert(groups.len() == turns.len());
        }
    }
}

/// All rows of each group in the order.
spec fn turns_of(e: Env, rows: Table, order: Seq<By>, at: Scope, groups: Seq<Group>) -> Seq<
    Seq<int>,
> {
    Seq::new(groups.len(), |g: int| numbers_of(ordered(e, order, rows, groups[g].rows, at)->Ok_0))
}

/// What is taken of each group, one group after the other: the first `n` of all its
/// rows in the order.
proof fn lemma_keep_turns(
    w: World,
    of: Seq<means::OrderKey>,
    rows: Table,
    n: nat,
    at: Scope,
    here: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
)
    requires
        within(here, at),
        is_grouped(rows, keys, groups),
        forall|one: Scope, k: int|
            within(one, at) && good(one.row) && 0 <= k < of.len() ==> #[trigger] gives(
                w,
                of[k].by,
                one,
                values(one.row)[k],
            ),
        forall|row: Record| #[trigger] values(row).len() == of.len(),
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        ({
            let order = opentide_semantics::meaning::by(w, of);
            let turns = turns_of(w.env, rows, order, here, groups);
            &&& forall|g: int|
                0 <= g < groups.len() ==> is_some_of(
                    #[trigger] turns[g],
                    groups[g].rows,
                    groups[g].rows.len(),
                ) && is_sorted(rows, turns[g], directions(w.env, of), values)
            &&& each_row(groups.len(), keep_step(w.env, rows, n, order, here, groups)) matches Ok(
                all,
            ) && numbers_of(all) == Seq::new(groups.len(), |g: int| upto(turns[g], n)).flatten()
        }),
{
    let order = opentide_semantics::meaning::by(w, of);
    let step = keep_step(w.env, rows, n, order, here, groups);
    let turns = turns_of(w.env, rows, order, here, groups);
    let lists = Seq::new(groups.len(), |g: int| upto(turns[g], n));
    let placed = Seq::new(
        groups.len(),
        |g: int| first_placed(ordered(w.env, order, rows, groups[g].rows, here)->Ok_0, n),
    );
    assert forall|g: int| 0 <= g < groups.len() implies is_some_of(
        #[trigger] turns[g],
        groups[g].rows,
        groups[g].rows.len(),
    ) && is_sorted(rows, turns[g], directions(w.env, of), values) && step(g) == Ok::<
        Seq<Placed>,
        Stop,
    >(placed[g]) && numbers_of(placed[g]) == lists[g] by {
        lemma_members(rows, keys, groups, g);
        lemma_group_turn(w, of, rows, groups[g].rows, at, here, values, good);
        let all = ordered(w.env, order, rows, groups[g].rows, here)->Ok_0;
        assert(numbers_of(first_placed(all, n)) =~= upto(numbers_of(all), n));
    }
    assert forall|g: int| 0 <= g < placed.len() implies #[trigger] step(g) == Ok::<
        Seq<Placed>,
        Stop,
    >(placed[g]) by {
        assert(turns[g] == turns[g]);
    }
    assert forall|g: int| 0 <= g < placed.len() implies numbers_of(#[trigger] placed[g])
        == lists[g] by {
        assert(turns[g] == turns[g]);
    }
    lemma_each_list(step, placed, lists, groups.len());
    assert(placed.take(groups.len() as int) =~= placed);
    assert(lists.take(groups.len() as int) =~= lists);
}

/// The numbers of some placed rows.
spec fn numbers_of(of: Seq<Placed>) -> Seq<int> {
    of.map_values(|p: Placed| p.row)
}

/// The first `n` placed rows, or all there are.
spec fn first_placed(of: Seq<Placed>, n: nat) -> Seq<Placed> {
    if of.len() <= n {
        of
    } else {
        of.take(n as int)
    }
}

/// What a `keep` that cuts takes of its `g`th group.
spec fn keep_step(
    e: Env,
    rows: Table,
    n: nat,
    order: Seq<By>,
    at: Scope,
    groups: Seq<Group>,
) -> spec_fn(int) -> Fate<Seq<Placed>> {
    |g: int|
        match ordered(e, order, rows, groups[g].rows, at) {
            Err(stop) => Err(stop),
            Ok(turn) => if turn.len() <= n {
                Ok(turn)
            } else {
                Ok(turn.take(n as int))
            },
        }
}

/// The rows of a group in an order: each of them once, none after a later one.
proof fn lemma_group_turn(
    w: World,
    of: Seq<means::OrderKey>,
    rows: Table,
    members: Seq<int>,
    at: Scope,
    here: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        within(here, at),
        are_rows(members, rows.len()),
        forall|one: Scope, k: int|
            within(one, at) && good(one.row) && 0 <= k < of.len() ==> #[trigger] gives(
                w,
                of[k].by,
                one,
                values(one.row)[k],
            ),
        forall|row: Record| #[trigger] values(row).len() == of.len(),
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        ordered(w.env, opentide_semantics::meaning::by(w, of), rows, members, here) matches Ok(out)
            && is_some_of(numbers_of(out), members, members.len()) && is_sorted(
            rows,
            numbers_of(out),
            directions(w.env, of),
            values,
        ),
{
    let order = opentide_semantics::meaning::by(w, of);
    let turn = in_picked_order(w.env, rows, members, here);
    lemma_picked_rows(w.env, rows, members, here);
    let len = turn.len();
    let place = |k: int|
        match place_of(order, here.on(turn[k] as nat, rows[turn[k]].row)) {
            Ok(place) => Ok(seq![Placed { row: turn[k], place }]),
            Err(stop) => Err(stop),
        };
    let read = Seq::new(
        len,
        |k: int| Placed { row: turn[k], place: as_keys(values(rows[turn[k]].row)) },
    );
    assert forall|k: int| 0 <= k < len implies 0 <= #[trigger] turn[k] < rows.len() by {
        assert(members.contains(turn[k]));
        let j = choose|j: int| 0 <= j < members.len() && members[j] == turn[k];
        assert(0 <= members[j] < rows.len());
    }
    assert forall|k: int| 0 <= k < len implies #[trigger] place(k) == Ok::<Seq<Placed>, Stop>(
        seq![read[k]],
    ) by {
        let row = rows[turn[k]].row;
        assert(good(row));
        let there = here.on(turn[k] as nat, row);
        let terms = order.map_values(|b: By| b.term);
        reveal(opentide_semantics::meaning::by);
        assert(values(row).len() == of.len());
        assert forall|j: int| 0 <= j < terms.len() implies #[trigger] (terms[j])(
            there.part(j as nat),
        ) == Ok::<Value, Stop>(values(row)[j]) by {
            let one = there.part(j as nat);
            assert(within(one, at));
            assert(gives(w, of[j].by, one, values(one.row)[j]));
            reveal(gives);
            assert(alike(one, one));
        }
        lemma_read_values(terms, there, values(row));
        assert(place_of(order, there) == Ok::<Seq<Key>, Stop>(as_keys(values(row))));
    }
    super::lemma_each_one(len, place, read);
    assert(read.take(len as int) =~= read);
    assert(each_row(len, place) == Ok::<Seq<Placed>, Stop>(read));
    let cmp = by_places(order);
    assert((|a: Placed, b: Placed| places(order, a.place, b.place, order.len())) =~= cmp);
    assert(ordered(w.env, order, rows, members, here) == Ok::<Seq<Placed>, Stop>(
        sorted(read, cmp),
    ));
    assert forall|a: Placed, b: Placed| #[trigger] cmp(b, a) == turned(cmp(a, b)) by {
        lemma_places_order(order, a.place, b.place, a.place, order.len());
    }
    assert forall|a: Placed, b: Placed, c: Placed|
        !(#[trigger] cmp(a, b) is After) && !(#[trigger] cmp(b, c) is After) implies !(cmp(
        a,
        c,
    ) is After) by {
        lemma_places_order(order, a.place, b.place, c.place, order.len());
    }
    let row = |p: Placed| p.row;
    assert forall|i: int, j: int| 0 <= i < j < read.len() implies row(#[trigger] read[i]) != row(
        #[trigger] read[j],
    ) by {
        assert(turn[i] != turn[j]);
    }
    lemma_sorted_order(read, cmp, row);
    let out = sorted(read, cmp);
    let found = numbers_of(out);
    assert forall|i: int| 0 <= i < len implies members.contains(#[trigger] found[i]) && out[i].place
        == as_keys(values(rows[found[i]].row)) by {
        assert(read.contains(out[i]));
        let m = choose|m: int| 0 <= m < read.len() && read[m] == out[i];
        assert(members.contains(turn[m]));
    }
    assert forall|i: int, j: int| 0 <= i < j < len implies #[trigger] found[i]
        != #[trigger] found[j] by {
        assert(row(out[i]) != row(out[j]));
    }
    lemma_placed_sorted(w, of, rows, values, out, found);
}

/// Where each number below `n` gives a list, the rows are those of the lists, one
/// after the other, and so are their numbers.
proof fn lemma_each_list(
    f: spec_fn(int) -> Fate<Seq<Placed>>,
    of: Seq<Seq<Placed>>,
    numbers: Seq<Seq<int>>,
    n: nat,
)
    requires
        n <= of.len(),
        of.len() == numbers.len(),
        forall|g: int| 0 <= g < of.len() ==> #[trigger] f(g) == Ok::<Seq<Placed>, Stop>(of[g]),
        forall|g: int| 0 <= g < of.len() ==> numbers_of(#[trigger] of[g]) == numbers[g],
    ensures
        each_row(n, f) == Ok::<Seq<Placed>, Stop>(of.take(n as int).flatten()),
        numbers_of(of.take(n as int).flatten()) == numbers.take(n as int).flatten(),
    decreases n,
{
    if n == 0 {
        assert(of.take(0) =~= Seq::<Seq<Placed>>::empty());
        assert(numbers.take(0) =~= Seq::<Seq<int>>::empty());
        assert(numbers_of(Seq::<Placed>::empty()) =~= Seq::<int>::empty());
    } else {
        let g = n - 1;
        lemma_each_list(f, of, numbers, g as nat);
        assert(f(g) == Ok::<Seq<Placed>, Stop>(of[g]));
        of.take(g).lemma_flatten_push(of[g]);
        numbers.take(g).lemma_flatten_push(numbers[g]);
        assert(of.take(n as int) =~= of.take(g).push(of[g]));
        assert(numbers.take(n as int) =~= numbers.take(g).push(numbers[g]));
        let before = of.take(g).flatten();
        assert(numbers_of(before + of[g]) =~= numbers_of(before) + numbers_of(of[g]));
    }
}

/// The node takes its groups one by one.
proof fn lemma_node_parts(
    e: Env,
    rows: Table,
    n: nat,
    by: KeyedBy,
    order: Seq<By>,
    at: Scope,
    found: Groups,
    f: spec_fn(int) -> Fate<Seq<Placed>>,
)
    requires
        grouped_by(by, rows, at.part(0), rows.len()) == Ok::<Groups, Stop>(found),
        forall|g: int|
            0 <= g < found.groups.len() ==> #[trigger] f(g) == (match ordered(
                e,
                order,
                rows,
                found.groups[g].rows,
                at.part(1),
            ) {
                Err(stop) => Err(stop),
                Ok(turn) => if turn.len() <= n {
                    Ok(turn)
                } else {
                    Ok(turn.take(n as int))
                },
            }),
        each_row(found.groups.len(), f) is Ok,
    ensures
        nodes::keep(e, rows, n, by, order, KeepTies::Pick, PastKeep::Cut, at) == Ok::<Table, Stop>(
            those(rows, found.alone) + those(
                rows,
                each_row(found.groups.len(), f)->Ok_0.map_values(|p: Placed| p.row),
            ),
        ),
{
    hide(grouped_by);
    hide(ordered);
    reveal(nodes::keep);
    broadcast use lemma_same_rows;

}

// ---- Sequences
/// What a `sequence` asks of the rows of its steps, its options taken.
pub ghost struct Asked {
    /// The table of each step.
    pub inputs: Seq<Table>,
    /// What a key with no value does.
    pub missing: MissingKey,
    /// What the key terms of the `i`th step give on a row.
    pub keys: spec_fn(int, Record) -> Seq<Value>,
    /// What the terms of `order` give on a row of the `i`th step, the first its time.
    pub values: spec_fn(int, Record) -> Seq<Value>,
    /// Whether the rows of a match come in the order of the steps.
    pub in_order: bool,
    /// The longest time between two rows of a match, where there is one.
    pub within: Option<Value>,
    /// What a time equal to it does.
    pub edge: Option<Edge>,
    /// Whether the `where` of the `i`th step is true of a match's rows up to its own.
    pub meets: spec_fn(int, Seq<Record>) -> bool,
    /// Where a row stands in the one order of rows that the engine picks.
    pub turn: spec_fn(Who) -> int,
    /// The terms of the node's `order` as the world takes them: what `values` gives is
    /// their values on a row.
    pub order: Seq<By>,
}

/// How a row of the `i`th step stands to one of the `j`th: by their places in the
/// order, and, where those are tied, by the one order of rows that the engine picks.
pub open spec fn stands_in(q: Asked, i: int, a: Tuple, j: int, b: Tuple) -> Order {
    match places(
        q.order,
        as_keys((q.values)(i, a.row)),
        as_keys((q.values)(j, b.row)),
        q.order.len(),
    ) {
        Order::Tied => ranked((q.turn)(who(a)), (q.turn)(who(b))),
        apart => apart,
    }
}

/// Whether a row of the `i`th step comes before one of the `j`th, as `in_order` asks.
pub open spec fn ahead(q: Asked, i: int, a: Tuple, j: int, b: Tuple) -> bool {
    stands_in(q, i, a, j, b) is Before
}

/// Whether a row with these key values is read: one with a key that has no value is
/// not, where `missing` says that such a row goes.
pub open spec fn is_read(missing: MissingKey, keys: Seq<Value>) -> bool {
    missing is Drop ==> !lacks(keys.map_values(|v: Value| one(v)))
}

/// Whether two times are as near as `within` asks.
pub open spec fn close(a: Value, b: Value, within: Option<Value>, edge: Option<Edge>) -> bool {
    !opentide_semantics::nodes::far(a, b, within, edge)
}

/// The rows with these numbers: the `i`th of the `i`th step's table.
pub open spec fn rows_at(q: Asked, c: Seq<int>) -> Seq<Tuple> {
    Seq::new(c.len(), |i: int| q.inputs[i][c[i]])
}

/// The columns of each of some rows.
pub open spec fn records(rows: Seq<Tuple>) -> Seq<Record> {
    rows.map_values(|t: Tuple| t.row)
}

/// The time of the row of the `i`th step.
pub open spec fn time_at(q: Asked, i: int, t: Tuple) -> Value {
    one((q.values)(i, t.row)[0])
}

/// Whether the rows with these numbers, of the first `c.len()` steps, are so far a
/// match: each is read; any two have one key, are not the same row, and are as near
/// as `within` asks; with `in_order` each stands after the one of the step before;
/// and each step's `where` is true.
pub open spec fn is_match(q: Asked, c: Seq<int>) -> bool {
    let rows = rows_at(q, c);
    &&& forall|i: int|
        0 <= i < c.len() ==> is_read(q.missing, (q.keys)(i, (#[trigger] rows[i]).row))
    &&& forall|i: int, j: int|
        0 <= i < j < c.len() ==> {
            &&& as_keys((q.keys)(i, (#[trigger] rows[i]).row)) == as_keys(
                (q.keys)(j, (#[trigger] rows[j]).row),
            )
            &&& who(rows[i]) != who(rows[j])
            &&& close(time_at(q, i, rows[i]), time_at(q, j, rows[j]), q.within, q.edge)
        }
    &&& q.in_order ==> forall|i: int|
        0 < i < c.len() ==> ahead(q, i - 1, rows[i - 1], i, #[trigger] rows[i])
    &&& forall|i: int| 0 <= i < c.len() ==> #[trigger] (q.meets)(i, records(rows.take(i + 1)))
}

/// Every way to go on from `c` to one row number of each table, in the order of the
/// numbers.
pub open spec fn every_choice_after(sizes: Seq<nat>, c: Seq<int>) -> Seq<Seq<int>>
    decreases sizes.len() - c.len(), 1nat, 0nat,
{
    if c.len() >= sizes.len() {
        seq![c]
    } else {
        choices_below(sizes, c, sizes[c.len() as int])
    }
}

/// Those of them whose next number is below `n`.
pub open spec fn choices_below(sizes: Seq<nat>, c: Seq<int>, n: nat) -> Seq<Seq<int>>
    decreases sizes.len() - c.len(), 0nat, n,
{
    if n == 0 || c.len() >= sizes.len() {
        Seq::empty()
    } else {
        choices_below(sizes, c, (n - 1) as nat) + every_choice_after(sizes, c.push(n - 1))
    }
}

/// Every way to take one row number of each table: see [`lemma_every_choice`].
pub open spec fn every_choice(sizes: Seq<nat>) -> Seq<Seq<int>> {
    every_choice_after(sizes, Seq::empty())
}

/// How many rows each table has.
pub open spec fn sizes_of(tables: Seq<Table>) -> Seq<nat> {
    tables.map_values(|t: Table| t.len())
}

/// The columns of the rows of a match, each step's under its name.
pub open spec fn under_names(names: Seq<Text>, rows: Seq<Tuple>) -> Record
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else {
        over(under_names(names, rows.drop_last()), prefixed(names[rows.len() - 1], rows.last().row))
    }
}

/// Which of the first `n` rows of a match is the first in the order, or the last: "the
/// first and the last row are those in `order`, also when `in_order` is false".
pub open spec fn end_at(q: Asked, c: Seq<int>, latest: bool, n: nat) -> int
    decreases n,
{
    if n <= 1 {
        0
    } else {
        let best = end_at(q, c, latest, (n - 1) as nat);
        let rows = rows_at(q, c);
        let stands = stands_in(q, n - 1, rows[n - 1], best, rows[best]);
        if (latest && stands is After) || (!latest && stands is Before) {
            n - 1
        } else {
            best
        }
    }
}

/// The row of a match: `name.column` for each step, `first` and `last` the times of the
/// first and the last of its rows in the order, and behind it the events behind its rows.
pub open spec fn match_row(names: Seq<Text>, q: Asked, c: Seq<int>) -> Tuple {
    let rows = rows_at(q, c);
    let first = end_at(q, c, false, c.len());
    let last = end_at(q, c, true, c.len());
    Tuple {
        row: with(
            with(under_names(names, rows), "first"@, time_at(q, first, rows[first])),
            "last"@,
            time_at(q, last, rows[last]),
        ),
        behind: behind(rows),
    }
}

/// Whether the `r`th row of the `i`th step is one that the sequence reads.
pub open spec fn read_row(q: Asked, i: int, r: int) -> bool {
    &&& 0 <= i < q.inputs.len()
    &&& 0 <= r < q.inputs[i].len()
    &&& is_read(q.missing, (q.keys)(i, q.inputs[i][r].row))
}

/// Whether rows that are the same row have the same values of `order`, whichever
/// step reads them.
pub open spec fn one_place_each(q: Asked) -> bool {
    forall|i: int, a: int, j: int, b: int|
        #![trigger q.inputs[i][a], q.inputs[j][b]]
        read_row(q, i, a) && read_row(q, j, b) && who(q.inputs[i][a]) == who(q.inputs[j][b])
            ==> as_keys((q.values)(i, q.inputs[i][a].row)) == as_keys(
            (q.values)(j, q.inputs[j][b].row),
        )
}

/// Whether `turn` is an order that the engine may pick: it tells different rows
/// apart, and where each row has one place it puts no row before one that the
/// `order` of the node puts first.
pub open spec fn is_engine_order(q: Asked, by: Seq<(Dir, Place)>) -> bool {
    &&& forall|i: int, a: int, j: int, b: int|
        #![trigger q.inputs[i][a], q.inputs[j][b]]
        read_row(q, i, a) && read_row(q, j, b) && (q.turn)(who(q.inputs[i][a])) == (q.turn)(
            who(q.inputs[j][b]),
        ) ==> who(q.inputs[i][a]) == who(q.inputs[j][b])
    &&& one_place_each(q) ==> forall|i: int, a: int, j: int, b: int|
        #![trigger q.inputs[i][a], q.inputs[j][b]]
        read_row(q, i, a) && read_row(q, j, b) && stands(
            by,
            as_keys((q.values)(i, q.inputs[i][a].row)),
            as_keys((q.values)(j, q.inputs[j][b].row)),
            by.len(),
        ) is Before ==> (q.turn)(who(q.inputs[i][a])) < (q.turn)(who(q.inputs[j][b]))
}

/// The tables of the steps, each read in its own place; or why one has none.
pub open spec fn inputs_of(w: World, of: Seq<means::Step>, at: Scope) -> Fate<Seq<Table>> {
    each(of.len(), |i: int| table(w, *of[i].input, at.part(0).part(i as nat)))
}

/// The sides that a step's `where` reads by name: the rows of the steps before it.
pub open spec fn sides(base: Map<Text, Record>, names: Seq<Text>, rows: Seq<Record>) -> Map<
    Text,
    Record,
>
    decreases rows.len(),
{
    if rows.len() == 0 {
        base
    } else {
        sides(base, names, rows.drop_last()).insert(names[rows.len() - 1], rows.last())
    }
}

/// The names of the steps.
pub open spec fn step_names(of: Seq<means::Step>) -> Seq<Text> {
    of.map_values(|s: means::Step| s.name)
}

/// The options of a `sequence` as a world takes them, over what a proof says of its
/// steps' tables, terms and predicates, and an order of rows.
pub open spec fn asked(
    w: World,
    p: means::Plan,
    inputs: Seq<Table>,
    keys: spec_fn(int, Record) -> Seq<Value>,
    values: spec_fn(int, Record) -> Seq<Value>,
    meets: spec_fn(int, Seq<Record>) -> bool,
    turn: spec_fn(Who) -> int,
) -> Asked {
    match p {
        means::Plan::Sequence { in_order, within, edge, missing, .. } => Asked {
            inputs,
            missing: match missing {
                Some(missing) => taken(w.env, missing),
                None => MissingKey::Same,
            },
            keys,
            values,
            in_order: taken(w.env, in_order),
            within: match within {
                Some(within) => Some(Value::Duration(taken(w.env, within))),
                None => None,
            },
            edge: taken_if(w.env, edge),
            meets,
            turn,
            order: if p->Sequence_order is Set {
                opentide_semantics::meaning::by(w, p->Sequence_order->Set_0)
            } else {
                Seq::empty()
            },
        },
        _ => arbitrary(),
    }
}

/// "One row per occurrence", every one: one row of each step, sharing the key values,
/// within the span, in the order of the steps unless `in_order` is false, and as each
/// step's `where` asks ([`is_match`]). `keys` and `values` say what the key terms of a
/// step and the terms of `order` give on its rows, and `meets` whether its `where` is
/// true; each on rows of which `good` holds. Ties are broken by an order of the rows
/// that the engine picks.
pub proof fn lemma_sequence_every_on(
    w: World,
    p: means::Plan,
    at: Scope,
    keys: spec_fn(int, Record) -> Seq<Value>,
    values: spec_fn(int, Record) -> Seq<Value>,
    meets: spec_fn(int, Seq<Record>) -> bool,
    good: spec_fn(int, Record) -> bool,
)
    requires
        p matches means::Plan::Sequence {
            steps,
            order,
            reuse,
            ties,
            until,
            settled,
            pick,
            missing,
            list,
            ..
        } && {
            &&& steps.len() > 0
            &&& order is Set && order->Set_0.len() > 0
            &&& !taken(w.env, reuse)
            &&& taken(w.env, ties) is Pick
            &&& until is None
            &&& taken_if(w.env, settled) != Some(true)
            &&& taken(w.env, pick) is Every
            &&& missing matches Some(missing) ==> !(taken(w.env, missing) is Alone)
            &&& taken(w.env, list) is Whole
            &&& forall|i: int|
                0 <= i < steps.len() ==> {
                    &&& !(#[trigger] steps[i]).forbid
                    &&& steps[i].times == means::Choice::Set(1nat)
                    &&& steps[i].within is None
                }
            &&& forall|i: int, here: Scope, k: int|
                0 <= i < steps.len() && within(here, at) && good(i, here.row) && 0 <= k
                    < steps[i].by.len() ==> #[trigger] gives(
                    w,
                    steps[i].by[k],
                    here,
                    keys(i, here.row)[k],
                )
            &&& forall|i: int, here: Scope, k: int|
                0 <= i < steps.len() && within(here, at) && good(i, here.row) && 0 <= k
                    < order->Set_0.len() ==> #[trigger] gives(
                    w,
                    order->Set_0[k].by,
                    here,
                    values(i, here.row)[k],
                )
            &&& forall|i: int, row: Record|
                0 <= i < steps.len() ==> (#[trigger] keys(i, row)).len() == steps[i].by.len()
            &&& forall|i: int, row: Record|
                0 <= i < steps.len() ==> (#[trigger] values(i, row)).len() == order->Set_0.len()
            &&& forall|i: int, here: Scope, rows: Seq<Record>|
                0 <= i < steps.len() && rows.len() == i + 1 && (forall|k: int|
                    0 <= k <= i ==> good(k, #[trigger] rows[k])) && here.row == rows[i] && here.of
                    == sides(at.of, step_names(steps), rows.take(i)) && here.params == at.params
                    && here.elements == at.elements && steps[i].condition is Some
                    ==> #[trigger] tells(w, steps[i].condition->Some_0, here, meets(i, rows))
            &&& forall|i: int, rows: Seq<Record>|
                0 <= i < steps.len() && (#[trigger] steps[i]).condition is None
                    ==> #[trigger] meets(i, rows)
        },
        inputs_of(w, p->Sequence_steps, at) matches Ok(inputs) ==> forall|i: int, r: int|
            0 <= i < inputs.len() && 0 <= r < inputs[i].len() ==> good(
                i,
                (#[trigger] inputs[i][r]).row,
            ),
    ensures
        p matches means::Plan::Sequence { steps, order, .. } && match inputs_of(w, steps, at) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(inputs) => exists|turn: spec_fn(Who) -> int|
                {
                    let q = #[trigger] asked(w, p, inputs, keys, values, meets, turn);
                    &&& is_engine_order(q, directions(w.env, order->Set_0))
                    &&& table(w, p, at) == Ok::<Table, Stop>(
                        every_choice(sizes_of(inputs)).filter(
                            |c: Seq<int>| is_match(q, c),
                        ).map_values(|c: Seq<int>| match_row(step_names(steps), q, c)),
                    )
                },
        },
{
    sequence_is(w, p, at);
    let of = p->Sequence_steps;
    let order = p->Sequence_order->Set_0;
    let top = at.part(9);
    let lack = missing_key(w, p->Sequence_missing);
    lemma_step_tables(w, of, at);
    assert(ending(w, p->Sequence_until, at.part(1)) == Ok::<
        Option<(Table, Seq<Reads>, Edges)>,
        Stop,
    >(None));
    if let Ok(inputs) = inputs_of(w, of, at) {
        let found = opentide_semantics::meaning::steps(w, of, at.part(0))->Ok_0;
        let by_order = ordering(w, p->Sequence_order);
        let seq = sequence_of(w.env, p, found, by_order, None, lack);
        assert(by_order == opentide_semantics::meaning::by(w, order)) by {
            reveal(opentide_semantics::meaning::ordering);
            reveal(opentide_semantics::meaning::by);
            assert(by_order =~= opentide_semantics::meaning::by(w, order));
        }
        let none = match p->Sequence_missing {
            Some(missing) => taken(w.env, missing),
            None => MissingKey::Same,
        };
        assert(lack == none) by {
            reveal(opentide_semantics::meaning::missing_key);
        }
        lemma_node_options(w, p, found, by_order, lack);
        let tables = tables_read(inputs, none, keys, values);
        lemma_tables_read(w, p, at, seq, inputs, keys, values, good);
        let x = search_made(w.env, seq, w.run.times(), top, tables);
        lemma_node_runs(w.env, seq, w.run.times(), top, tables);
        let turn = |one: Who| opentide_semantics::sequence::turn(x.broken, one);
        let q = asked(w, p, inputs, keys, values, meets, turn);
        assert(q.inputs == inputs && q.missing == none && q.turn == turn && q.keys == keys
            && q.values == values && q.meets == meets);
        assert(q.order == seq.order) by {
            assert(p->Sequence_order is Set);
            assert(seq.order == opentide_semantics::meaning::by(w, order));
        }
        lemma_is_search(w, p, at, seq, q, x);
        lemma_all_matches(w, p, at, q, x, good);
        assert(asked(w, p, inputs, keys, values, meets, turn) == q);
    }
}

/// The rows of each step that are read, each with its key and its place.
spec fn tables_read(
    inputs: Seq<Table>,
    missing: MissingKey,
    keys: spec_fn(int, Record) -> Seq<Value>,
    values: spec_fn(int, Record) -> Seq<Value>,
) -> Seq<Seq<Entry>> {
    Seq::new(
        inputs.len(),
        |i: int| entry_lists(inputs.len(), inputs[i], i, missing, keys, values).flatten(),
    )
}

/// The node reads of each step's table the rows of [`tables_read`].
proof fn lemma_tables_read(
    w: World,
    p: means::Plan,
    at: Scope,
    s: SequenceOf,
    inputs: Seq<Table>,
    keys: spec_fn(int, Record) -> Seq<Value>,
    values: spec_fn(int, Record) -> Seq<Value>,
    good: spec_fn(int, Record) -> bool,
)
    requires
        p matches means::Plan::Sequence { steps, order, .. } && {
            &&& inputs.len() == steps.len()
            &&& order is Set && order->Set_0.len() > 0
            &&& s.order == opentide_semantics::meaning::by(w, order->Set_0)
            &&& s.list is Whole
            &&& !(s.missing is Alone)
            &&& reads_steps(w, steps, inputs, s.steps)
            &&& forall|i: int, here: Scope, k: int|
                0 <= i < steps.len() && within(here, at) && good(i, here.row) && 0 <= k
                    < steps[i].by.len() ==> #[trigger] gives(
                    w,
                    steps[i].by[k],
                    here,
                    keys(i, here.row)[k],
                )
            &&& forall|i: int, here: Scope, k: int|
                0 <= i < steps.len() && within(here, at) && good(i, here.row) && 0 <= k
                    < order->Set_0.len() ==> #[trigger] gives(
                    w,
                    order->Set_0[k].by,
                    here,
                    values(i, here.row)[k],
                )
            &&& forall|i: int, row: Record|
                0 <= i < steps.len() ==> (#[trigger] keys(i, row)).len() == steps[i].by.len()
            &&& forall|i: int, row: Record|
                0 <= i < steps.len() ==> (#[trigger] values(i, row)).len() == order->Set_0.len()
        },
        forall|i: int, r: int|
            0 <= i < inputs.len() && 0 <= r < inputs[i].len() ==> good(
                i,
                (#[trigger] inputs[i][r]).row,
            ),
    ensures
        forall|i: int|
            0 <= i < s.steps.len() ==> entries(
                s,
                (#[trigger] s.steps[i]).table,
                s.steps[i].by,
                at.part(9).part(0).part(i as nat),
            ) == Ok::<Seq<Entry>, Stop>(tables_read(inputs, s.missing, keys, values)[i]),
{
    let of = p->Sequence_steps;
    assert forall|i: int| 0 <= i < s.steps.len() implies entries(
        s,
        (#[trigger] s.steps[i]).table,
        s.steps[i].by,
        at.part(9).part(0).part(i as nat),
    ) == Ok::<Seq<Entry>, Stop>(tables_read(inputs, s.missing, keys, values)[i]) by {
        assert(reads_step(w, of[i], inputs[i], s.steps[i]));
        lemma_step_entries(w, p, at, s, i, s.steps[i].by, inputs, keys, values, good);
    }
}

/// The search over those tables is that of the node, and the order its rows stand
/// in is one the engine may pick.
proof fn lemma_is_search(w: World, p: means::Plan, at: Scope, s: SequenceOf, q: Asked, x: Search)
    requires
        p matches means::Plan::Sequence { steps, order, .. } && {
            &&& q.inputs.len() == steps.len()
            &&& order is Set
            &&& s.order == opentide_semantics::meaning::by(w, order->Set_0)
            &&& reads_steps(w, steps, q.inputs, s.steps)
            &&& s.times.len() == steps.len()
            &&& forall|i: int| 0 <= i < steps.len() ==> #[trigger] s.times[i] == 1
            &&& forall|i: int| 0 <= i < steps.len() ==> !(#[trigger] steps[i]).forbid
        },
        !s.reuse,
        s.ties is Pick,
        s.in_order == q.in_order,
        s.within == q.within,
        s.edge == q.edge,
        s.until is None,
        !s.settled,
        q.order == s.order,
        x == search_made(
            w.env,
            s,
            w.run.times(),
            at.part(9),
            tables_read(q.inputs, q.missing, q.keys, q.values),
        ),
        q.turn == |one: Who| opentide_semantics::sequence::turn(x.broken, one),
    ensures
        is_search(w, p, at, q, x),
        is_engine_order(q, directions(w.env, p->Sequence_order->Set_0)),
{
    let of = p->Sequence_steps;
    let n = of.len();
    let tables = tables_read(q.inputs, q.missing, q.keys, q.values);
    let lists = Seq::new(
        q.inputs.len(),
        |i: int| entry_lists(q.inputs.len(), q.inputs[i], i, q.missing, q.keys, q.values),
    );
    let all = tables.flatten();
    assert(tables =~= Seq::new(q.inputs.len(), |i: int| lists[i].flatten()));
    assert(all + Seq::<Entry>::empty() =~= all);
    lemma_broken(w.env, at.part(9).site.at(Crumb::Part(2)), s.order, all);
    lemma_engine_order(w, p->Sequence_order->Set_0, q, lists, all, x.broken);
    assert forall|i: int| 0 <= i < n implies !(#[trigger] s.steps[i]).forbid && s.times[i] == 1 by {
        assert(reads_step(w, of[i], q.inputs[i], s.steps[i]));
        assert(!of[i].forbid);
    }
    lemma_slots(s, n);
    let numbers = Seq::new(n, |i: int| i);
    lemma_all_stay(numbers, |i: int| !x.slots[i].forbid);
    assert(x.wanted =~= numbers);
    assert forall|i: int| 0 <= i < n implies (#[trigger] x.tables[i]) == entry_lists(
        n,
        q.inputs[i],
        i,
        q.missing,
        q.keys,
        q.values,
    ).flatten() by {
        assert(x.tables[i] == tables[i]);
    }
}

/// The matches the engine finds from the start, and their rows.
proof fn lemma_all_matches(
    w: World,
    p: means::Plan,
    at: Scope,
    q: Asked,
    x: Search,
    good: spec_fn(int, Record) -> bool,
)
    requires
        is_search(w, p, at, q, x),
        says_where(w, p->Sequence_steps, at, q.meets, good),
        q.inputs.len() > 0,
        forall|i: int, r: int|
            0 <= i < q.inputs.len() && 0 <= r < q.inputs[i].len() ==> good(
                i,
                (#[trigger] q.inputs[i][r]).row,
            ),
    ensures
        ({
            let matches = every_choice(sizes_of(q.inputs)).filter(|c: Seq<int>| is_match(q, c));
            every(x, Seq::empty()) matches Ok(found) && rows_of(x, found, q.inputs.len())
                == matches.map_values(|c: Seq<int>| match_row(step_names(p->Sequence_steps), q, c))
        }),
{
    let n = q.inputs.len();
    let sizes = sizes_of(q.inputs);
    let names = step_names(p->Sequence_steps);
    let none = Seq::<int>::empty();
    assert(is_match(q, none)) by {
        assert(rows_at(q, none) =~= Seq::<Tuple>::empty());
    }
    lemma_every(w, p, at, q, x, good, none);
    assert(entries_at(q, none) =~= Seq::<Entry>::empty());
    let matches = every_choice(sizes).filter(|c: Seq<int>| is_match(q, c));
    let found = matches.map_values(|c: Seq<int>| entries_at(q, c));
    assert(every(x, Seq::empty()) == Ok::<Seq<Found>, Stop>(found));
    let out = matches.map_values(|c: Seq<int>| match_row(names, q, c));
    assert(rows_of(x, found, n) =~= out) by {
        assert forall|m: int| 0 <= m < matches.len() implies rows_of(x, found, n)[m]
            == #[trigger] out[m] by {
            lemma_matches_long(sizes, none, m, q);
            lemma_match_row(w, p, at, q, x, matches[m]);
        }
    }
}

/// The search that a `sequence` with no `until` runs over these tables.
spec fn search_made(
    e: Env,
    s: SequenceOf,
    run: opentide_semantics::env::Run,
    at: Scope,
    tables: Seq<Seq<Entry>>,
) -> Search {
    let slots = slots(s, s.steps.len());
    let by_place = |a: Entry, b: Entry| places(s.order, a.place, b.place, s.order.len());
    Search {
        seq: s,
        slots,
        wanted: Seq::new(slots.len(), |i: int| i).filter(|i: int| !slots[i].forbid),
        tables,
        until: Seq::empty(),
        broken: sorted(
            shuffled(
                e,
                at.site.at(Crumb::Part(2)),
                sorted(
                    once_each(tables.flatten() + Seq::empty()),
                    opentide_semantics::sequence::by_event(e.came),
                ),
            ),
            by_place,
        ),
        run,
        at: at.part(3),
    }
}

/// With every match picked and no `until`, the node's rows are those of the search.
proof fn lemma_node_runs(
    e: Env,
    s: SequenceOf,
    run: opentide_semantics::env::Run,
    at: Scope,
    tables: Seq<Seq<Entry>>,
)
    requires
        s.until is None,
        s.pick is Every,
        tables.len() == s.steps.len(),
        forall|i: int|
            0 <= i < s.steps.len() ==> entries(
                s,
                (#[trigger] s.steps[i]).table,
                s.steps[i].by,
                at.part(0).part(i as nat),
            ) == Ok::<Seq<Entry>, Stop>(tables[i]),
    ensures
        ({
            let x = search_made(e, s, run, at, tables);
            opentide_semantics::sequence::sequence(e, s, run, at) == match every(x, Seq::empty()) {
                Err(stop) => Err(stop),
                Ok(found) => Ok::<Table, Stop>(rows_of(x, found, s.steps.len())),
            }
        }),
{
    reveal(opentide_semantics::sequence::sequence);
    let n = s.steps.len();
    let f = |i: int| entries(s, s.steps[i].table, s.steps[i].by, at.part(0).part(i as nat));
    assert forall|i: int| 0 <= i < n implies (#[trigger] f(i)) == Ok::<Seq<Entry>, Stop>(
        tables[i],
    ) by {
        assert(entries(s, s.steps[i].table, s.steps[i].by, at.part(0).part(i as nat)) == Ok::<
            Seq<Entry>,
            Stop,
        >(tables[i]));
    }
    lemma_each_gives(n, f, tables);
    assert(tables.take(n as int) =~= tables);
}

/// The options of the node that the search reads.
proof fn lemma_node_options(
    w: World,
    p: means::Plan,
    found: Seq<StepOf>,
    order: Seq<By>,
    lack: MissingKey,
)
    requires
        p matches means::Plan::Sequence { steps, reuse, ties, settled, pick, list, .. } && {
            &&& !taken(w.env, reuse)
            &&& taken(w.env, ties) is Pick
            &&& taken_if(w.env, settled) != Some(true)
            &&& taken(w.env, pick) is Every
            &&& taken(w.env, list) is Whole
            &&& forall|i: int|
                0 <= i < steps.len() ==> (#[trigger] steps[i]).times == means::Choice::Set(1nat)
            &&& found.len() == steps.len()
        },
    ensures
        p matches means::Plan::Sequence { in_order, within, edge, .. } && ({
            let s = sequence_of(w.env, p, found, order, None, lack);
            &&& s.steps == found
            &&& s.order == order
            &&& s.missing == lack
            &&& s.until is None
            &&& s.pick is Every
            &&& s.ties is Pick
            &&& !s.reuse
            &&& !s.settled
            &&& s.list is Whole
            &&& s.in_order == taken(w.env, in_order)
            &&& s.within == match within {
                Some(within) => Some(Value::Duration(taken(w.env, within))),
                None => None,
            }
            &&& s.edge == taken_if(w.env, edge)
            &&& s.times.len() == found.len()
            &&& forall|i: int| 0 <= i < found.len() ==> #[trigger] s.times[i] == 1
        }),
{
    reveal(sequence_of);
    let steps = p->Sequence_steps;
    let s = sequence_of(w.env, p, found, order, None, lack);
    assert forall|i: int| 0 <= i < found.len() implies #[trigger] s.times[i] == 1 by {
        assert(steps[i].times == means::Choice::Set(1nat));
    }
}

/// Where each number gives a value, those are the values.
proof fn lemma_each_gives<T>(n: nat, f: spec_fn(int) -> Fate<T>, of: Seq<T>)
    requires
        n <= of.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == Ok::<T, Stop>(of[i]),
    ensures
        each(n, f) == Ok::<Seq<T>, Stop>(of.take(n as int)),
    decreases n,
{
    if n == 0 {
        assert(of.take(0) =~= Seq::<T>::empty());
    } else {
        let k = (n - 1) as nat;
        lemma_each_gives(k, f, of);
        assert(f(k as int) == Ok::<T, Stop>(of[k as int]));
        assert(of.take(k as int).push(of[k as int]) =~= of.take(n as int));
    }
}

/// Whether a step is read as the node writes it: its table these rows, and its
/// terms and its `where` those written.
spec fn reads_step(w: World, s: means::Step, rows: Table, made: StepOf) -> bool {
    &&& made.name == s.name
    &&& made.table == rows
    &&& made.forbid == s.forbid
    &&& made.within == match s.within {
        Some(limit) => Some(Value::Duration(taken(w.env, limit))),
        None => None,
    }
    &&& made.edge == taken_if(w.env, s.edge)
    &&& made.by.len() == s.by.len()
    &&& forall|k: int, here: Scope|
        0 <= k < s.by.len() ==> #[trigger] (made.by[k])(here) == term(w, s.by[k], here)
    &&& made.condition is Some <==> s.condition is Some
    &&& forall|here: Scope|
        s.condition is Some ==> #[trigger] (made.condition->Some_0)(here) == pred(
            w,
            s.condition->Some_0,
            here,
        )
}

/// The same of each step.
spec fn reads_steps(w: World, of: Seq<means::Step>, inputs: Seq<Table>, made: Seq<StepOf>) -> bool {
    &&& inputs.len() == of.len()
    &&& made.len() == of.len()
    &&& forall|i: int| 0 <= i < of.len() ==> reads_step(w, of[i], inputs[i], #[trigger] made[i])
}

/// Whether what a step is read as follows its table: an error where that is one.
spec fn step_of(w: World, s: means::Step, rows: Fate<Table>, made: Fate<StepOf>) -> bool {
    match rows {
        Err(stop) => made == Err::<StepOf, Stop>(stop),
        Ok(rows) => made matches Ok(made) && reads_step(w, s, rows, made),
    }
}

/// One step is read as written.
proof fn lemma_step(w: World, s: means::Step, at: Scope)
    ensures
        step_of(w, s, table(w, *s.input, at), opentide_semantics::meaning::step(w, s, at)),
{
    reveal(opentide_semantics::meaning::step);
    reveal(opentide_semantics::meaning::reads);
    reveal(opentide_semantics::meaning::says);
}

/// The steps stop only where one's table does, and are read as written.
proof fn lemma_step_tables(w: World, of: Seq<means::Step>, at: Scope)
    ensures
        match inputs_of(w, of, at) {
            Err(stop) => opentide_semantics::meaning::steps(w, of, at.part(0)) == Err::<
                Seq<StepOf>,
                Stop,
            >(stop),
            Ok(inputs) => opentide_semantics::meaning::steps(w, of, at.part(0)) matches Ok(made)
                && reads_steps(w, of, inputs, made),
        },
{
    broadcast use lemma_each_step;

    reveal(opentide_semantics::meaning::steps);
    reveal(opentide_semantics::meaning::step);
    reveal(opentide_semantics::meaning::reads);
    reveal(opentide_semantics::meaning::says);
    let f = |i: int| table(w, *of[i].input, at.part(0).part(i as nat));
    assert(inputs_of(w, of, at) == each(of.len(), f));
    assert(reads_made(w, of, of.len()));
}

/// Names the steps that [`lemma_each_step`] is about.
spec fn reads_made(w: World, of: Seq<means::Step>, n: nat) -> bool {
    true
}

/// Where each step follows its table, so do all of them.
broadcast proof fn lemma_each_step(
    w: World,
    of: Seq<means::Step>,
    n: nat,
    f: spec_fn(int) -> Fate<Table>,
    g: spec_fn(int) -> Fate<StepOf>,
)
    requires
        n <= of.len(),
        forall|i: int| 0 <= i < n ==> step_of(w, of[i], #[trigger] f(i), g(i)),
    ensures
        #![trigger each(n, f), each(n, g), reads_made(w, of, n)]
        match each(n, f) {
            Err(stop) => each(n, g) == Err::<Seq<StepOf>, Stop>(stop),
            Ok(inputs) => each(n, g) matches Ok(made) && inputs.len() == n && made.len() == n
                && forall|i: int|
                0 <= i < n ==> reads_step(w, of[i], inputs[i], #[trigger] made[i]),
        },
    decreases n,
{
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_each_step(w, of, k, f, g);
        assert(step_of(w, of[k as int], f(k as int), g(k as int)));
    }
}

/// A row of the `i`th step under its key.
spec fn entry(
    i: int,
    t: Tuple,
    r: int,
    keys: spec_fn(int, Record) -> Seq<Value>,
    values: spec_fn(int, Record) -> Seq<Value>,
) -> Entry {
    Entry {
        tuple: t,
        nth: r as nat,
        who: who(t),
        key: Shared::Is(as_keys(keys(i, t.row).map_values(|v: Value| one(v)))),
        at: one(values(i, t.row)[0]),
        place: as_keys(values(i, t.row)),
    }
}

/// What each row of a step's table gives: it under its key, or nothing.
spec fn entry_lists(
    steps: nat,
    rows: Table,
    i: int,
    missing: MissingKey,
    keys: spec_fn(int, Record) -> Seq<Value>,
    values: spec_fn(int, Record) -> Seq<Value>,
) -> Seq<Seq<Entry>> {
    Seq::new(
        rows.len(),
        |r: int|
            if is_read(missing, keys(i, rows[r].row)) {
                seq![entry(i, rows[r], r, keys, values)]
            } else {
                Seq::empty()
            },
    )
}

/// Where each number gives a list, the rows are those of the lists in turn.
proof fn lemma_lists<T>(n: nat, f: spec_fn(int) -> Fate<Seq<T>>, of: Seq<Seq<T>>)
    requires
        n <= of.len(),
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) == Ok::<Seq<T>, Stop>(of[k]),
    ensures
        each_row(n, f) == Ok::<Seq<T>, Stop>(of.take(n as int).flatten()),
    decreases n,
{
    if n == 0 {
        assert(of.take(0) =~= Seq::<Seq<T>>::empty());
    } else {
        let k = n - 1;
        lemma_lists(k as nat, f, of);
        assert(f(k) == Ok::<Seq<T>, Stop>(of[k]));
        of.take(k).lemma_flatten_push(of[k]);
        assert(of.take(n as int) =~= of.take(k).push(of[k]));
    }
}

/// A key that is one value per term, a list as one.
proof fn lemma_one_way(columns: Seq<Seq<Value>>, of: Seq<Value>)
    requires
        columns.len() == of.len(),
        forall|k: int| 0 <= k < of.len() ==> #[trigger] columns[k] == seq![of[k]],
    ensures
        product(columns) == seq![of],
    decreases of.len(),
{
    if of.len() == 0 {
        assert(of =~= Seq::<Value>::empty());
    } else {
        let front = of.drop_last();
        assert forall|k: int| 0 <= k < front.len() implies #[trigger] columns.drop_last()[k]
            == seq![front[k]] by {
            assert(columns[k] == seq![of[k]]);
        }
        lemma_one_way(columns.drop_last(), front);
        let last = columns.last();
        assert(last == seq![of.last()]);
        let longer = |before: Seq<Value>| last.map_values(|v: Value| before.push(v));
        assert(seq![front].map_values(longer) =~= seq![longer(front)]);
        assert(front.push(of.last()) =~= of);
        assert(longer(front) =~= seq![of]);
        seq![longer(front)].lemma_flatten_one_element();
    }
}

/// One key alone is different from every other.
proof fn lemma_one_different(key: Seq<Value>)
    ensures
        different_keys(seq![key]) == seq![key],
{
    hide(as_keys);
    let none = Seq::<Seq<Value>>::empty();
    assert(seq![key].drop_last() =~= none);
    assert(different_keys(none) == none);
    assert(none.push(key) =~= seq![key]);
}

/// One key alone stays where nothing of it is missing.
proof fn lemma_one_key_stays(key: Seq<Value>)
    ensures
        seq![key].filter(|k: Seq<Value>| !lacks(k)) == if lacks(key) {
            Seq::<Seq<Value>>::empty()
        } else {
            seq![key]
        },
{
    hide(lacks);
    let none = Seq::<Seq<Value>>::empty();
    reveal_with_fuel(Seq::filter, 2);
    assert(seq![key].drop_last() =~= none);
    assert(none.push(key) =~= seq![key]);
}

/// The key of a row where a list is one value: the values, if the row is read.
#[verifier::spinoff_prover]
proof fn lemma_whole_key(by: KeyedBy, values: Seq<Value>)
    requires
        by.list is Whole,
        !(by.missing is Alone),
    ensures
        keys_of(by, values) == if is_read(by.missing, values) {
            seq![Some(values.map_values(|v: Value| one(v)))]
        } else {
            Seq::<RowKey>::empty()
        },
{
    hide(product);
    hide(different_keys);
    hide(lacks);
    let ones = values.map_values(|v: Value| one(v));
    let columns = values.map_values(|v: Value| choices(v, by.list));
    assert forall|k: int| 0 <= k < ones.len() implies #[trigger] columns[k] == seq![ones[k]] by {
        assert(choices(values[k], by.list) =~= seq![one(values[k])]);
    }
    lemma_one_way(columns, ones);
    lemma_one_different(ones);
    lemma_one_key_stays(ones);
    assert(keys_of(by, values) =~= if is_read(by.missing, values) {
        seq![Some(ones)]
    } else {
        Seq::<RowKey>::empty()
    });
}

/// The rows of one step: those that are read, each under its key and at its place.
proof fn lemma_step_entries(
    w: World,
    p: means::Plan,
    at: Scope,
    s: SequenceOf,
    i: int,
    terms: Seq<Reads>,
    inputs: Seq<Table>,
    keys: spec_fn(int, Record) -> Seq<Value>,
    values: spec_fn(int, Record) -> Seq<Value>,
    good: spec_fn(int, Record) -> bool,
)
    requires
        p matches means::Plan::Sequence { steps, order, .. } && {
            &&& 0 <= i < steps.len()
            &&& inputs.len() == steps.len()
            &&& terms.len() == steps[i].by.len()
            &&& forall|k: int, here: Scope|
                0 <= k < terms.len() ==> #[trigger] (terms[k])(here) == term(
                    w,
                    steps[i].by[k],
                    here,
                )
            &&& order is Set && order->Set_0.len() > 0
            &&& s.order == opentide_semantics::meaning::by(w, order->Set_0)
            &&& s.list is Whole
            &&& !(s.missing is Alone)
            &&& forall|here: Scope, k: int|
                within(here, at) && good(i, here.row) && 0 <= k < steps[i].by.len()
                    ==> #[trigger] gives(w, steps[i].by[k], here, keys(i, here.row)[k])
            &&& forall|here: Scope, k: int|
                within(here, at) && good(i, here.row) && 0 <= k < order->Set_0.len()
                    ==> #[trigger] gives(w, order->Set_0[k].by, here, values(i, here.row)[k])
            &&& forall|row: Record| (#[trigger] keys(i, row)).len() == steps[i].by.len()
            &&& forall|row: Record| (#[trigger] values(i, row)).len() == order->Set_0.len()
        },
        forall|r: int| 0 <= r < inputs[i].len() ==> good(i, (#[trigger] inputs[i][r]).row),
    ensures
        entries(s, inputs[i], terms, at.part(9).part(0).part(i as nat)) == Ok::<Seq<Entry>, Stop>(
            entry_lists(p->Sequence_steps.len(), inputs[i], i, s.missing, keys, values).flatten(),
        ),
{
    let of = p->Sequence_steps;
    let order = p->Sequence_order->Set_0;
    let by = KeyedBy { terms, missing: s.missing, list: s.list };
    let place_terms = s.order.map_values(|b: By| b.term);
    let here0 = at.part(9).part(0).part(i as nat);
    let rows = inputs[i];
    let lists = entry_lists(of.len(), rows, i, s.missing, keys, values);
    reveal(opentide_semantics::meaning::by);
    let f = |r: int|
        {
            let t = rows[r];
            let here = |n: nat| here0.part(n).on(r as nat, t.row);
            match both(
                both(row_keys(by, here(0)), place_of(s.order, here(1))),
                if s.order.len() > 0 {
                    (s.order[0].term)(here(2))
                } else {
                    Ok(Value::Missing)
                },
            ) {
                Err(stop) => Err(stop),
                Ok(((found, place), time)) => Ok(
                    found.map_values(
                        |k: RowKey|
                            Entry {
                                tuple: t,
                                nth: r as nat,
                                who: who(t),
                                key: match k {
                                    Some(values) => Shared::Is(as_keys(values)),
                                    None => Shared::Alone(who(t)),
                                },
                                at: one(time),
                                place,
                            },
                    ),
                ),
            }
        };
    assert forall|r: int| 0 <= r < rows.len() implies #[trigger] f(r) == Ok::<Seq<Entry>, Stop>(
        lists[r],
    ) by {
        let t = rows[r];
        assert(good(i, t.row));
        let k_at = here0.part(0).on(r as nat, t.row);
        let p_at = here0.part(1).on(r as nat, t.row);
        let t_at = here0.part(2).on(r as nat, t.row);
        let kv = keys(i, t.row);
        let vv = values(i, t.row);
        assert(terms.len() == of[i].by.len());
        assert(kv.len() == of[i].by.len());
        assert forall|k: int| 0 <= k < terms.len() implies #[trigger] (terms[k])(
            k_at.part(k as nat),
        ) == Ok::<Value, Stop>(kv[k]) by {
            let one = k_at.part(k as nat);
            assert(within(one, at));
            assert(gives(w, of[i].by[k], one, keys(i, one.row)[k]));
            reveal(gives);
            assert(alike(one, one));
        }
        lemma_read_values(terms, k_at, kv);
        assert(vv.len() == order.len());
        assert forall|k: int| 0 <= k < place_terms.len() implies #[trigger] (place_terms[k])(
            p_at.part(k as nat),
        ) == Ok::<Value, Stop>(vv[k]) by {
            let one = p_at.part(k as nat);
            assert(within(one, at));
            assert(gives(w, order[k].by, one, values(i, one.row)[k]));
            reveal(gives);
            assert(alike(one, one));
        }
        lemma_read_values(place_terms, p_at, vv);
        assert((s.order[0].term)(t_at) == Ok::<Value, Stop>(vv[0])) by {
            assert(within(t_at, at));
            assert(gives(w, order[0].by, t_at, values(i, t_at.row)[0]));
            reveal(gives);
            assert(alike(t_at, t_at));
        }
        lemma_whole_key(by, kv);
        assert(row_keys(by, k_at) == Ok::<Seq<RowKey>, Stop>(keys_of(by, kv)));
        assert(place_of(s.order, p_at) == Ok::<Seq<Key>, Stop>(as_keys(vv)));
        assert(f(r)->Ok_0 =~= lists[r]);
    }
    lemma_lists(rows.len(), f, lists);
    assert(lists.take(rows.len() as int) =~= lists);
    assert(entries(s, rows, terms, here0) =~= each_row(rows.len(), f));
}

// ---- The one order of the rows
/// Whether no two of some rows are the same row.
spec fn told_apart(of: Seq<Entry>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < of.len() ==> (#[trigger] of[i]).who != (#[trigger] of[j]).who
}

/// Whether some row of `of` is the same row as `one`.
spec fn has_row(of: Seq<Entry>, one: Who) -> bool {
    exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).who == one
}

/// What one more row does to the rows taken once each.
proof fn lemma_once_more(rows: Seq<Entry>)
    requires
        rows.len() > 0,
    ensures
        once_each(rows) == if has_row(once_each(rows.drop_last()), rows.last().who) {
            once_each(rows.drop_last())
        } else {
            once_each(rows.drop_last()).push(rows.last())
        },
{
}

/// No rows, none taken.
proof fn lemma_once_none(rows: Seq<Entry>)
    requires
        rows.len() == 0,
    ensures
        once_each(rows).len() == 0,
{
}

/// No row is there twice.
proof fn lemma_once_apart(rows: Seq<Entry>)
    ensures
        told_apart(once_each(rows)),
    decreases rows.len(),
{
    hide(once_each);
    if rows.len() > 0 {
        lemma_once_apart(rows.drop_last());
        lemma_once_more(rows);
        let before = once_each(rows.drop_last());
        let last = rows.last();
        if !has_row(before, last.who) {
            let now = before.push(last);
            assert forall|i: int, j: int| 0 <= i < j < now.len() implies (#[trigger] now[i]).who
                != (#[trigger] now[j]).who by {
                assert(now[i] == before[i]);
                if j < before.len() {
                    assert(now[j] == before[j]);
                }
            }
        }
    } else {
        lemma_once_none(rows);
    }
}

/// Each of them is one of the rows.
proof fn lemma_once_among(rows: Seq<Entry>)
    ensures
        forall|i: int|
            0 <= i < once_each(rows).len() ==> rows.contains(#[trigger] once_each(rows)[i]),
    decreases rows.len(),
{
    hide(once_each);
    if rows.len() > 0 {
        let front = rows.drop_last();
        lemma_once_among(front);
        lemma_once_more(rows);
        let before = once_each(front);
        let now = once_each(rows);
        assert forall|i: int| 0 <= i < now.len() implies rows.contains(#[trigger] now[i]) by {
            if i < before.len() {
                assert(now[i] == before[i]);
                assert(front.contains(before[i]));
                let k = choose|k: int| 0 <= k < front.len() && front[k] == before[i];
                assert(rows[k] == now[i]);
            } else {
                assert(rows[rows.len() - 1] == now[i]);
            }
        }
    } else {
        lemma_once_none(rows);
    }
}

/// Each row is one of them.
proof fn lemma_once_has(rows: Seq<Entry>)
    ensures
        forall|k: int| 0 <= k < rows.len() ==> has_row(once_each(rows), (#[trigger] rows[k]).who),
    decreases rows.len(),
{
    hide(once_each);
    if rows.len() > 0 {
        let front = rows.drop_last();
        lemma_once_has(front);
        lemma_once_more(rows);
        let before = once_each(front);
        let now = once_each(rows);
        assert forall|k: int| 0 <= k < rows.len() implies has_row(
            now,
            (#[trigger] rows[k]).who,
        ) by {
            if k < front.len() {
                assert(front[k] == rows[k]);
                let i = choose|i: int|
                    0 <= i < before.len() && (#[trigger] before[i]).who == rows[k].who;
                assert(now[i] == before[i]);
            } else if has_row(before, rows.last().who) {
                assert(rows[k] == rows.last());
            } else {
                assert(now[before.len() as int] == rows[k]);
            }
        }
    }
}

/// Each row once: every one of the rows is one of them, and they are of the rows.
proof fn lemma_once_each(rows: Seq<Entry>)
    ensures
        told_apart(once_each(rows)),
        forall|i: int|
            0 <= i < once_each(rows).len() ==> rows.contains(#[trigger] once_each(rows)[i]),
        forall|k: int| 0 <= k < rows.len() ==> has_row(once_each(rows), (#[trigger] rows[k]).who),
{
    hide(once_each);
    lemma_once_apart(rows);
    lemma_once_among(rows);
    lemma_once_has(rows);
}

/// Where rows are told apart, each stands where it is.
proof fn lemma_turn(broken: Seq<Entry>, i: int)
    requires
        told_apart(broken),
        0 <= i < broken.len(),
    ensures
        opentide_semantics::sequence::turn(broken, broken[i].who) == i,
    decreases broken.len(),
{
    if broken.last().who == broken[i].who {
        if i < broken.len() - 1 {
            assert(broken[i].who != broken[broken.len() - 1].who);
        }
    } else {
        let front = broken.drop_last();
        assert forall|a: int, b: int| 0 <= a < b < front.len() implies (#[trigger] front[a]).who
            != (#[trigger] front[b]).who by {
            assert(front[a] == broken[a] && front[b] == broken[b]);
        }
        assert(front[i] == broken[i]);
        lemma_turn(front, i);
    }
}

/// Rows told apart, in the order the engine picks: each stands once.
proof fn lemma_mixed(e: Env, site: Site, once: Seq<Entry>)
    requires
        told_apart(once),
    ensures
        ({
            let mixed = shuffled(e, site, once);
            let of = |one: Entry| opentide_semantics::sequence::turn(once, one.who);
            &&& mixed.len() == once.len()
            &&& forall|i: int, j: int|
                0 <= i < j < mixed.len() ==> of(#[trigger] mixed[i]) != of(#[trigger] mixed[j])
            &&& forall|i: int| 0 <= i < mixed.len() ==> once.contains(#[trigger] mixed[i])
        }),
{
    let len = once.len();
    let chosen = picked(e, site, len);
    assert(is_order(chosen, len)) by {
        assert(is_order(Seq::new(len, |i: int| i), len));
    }
    let mixed = shuffled(e, site, once);
    let of = |one: Entry| opentide_semantics::sequence::turn(once, one.who);
    assert forall|i: int| 0 <= i < len implies of(#[trigger] mixed[i]) == chosen[i]
        && once.contains(mixed[i]) by {
        assert(0 <= chosen[i] < len);
        lemma_turn(once, chosen[i]);
        assert(once[chosen[i]] == mixed[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < mixed.len() implies of(#[trigger] mixed[i]) != of(
        #[trigger] mixed[j],
    ) by {
        assert(chosen[i] != chosen[j]);
    }
}

/// The same rows, sorted by their places.
proof fn lemma_by_place(order: Seq<By>, mixed: Seq<Entry>, of: spec_fn(Entry) -> int)
    requires
        forall|i: int, j: int|
            0 <= i < j < mixed.len() ==> of(#[trigger] mixed[i]) != of(#[trigger] mixed[j]),
    ensures
        ({
            let by_place = |a: Entry, b: Entry| places(order, a.place, b.place, order.len());
            let broken = sorted(mixed, by_place);
            &&& broken.len() == mixed.len()
            &&& forall|i: int| 0 <= i < mixed.len() ==> mixed.contains(#[trigger] broken[i])
            &&& forall|i: int, j: int|
                0 <= i < j < mixed.len() ==> of(#[trigger] broken[i]) != of(#[trigger] broken[j])
            &&& forall|i: int, j: int|
                0 <= i < j < mixed.len() ==> !(places(
                    order,
                    (#[trigger] broken[i]).place,
                    (#[trigger] broken[j]).place,
                    order.len(),
                ) is After)
        }),
{
    let by_place = |a: Entry, b: Entry| places(order, a.place, b.place, order.len());
    assert forall|a: Entry, b: Entry| #[trigger] by_place(b, a) == turned(by_place(a, b)) by {
        lemma_places_order(order, a.place, b.place, a.place, order.len());
    }
    assert forall|a: Entry, b: Entry, c: Entry|
        !(#[trigger] by_place(a, b) is After) && !(#[trigger] by_place(b, c) is After) implies !(
    by_place(a, c) is After) by {
        lemma_places_order(order, a.place, b.place, c.place, order.len());
    }
    lemma_sorted_order(mixed, by_place, of);
    let broken = sorted(mixed, by_place);
    assert forall|i: int, j: int| 0 <= i < j < mixed.len() implies !(places(
        order,
        (#[trigger] broken[i]).place,
        (#[trigger] broken[j]).place,
        order.len(),
    ) is After) by {
        assert(!(by_place(broken[i], broken[j]) is After));
    }
}

/// As many rows as there are, each one of them and no two with one number: all of
/// them.
proof fn lemma_all_kept(once: Seq<Entry>, broken: Seq<Entry>)
    requires
        told_apart(once),
        broken.len() == once.len(),
        forall|i: int| 0 <= i < broken.len() ==> once.contains(#[trigger] broken[i]),
        forall|i: int, j: int|
            0 <= i < j < broken.len() ==> opentide_semantics::sequence::turn(
                once,
                (#[trigger] broken[i]).who,
            ) != opentide_semantics::sequence::turn(once, (#[trigger] broken[j]).who),
    ensures
        told_apart(broken),
        forall|m: int| 0 <= m < once.len() ==> broken.contains(#[trigger] once[m]),
{
    let len = once.len();
    let of = |one: Entry| opentide_semantics::sequence::turn(once, one.who);
    let numbers = broken.map_values(of);
    assert forall|i: int| 0 <= i < broken.len() implies 0 <= #[trigger] numbers[i] < len
        && broken[i] == once[numbers[i]] by {
        assert(once.contains(broken[i]));
        let m = choose|m: int| 0 <= m < once.len() && once[m] == broken[i];
        lemma_turn(once, m);
    }
    assert(is_order(numbers, len)) by {
        assert forall|i: int, j: int| 0 <= i < j < len implies #[trigger] numbers[i]
            != #[trigger] numbers[j] by {
            assert(of(broken[i]) != of(broken[j]));
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < broken.len() implies (#[trigger] broken[i]).who != (
    #[trigger] broken[j]).who by {
        let (a, b) = (numbers[i], numbers[j]);
        assert(a != b);
        assert(broken[i] == once[a] && broken[j] == once[b]);
        if a < b {
            assert(once[a].who != once[b].who);
        } else {
            assert(once[b].who != once[a].who);
        }
    }
    assert forall|m: int| 0 <= m < once.len() implies broken.contains(#[trigger] once[m]) by {
        lemma_order_has(numbers, len, m);
        let i = choose|i: int| 0 <= i < numbers.len() && numbers[i] == m;
        assert(broken[i] == once[m]);
    }
}

/// The rows taken once each, mixed and sorted: the same rows.
proof fn lemma_sorted_once(e: Env, site: Site, order: Seq<By>, once: Seq<Entry>)
    requires
        told_apart(once),
    ensures
        ({
            let by_place = |a: Entry, b: Entry| places(order, a.place, b.place, order.len());
            let broken = sorted(shuffled(e, site, once), by_place);
            &&& told_apart(broken)
            &&& forall|i: int| 0 <= i < broken.len() ==> once.contains(#[trigger] broken[i])
            &&& forall|m: int| 0 <= m < once.len() ==> broken.contains(#[trigger] once[m])
            &&& forall|i: int, j: int|
                0 <= i < j < broken.len() ==> !(places(
                    order,
                    (#[trigger] broken[i]).place,
                    (#[trigger] broken[j]).place,
                    order.len(),
                ) is After)
        }),
{
    hide(places);
    let by_place = |a: Entry, b: Entry| places(order, a.place, b.place, order.len());
    let mixed = shuffled(e, site, once);
    let of = |one: Entry| opentide_semantics::sequence::turn(once, one.who);
    lemma_mixed(e, site, once);
    lemma_by_place(order, mixed, of);
    let broken = sorted(mixed, by_place);
    assert forall|i: int| 0 <= i < broken.len() implies once.contains(#[trigger] broken[i]) by {
        assert(mixed.contains(broken[i]));
        let m = choose|m: int| 0 <= m < mixed.len() && mixed[m] == broken[i];
        assert(once.contains(mixed[m]));
    }
    lemma_all_kept(once, broken);
}

/// The rows of a table that are told apart, sorted by when their events came: the same
/// rows, still told apart.
proof fn lemma_by_event(came: Seq<Text>, items: Seq<Entry>)
    requires
        told_apart(items),
    ensures
        ({
            let sorted_by = sorted(items, opentide_semantics::sequence::by_event(came));
            &&& told_apart(sorted_by)
            &&& forall|i: int| 0 <= i < sorted_by.len() ==> items.contains(#[trigger] sorted_by[i])
            &&& forall|m: int| 0 <= m < items.len() ==> sorted_by.contains(#[trigger] items[m])
        }),
{
    let by = opentide_semantics::sequence::by_event(came);
    let of = |one: Entry| opentide_semantics::sequence::turn(items, one.who);
    assert forall|a: Entry, b: Entry| #[trigger] by(b, a) == turned(by(a, b)) by {}
    assert forall|a: Entry, b: Entry, c: Entry|
        !(#[trigger] by(a, b) is After) && !(#[trigger] by(b, c) is After) implies !(by(
        a,
        c,
    ) is After) by {}
    assert forall|i: int, j: int| 0 <= i < j < items.len() implies of(#[trigger] items[i]) != of(
        #[trigger] items[j],
    ) by {
        lemma_turn(items, i);
        lemma_turn(items, j);
    }
    lemma_sorted_order(items, by, of);
    lemma_all_kept(items, sorted(items, by));
}

/// The rows the engine picks an order of, sorted: each row once, and no row after
/// one that the order puts later.
proof fn lemma_broken(e: Env, site: Site, order: Seq<By>, all: Seq<Entry>)
    ensures
        ({
            let by_place = |a: Entry, b: Entry| places(order, a.place, b.place, order.len());
            let broken = sorted(
                shuffled(
                    e,
                    site,
                    sorted(once_each(all), opentide_semantics::sequence::by_event(e.came)),
                ),
                by_place,
            );
            &&& told_apart(broken)
            &&& forall|i: int| 0 <= i < broken.len() ==> all.contains(#[trigger] broken[i])
            &&& forall|k: int| 0 <= k < all.len() ==> has_row(broken, (#[trigger] all[k]).who)
            &&& forall|i: int, j: int|
                0 <= i < j < broken.len() ==> !(places(
                    order,
                    (#[trigger] broken[i]).place,
                    (#[trigger] broken[j]).place,
                    order.len(),
                ) is After)
        }),
{
    hide(places);
    hide(once_each);
    hide(shuffled);
    let by_place = |a: Entry, b: Entry| places(order, a.place, b.place, order.len());
    let first = once_each(all);
    lemma_once_each(all);
    lemma_by_event(e.came, first);
    let once = sorted(first, opentide_semantics::sequence::by_event(e.came));
    lemma_sorted_once(e, site, order, once);
    let broken = sorted(shuffled(e, site, once), by_place);
    assert forall|i: int| 0 <= i < broken.len() implies all.contains(#[trigger] broken[i]) by {
        assert(once.contains(broken[i]));
        let m = choose|m: int| 0 <= m < once.len() && once[m] == broken[i];
        assert(first.contains(once[m]));
        let m2 = choose|m2: int| 0 <= m2 < first.len() && first[m2] == once[m];
        assert(all.contains(first[m2]));
    }
    assert forall|k: int| 0 <= k < all.len() implies has_row(broken, (#[trigger] all[k]).who) by {
        assert(has_row(first, all[k].who));
        let m = choose|m: int| 0 <= m < first.len() && (#[trigger] first[m]).who == all[k].who;
        assert(once.contains(first[m]));
        assert(broken.contains(first[m]));
        let i = choose|i: int| 0 <= i < broken.len() && broken[i] == first[m];
        assert(broken[i].who == all[k].who);
    }
}

/// What stands in a list of lists stands in the flattened one, and the converse.
proof fn lemma_flat_has<T>(lists: Seq<Seq<T>>, x: T)
    ensures
        lists.flatten().contains(x) <==> exists|g: int|
            0 <= g < lists.len() && (#[trigger] lists[g]).contains(x),
    decreases lists.len(),
{
    if lists.len() > 0 {
        let rest = lists.drop_first();
        lemma_flat_has(rest, x);
        let first = lists.first();
        let flat = lists.flatten();
        assert(flat == first + rest.flatten());
        if flat.contains(x) {
            let k = choose|k: int| 0 <= k < flat.len() && flat[k] == x;
            if k < first.len() {
                assert(lists[0].contains(x)) by {
                    assert(first[k] == x);
                }
            } else {
                assert(rest.flatten()[k - first.len()] == x);
                assert(rest.flatten().contains(x));
                let g = choose|g: int| 0 <= g < rest.len() && (#[trigger] rest[g]).contains(x);
                assert(lists[g + 1] == rest[g]);
            }
        }
        if exists|g: int| 0 <= g < lists.len() && (#[trigger] lists[g]).contains(x) {
            let g = choose|g: int| 0 <= g < lists.len() && (#[trigger] lists[g]).contains(x);
            if g == 0 {
                let k = choose|k: int| 0 <= k < first.len() && first[k] == x;
                assert(flat[k] == x);
            } else {
                assert(rest[g - 1] == lists[g]);
                assert(rest.flatten().contains(x));
                let k = choose|k: int| 0 <= k < rest.flatten().len() && rest.flatten()[k] == x;
                assert(flat[first.len() + k] == x);
            }
        }
    }
}

/// A row that is read is among all rows of all steps, and each of those is one.
proof fn lemma_all_has(q: Asked, lists: Seq<Seq<Seq<Entry>>>, all: Seq<Entry>)
    requires
        lists == Seq::new(
            q.inputs.len(),
            |i: int| entry_lists(q.inputs.len(), q.inputs[i], i, q.missing, q.keys, q.values),
        ),
        all == Seq::new(q.inputs.len(), |i: int| lists[i].flatten()).flatten(),
    ensures
        forall|i: int, r: int|
            #![trigger q.inputs[i][r]]
            read_row(q, i, r) ==> all.contains(entry(i, q.inputs[i][r], r, q.keys, q.values)),
        forall|x: Entry| #[trigger]
            all.contains(x) ==> exists|i: int, r: int|
                #![trigger q.inputs[i][r]]
                read_row(q, i, r) && x == entry(i, q.inputs[i][r], r, q.keys, q.values),
{
    let tables = Seq::new(q.inputs.len(), |i: int| lists[i].flatten());
    assert forall|i: int, r: int| #![trigger q.inputs[i][r]] read_row(q, i, r) implies all.contains(
        entry(i, q.inputs[i][r], r, q.keys, q.values),
    ) by {
        let x = entry(i, q.inputs[i][r], r, q.keys, q.values);
        assert(lists[i][r] =~= seq![x]);
        assert(lists[i][r][0] == x);
        lemma_flat_has(lists[i], x);
        assert(tables[i].contains(x));
        lemma_flat_has(tables, x);
    }
    assert forall|x: Entry| #[trigger] all.contains(x) implies exists|i: int, r: int|
        #![trigger q.inputs[i][r]]
        read_row(q, i, r) && x == entry(i, q.inputs[i][r], r, q.keys, q.values) by {
        lemma_flat_has(tables, x);
        let i = choose|i: int| 0 <= i < tables.len() && (#[trigger] tables[i]).contains(x);
        lemma_flat_has(lists[i], x);
        let r = choose|r: int| 0 <= r < lists[i].len() && (#[trigger] lists[i][r]).contains(x);
        assert(read_row(q, i, r));
        let k = choose|k: int| 0 <= k < lists[i][r].len() && lists[i][r][k] == x;
        assert(x == entry(i, q.inputs[i][r], r, q.keys, q.values));
    }
}

/// Where a read row stands among the sorted ones, the row there is it, at its
/// place or, where rows have more than one, at one of them.
proof fn lemma_stands_at(q: Asked, lists: Seq<Seq<Seq<Entry>>>, all: Seq<Entry>, broken: Seq<Entry>)
    requires
        q.turn == |one: Who| opentide_semantics::sequence::turn(broken, one),
        lists == Seq::new(
            q.inputs.len(),
            |i: int| entry_lists(q.inputs.len(), q.inputs[i], i, q.missing, q.keys, q.values),
        ),
        all == Seq::new(q.inputs.len(), |i: int| lists[i].flatten()).flatten(),
        told_apart(broken),
        forall|i: int| 0 <= i < broken.len() ==> all.contains(#[trigger] broken[i]),
        forall|k: int| 0 <= k < all.len() ==> has_row(broken, (#[trigger] all[k]).who),
    ensures
        forall|i: int, a: int|
            #![trigger q.inputs[i][a]]
            read_row(q, i, a) ==> {
                let t = (q.turn)(who(q.inputs[i][a]));
                &&& 0 <= t < broken.len()
                &&& broken[t].who == who(q.inputs[i][a])
                &&& one_place_each(q) ==> broken[t].place == as_keys(
                    (q.values)(i, q.inputs[i][a].row),
                )
            },
{
    lemma_all_has(q, lists, all);
    assert forall|i: int, a: int| #![trigger q.inputs[i][a]] read_row(q, i, a) implies {
        let t = (q.turn)(who(q.inputs[i][a]));
        &&& 0 <= t < broken.len()
        &&& broken[t].who == who(q.inputs[i][a])
        &&& one_place_each(q) ==> broken[t].place == as_keys((q.values)(i, q.inputs[i][a].row))
    } by {
        let x = entry(i, q.inputs[i][a], a, q.keys, q.values);
        assert(all.contains(x));
        let k = choose|k: int| 0 <= k < all.len() && all[k] == x;
        assert(has_row(broken, all[k].who));
        let m = choose|m: int| 0 <= m < broken.len() && (#[trigger] broken[m]).who == all[k].who;
        lemma_turn(broken, m);
        let t = (q.turn)(who(q.inputs[i][a]));
        assert(t == m);
        if one_place_each(q) {
            assert(all.contains(broken[t]));
            let (g, r) = choose|g: int, r: int|
                #![trigger q.inputs[g][r]]
                read_row(q, g, r) && broken[t] == entry(g, q.inputs[g][r], r, q.keys, q.values);
            assert(who(q.inputs[g][r]) == who(q.inputs[i][a]));
        }
    }
}

/// Where each row stands among the sorted ones is an order the engine may pick.
proof fn lemma_engine_order(
    w: World,
    of: Seq<means::OrderKey>,
    q: Asked,
    lists: Seq<Seq<Seq<Entry>>>,
    all: Seq<Entry>,
    broken: Seq<Entry>,
)
    requires
        q.turn == |one: Who| opentide_semantics::sequence::turn(broken, one),
        lists == Seq::new(
            q.inputs.len(),
            |i: int| entry_lists(q.inputs.len(), q.inputs[i], i, q.missing, q.keys, q.values),
        ),
        all == Seq::new(q.inputs.len(), |i: int| lists[i].flatten()).flatten(),
        told_apart(broken),
        forall|i: int| 0 <= i < broken.len() ==> all.contains(#[trigger] broken[i]),
        forall|k: int| 0 <= k < all.len() ==> has_row(broken, (#[trigger] all[k]).who),
        forall|i: int, j: int|
            0 <= i < j < broken.len() ==> !(places(
                opentide_semantics::meaning::by(w, of),
                (#[trigger] broken[i]).place,
                (#[trigger] broken[j]).place,
                opentide_semantics::meaning::by(w, of).len(),
            ) is After),
    ensures
        is_engine_order(q, directions(w.env, of)),
{
    hide(places);
    hide(stands);
    hide(read_row);
    hide(one_place_each);
    let order = opentide_semantics::meaning::by(w, of);
    let ways = directions(w.env, of);
    assert(order.len() == of.len() && ways.len() == of.len() && forall|k: int|
        0 <= k < order.len() ==> (#[trigger] order[k]).dir == ways[k].0 && order[k].missing
            == ways[k].1) by {
        reveal(opentide_semantics::meaning::by);
    }
    lemma_stands_at(q, lists, all, broken);
    if one_place_each(q) {
        assert forall|i: int, a: int, j: int, b: int|
            #![trigger q.inputs[i][a], q.inputs[j][b]]
            read_row(q, i, a) && read_row(q, j, b) && stands(
                ways,
                as_keys((q.values)(i, q.inputs[i][a].row)),
                as_keys((q.values)(j, q.inputs[j][b].row)),
                ways.len(),
            ) is Before implies (q.turn)(who(q.inputs[i][a])) < (q.turn)(who(q.inputs[j][b])) by {
            let (s, t) = ((q.turn)(who(q.inputs[i][a])), (q.turn)(who(q.inputs[j][b])));
            let pa = as_keys((q.values)(i, q.inputs[i][a].row));
            let pb = as_keys((q.values)(j, q.inputs[j][b].row));
            assert(broken[s].place == pa && broken[t].place == pb);
            lemma_places_stand(order, ways, pa, pb, ways.len());
            lemma_places_order(order, pa, pb, pa, order.len());
            if t < s {
                assert(!(places(order, broken[t].place, broken[s].place, order.len()) is After));
            }
            if s == t {
                lemma_places_stand(order, ways, pa, pa, ways.len());
                lemma_places_order(order, pa, pa, pa, order.len());
            }
        }
    }
}

// ---- Every match
/// The rows with these numbers, under their keys.
spec fn entries_at(q: Asked, c: Seq<int>) -> Found {
    Seq::new(c.len(), |i: int| entry(i, q.inputs[i][c[i]], c[i], q.keys, q.values))
}

/// Whether a search is that of a node, and `q` what the node asks.
spec fn is_search(w: World, p: means::Plan, at: Scope, q: Asked, x: Search) -> bool {
    let of = p->Sequence_steps;
    let n = of.len();
    &&& p is Sequence
    &&& q.inputs.len() == n
    &&& reads_steps(w, of, q.inputs, x.seq.steps)
    &&& !x.seq.reuse
    &&& x.seq.ties is Pick
    &&& x.seq.in_order == q.in_order
    &&& x.seq.within == q.within
    &&& x.seq.edge == q.edge
    &&& x.seq.until is None
    &&& !x.seq.settled
    &&& x.slots == Seq::new(n, |k: int| Slot { step: k, forbid: false })
    &&& x.wanted == Seq::new(n, |i: int| i)
    &&& x.tables.len() == n
    &&& forall|i: int|
        0 <= i < n ==> (#[trigger] x.tables[i]) == entry_lists(
            n,
            q.inputs[i],
            i,
            q.missing,
            q.keys,
            q.values,
        ).flatten()
    &&& q.turn == |one: Who| opentide_semantics::sequence::turn(x.broken, one)
    &&& q.order == x.seq.order
    &&& x.at == at.part(9).part(3)
}

/// What a proof says of each step's `where`.
spec fn says_where(
    w: World,
    of: Seq<means::Step>,
    at: Scope,
    meets: spec_fn(int, Seq<Record>) -> bool,
    good: spec_fn(int, Record) -> bool,
) -> bool {
    &&& forall|i: int, here: Scope, rows: Seq<Record>|
        0 <= i < of.len() && rows.len() == i + 1 && (forall|k: int|
            0 <= k <= i ==> good(k, #[trigger] rows[k])) && here.row == rows[i] && here.of == sides(
            at.of,
            step_names(of),
            rows.take(i),
        ) && here.params == at.params && here.elements == at.elements && of[i].condition is Some
            ==> #[trigger] tells(w, of[i].condition->Some_0, here, meets(i, rows))
    &&& forall|i: int, rows: Seq<Record>|
        0 <= i < of.len() && (#[trigger] of[i]).condition is None ==> #[trigger] meets(i, rows)
}

/// The scope of a step's `where` has the rows found so far as its sides.
proof fn lemma_beside(x: Search, at: Scope, found: Found, names: Seq<Text>)
    requires
        found.len() <= x.wanted.len(),
        forall|i: int|
            0 <= i < found.len() ==> x.seq.steps[x.slots[#[trigger] x.wanted[i]].step].name
                == names[i],
    ensures
        beside(x, at, found) == (Scope {
            of: sides(at.of, names, found.map_values(|e: Entry| e.tuple.row)),
            ..at
        }),
    decreases found.len(),
{
    let rows = found.map_values(|e: Entry| e.tuple.row);
    if found.len() > 0 {
        let i = found.len() - 1;
        let front = found.drop_last();
        lemma_beside(x, at, front, names);
        assert(front.map_values(|e: Entry| e.tuple.row) =~= rows.drop_last());
        assert(x.seq.steps[x.slots[x.wanted[i]].step].name == names[i]);
    }
}

/// A match so far is one of each shorter part, and one more row makes a match when
/// that row meets the others.
proof fn lemma_match_push(q: Asked, c: Seq<int>, r: int)
    requires
        is_match(q, c),
    ensures
        is_match(q, c.push(r)) <==> {
            let n = c.len() as int;
            let t = q.inputs[n][r];
            let rows = rows_at(q, c);
            &&& is_read(q.missing, (q.keys)(n, t.row))
            &&& forall|i: int|
                0 <= i < n ==> {
                    &&& as_keys((q.keys)(i, (#[trigger] rows[i]).row)) == as_keys(
                        (q.keys)(n, t.row),
                    )
                    &&& who(rows[i]) != who(t)
                    &&& close(time_at(q, i, rows[i]), time_at(q, n, t), q.within, q.edge)
                }
            &&& q.in_order && n > 0 ==> ahead(q, n - 1, rows[n - 1], n, t)
            &&& (q.meets)(n, records(rows.push(t)))
        },
{
    let n = c.len() as int;
    let t = q.inputs[n][r];
    let rows = rows_at(q, c);
    let more = c.push(r);
    let all = rows_at(q, more);
    assert(all =~= rows.push(t));
    assert forall|i: int| 0 <= i < n implies #[trigger] all[i] == rows[i] && all.take(i + 1)
        == rows.take(i + 1) by {
        assert(all.take(i + 1) =~= rows.take(i + 1));
    }
    assert(all[n] == t);
    assert(all.take(n + 1) =~= rows.push(t));
    if is_match(q, more) {
        assert forall|i: int| 0 <= i < n implies {
            &&& as_keys((q.keys)(i, (#[trigger] rows[i]).row)) == as_keys((q.keys)(n, t.row))
            &&& who(rows[i]) != who(t)
            &&& close(time_at(q, i, rows[i]), time_at(q, n, t), q.within, q.edge)
        } by {
            assert(all[i] == rows[i]);
        }
        assert(is_read(q.missing, (q.keys)(n, all[n].row)));
        if q.in_order && n > 0 {
            assert(all[n - 1] == rows[n - 1]);
            assert(ahead(q, n - 1, all[n - 1], n, all[n]));
        }
        assert((q.meets)(n, records(all.take(n + 1))));
    } else if is_read(q.missing, (q.keys)(n, t.row)) && (forall|i: int|
        0 <= i < n ==> {
            &&& as_keys((q.keys)(i, (#[trigger] rows[i]).row)) == as_keys((q.keys)(n, t.row))
            &&& who(rows[i]) != who(t)
            &&& close(time_at(q, i, rows[i]), time_at(q, n, t), q.within, q.edge)
        }) && (q.in_order && n > 0 ==> ahead(q, n - 1, rows[n - 1], n, t)) && (q.meets)(
        n,
        records(rows.push(t)),
    ) {
        assert forall|i: int| 0 <= i < more.len() implies is_read(
            q.missing,
            (q.keys)(i, (#[trigger] all[i]).row),
        ) by {
            if i < n {
                assert(all[i] == rows[i]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < more.len() implies {
            &&& as_keys((q.keys)(i, (#[trigger] all[i]).row)) == as_keys(
                (q.keys)(j, (#[trigger] all[j]).row),
            )
            &&& who(all[i]) != who(all[j])
            &&& close(time_at(q, i, all[i]), time_at(q, j, all[j]), q.within, q.edge)
        } by {
            assert(all[i] == rows[i]);
            if j < n {
                assert(all[j] == rows[j]);
            }
        }
        if q.in_order {
            assert forall|i: int| 0 < i < more.len() implies ahead(
                q,
                i - 1,
                all[i - 1],
                i,
                #[trigger] all[i],
            ) by {
                assert(all[i - 1] == rows[i - 1]);
                if i < n {
                    assert(all[i] == rows[i]);
                }
            }
        }
        assert forall|i: int| 0 <= i < more.len() implies #[trigger] (q.meets)(
            i,
            records(all.take(i + 1)),
        ) by {
            if i < n {
                assert(all.take(i + 1) == rows.take(i + 1)) by {
                    assert(all[i] == rows[i]);
                }
            }
        }
        assert(is_match(q, more));
    }
}

/// Every row that may be the next of a match, as the engine finds it.
proof fn lemma_next(
    w: World,
    p: means::Plan,
    at: Scope,
    q: Asked,
    x: Search,
    good: spec_fn(int, Record) -> bool,
    c: Seq<int>,
    r: int,
)
    requires
        is_search(w, p, at, q, x),
        says_where(w, p->Sequence_steps, at, q.meets, good),
        forall|i: int, r: int|
            0 <= i < q.inputs.len() && 0 <= r < q.inputs[i].len() ==> good(
                i,
                (#[trigger] q.inputs[i][r]).row,
            ),
        is_match(q, c),
        c.len() < q.inputs.len(),
        forall|i: int| 0 <= i < c.len() ==> 0 <= #[trigger] c[i] < q.inputs[i].len(),
        read_row(q, c.len() as int, r),
    ensures
        ({
            let n = c.len() as int;
            let row = entry(n, q.inputs[n][r], r, q.keys, q.values);
            let found = entries_at(q, c);
            &&& is_match(q, c.push(r)) ==> extends(x, found, row) && fits(x, n, row, found) == Ok::<
                bool,
                Stop,
            >(true)
            &&& !is_match(q, c.push(r)) && extends(x, found, row) ==> fits(x, n, row, found)
                == Ok::<bool, Stop>(false)
        }),
{
    let of = p->Sequence_steps;
    let n = c.len() as int;
    let t = q.inputs[n][r];
    let row = entry(n, t, r, q.keys, q.values);
    let found = entries_at(q, c);
    let rows = rows_at(q, c);
    lemma_match_push(q, c, r);
    assert(x.wanted[n] == n);
    assert(x.slots[n] == (Slot { step: n, forbid: false }));
    assert forall|i: int| 0 <= i < n implies {
        &&& #[trigger] found[i] == entry(i, rows[i], c[i], q.keys, q.values)
        &&& x.wanted[i] == i
        &&& x.slots[x.wanted[i]].step == i
    } by {
        assert(x.wanted[i] == i);
    }
    // Keys are one exactly when their values are.
    assert forall|i: int| 0 <= i < n implies ((#[trigger] found[i]).key == row.key <==> as_keys(
        (q.keys)(i, rows[i].row),
    ) == as_keys((q.keys)(n, t.row))) by {
        lemma_ones((q.keys)(i, rows[i].row));
        lemma_ones((q.keys)(n, t.row));
    }
    let met = forall|i: int|
        0 <= i < n ==> {
            &&& as_keys((q.keys)(i, (#[trigger] rows[i]).row)) == as_keys((q.keys)(n, t.row))
            &&& who(rows[i]) != who(t)
            &&& close(time_at(q, i, rows[i]), time_at(q, n, t), q.within, q.edge)
        };
    let ordered = q.in_order && n > 0 ==> ahead(q, n - 1, rows[n - 1], n, t);
    assert(extends(x, found, row) <==> met && ordered) by {
        assert(found.len() == n);
        if n > 0 {
            assert(found[n - 1] == entry(n - 1, rows[n - 1], c[n - 1], q.keys, q.values));
            assert(before(x, x.seq.ties, found[n - 1], row) <==> ahead(
                q,
                n - 1,
                rows[n - 1],
                n,
                t,
            ));
        }
        if met && ordered {
            assert forall|i: int| 0 <= i < n implies {
                let other = #[trigger] found[i];
                &&& other.key == row.key
                &&& near(other, row, x.seq.within, x.seq.edge)
                &&& other.who != row.who
                &&& x.slots[x.wanted[i]].step != n
            } by {
                assert(who(rows[i]) != who(t));
            }
        }
        if extends(x, found, row) {
            assert forall|i: int| 0 <= i < n implies {
                &&& as_keys((q.keys)(i, (#[trigger] rows[i]).row)) == as_keys((q.keys)(n, t.row))
                &&& who(rows[i]) != who(t)
                &&& close(time_at(q, i, rows[i]), time_at(q, n, t), q.within, q.edge)
            } by {
                assert(found[i].key == row.key);
            }
        }
    }
    let reads = records(rows.push(t));
    let step = x.seq.steps[n];
    assert(reads_step(w, of[n], q.inputs[n], step));
    assert(reads.len() == n + 1);
    assert forall|k: int| 0 <= k <= n implies good(k, #[trigger] reads[k]) by {
        if k < n {
            assert(reads[k] == q.inputs[k][c[k]].row);
        } else {
            assert(reads[k] == q.inputs[n][r].row);
        }
    }
    if of[n].condition is Some {
        let cond = of[n].condition->Some_0;
        let says = step.condition->Some_0;
        let here = x.at.part(n as nat);
        let on = here.on(row.nth, row.tuple.row);
        assert forall|i: int|
            0 <= i < found.len() implies x.seq.steps[x.slots[#[trigger] x.wanted[i]].step].name
            == step_names(of)[i] by {
            assert(reads_step(w, of[i], q.inputs[i], x.seq.steps[i]));
        }
        lemma_beside(x, on, found, step_names(of));
        let there = beside(x, on, found);
        assert(found.map_values(|e: Entry| e.tuple.row) =~= reads.take(n));
        assert(tells(w, cond, there, (q.meets)(n, reads)));
        reveal(tells);
        assert(alike(there, there));
        assert(says(there) == pred(w, cond, there));
    } else {
        assert((q.meets)(n, reads)) by {
            assert(of[n].condition is None);
        }
    }
}

/// A list of one value is that value as a key.
proof fn lemma_one_key_of(v: Value)
    ensures
        key(one(v)) == key(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_key_of(items[0]);
        }
    }
}

/// The same of the values of a key.
proof fn lemma_ones(values: Seq<Value>)
    ensures
        as_keys(values.map_values(|v: Value| one(v))) == as_keys(values),
{
    let ones = values.map_values(|v: Value| one(v));
    assert forall|i: int| 0 <= i < values.len() implies #[trigger] as_keys(ones)[i] == as_keys(
        values,
    )[i] by {
        lemma_one_key_of(values[i]);
    }
    assert(as_keys(ones) =~= as_keys(values));
}

/// A row of a step's table gives its matches, or none where it is not read: the
/// rows that are read, one after the other, give the matches of each.
proof fn lemma_over_read(
    lists: Seq<Seq<Entry>>,
    h: spec_fn(int) -> Fate<Seq<Found>>,
    of: Seq<Seq<Found>>,
    n: nat,
)
    requires
        n <= lists.len(),
        lists.len() == of.len(),
        forall|r: int|
            0 <= r < lists.len() ==> (#[trigger] lists[r]).len() <= 1 && (lists[r].len() == 0
                ==> of[r].len() == 0),
        forall|r: int, k: int|
            #![trigger lists.take(r), h(k)]
            0 <= r < lists.len() && lists[r].len() == 1 && k == lists.take(r).flatten().len() ==> h(
                k,
            ) == Ok::<Seq<Found>, Stop>(of[r]),
    ensures
        each_row(lists.take(n as int).flatten().len(), h) == Ok::<Seq<Found>, Stop>(
            of.take(n as int).flatten(),
        ),
    decreases n,
{
    if n == 0 {
        assert(lists.take(0) =~= Seq::<Seq<Entry>>::empty());
        assert(of.take(0) =~= Seq::<Seq<Found>>::empty());
    } else {
        let r = n - 1;
        lemma_over_read(lists, h, of, r as nat);
        lists.take(r).lemma_flatten_push(lists[r]);
        of.take(r).lemma_flatten_push(of[r]);
        assert(lists.take(n as int) =~= lists.take(r).push(lists[r]));
        assert(of.take(n as int) =~= of.take(r).push(of[r]));
        let len = lists.take(r).flatten().len();
        assert(lists[r].len() <= 1);
        if lists[r].len() == 1 {
            assert(h(len as int) == Ok::<Seq<Found>, Stop>(of[r]));
        } else {
            assert(of[r] =~= Seq::<Found>::empty());
            assert(of.take(r).flatten() + of[r] =~= of.take(r).flatten());
        }
    }
}

/// Where the row of each number stands in the flattened lists.
proof fn lemma_at_read(lists: Seq<Seq<Entry>>, r: int)
    requires
        0 <= r < lists.len(),
        lists[r].len() == 1,
    ensures
        lists.take(r).flatten().len() < lists.flatten().len(),
        lists.flatten()[lists.take(r).flatten().len() as int] == lists[r][0],
{
    let (front, back) = (lists.take(r), lists.skip(r));
    assert(front + back =~= lists);
    lemma_flat_two(front, back);
    assert(back.first() == lists[r]);
    assert(back.flatten() == back.first() + back.drop_first().flatten());
    assert(lists.flatten()[front.flatten().len() as int] == back.flatten()[0]);
}

/// Two lists of lists flatten one after the other.
proof fn lemma_flat_two<T>(a: Seq<Seq<T>>, b: Seq<Seq<T>>)
    ensures
        (a + b).flatten() == a.flatten() + b.flatten(),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(b.flatten() =~= Seq::<T>::empty());
        assert(a.flatten() + Seq::<T>::empty() =~= a.flatten());
    } else {
        let (front, last) = (b.drop_last(), b.last());
        lemma_flat_two(a, front);
        assert(a + b =~= (a + front).push(last));
        assert(b =~= front.push(last));
        (a + front).lemma_flatten_push(last);
        front.lemma_flatten_push(last);
        assert(a.flatten() + front.flatten() + last =~= a.flatten() + (front.flatten() + last));
    }
}

// algebra: replace with algebra::seqs::lemma_filter_flatten, PR 4, once it is in (the plan's statement, a copy here)
/// What passes a test among the parts of flattened lists, each made into another.
proof fn lemma_flat_passing<T, U>(
    parts: Seq<Seq<T>>,
    passes: spec_fn(T) -> bool,
    made: spec_fn(T) -> U,
)
    ensures
        parts.flatten().filter(passes).map_values(made) == Seq::new(
            parts.len(),
            |i: int| parts[i].filter(passes).map_values(made),
        ).flatten(),
    decreases parts.len(),
{
    let whole = Seq::new(parts.len(), |i: int| parts[i].filter(passes).map_values(made));
    if parts.len() == 0 {
        reveal(Seq::filter);
        assert(parts.flatten() =~= Seq::<T>::empty());
        assert(whole =~= Seq::<Seq<U>>::empty());
        assert(parts.flatten().filter(passes).map_values(made) =~= Seq::<U>::empty());
    } else {
        let (front, last) = (parts.drop_last(), parts.last());
        lemma_flat_passing(front, passes, made);
        assert(parts =~= front.push(last));
        front.lemma_flatten_push(last);
        Seq::filter_distributes_over_add(front.flatten(), last, passes);
        let before = Seq::new(front.len(), |i: int| front[i].filter(passes).map_values(made));
        assert(whole =~= before.push(last.filter(passes).map_values(made)));
        before.lemma_flatten_push(last.filter(passes).map_values(made));
        assert((front.flatten().filter(passes) + last.filter(passes)).map_values(made)
            =~= front.flatten().filter(passes).map_values(made) + last.filter(passes).map_values(
            made,
        ));
    }
}

/// Where no choice from here on is a match, the filter leaves none.
proof fn lemma_none_after(q: Asked, sizes: Seq<nat>, c: Seq<int>)
    requires
        !is_match(q, c),
        sizes.len() == q.inputs.len(),
    ensures
        every_choice_after(sizes, c).filter(|d: Seq<int>| is_match(q, d)) == Seq::<
            Seq<int>,
        >::empty(),
    decreases sizes.len() - c.len(),
{
    let passes = |d: Seq<int>| is_match(q, d);
    reveal(Seq::filter);
    if c.len() >= sizes.len() {
        assert(seq![c].drop_last() =~= Seq::<Seq<int>>::empty());
        reveal_with_fuel(Seq::filter, 2);
        assert(seq![c].filter(passes) =~= Seq::<Seq<int>>::empty());
    } else {
        let parts = choice_parts(sizes, c);
        lemma_choice_step(sizes, c);
        let same = |d: Seq<int>| d;
        lemma_flat_passing(parts, passes, same);
        let left = Seq::new(parts.len(), |i: int| parts[i].filter(passes).map_values(same));
        assert forall|r: int| 0 <= r < parts.len() implies (#[trigger] left[r]).len() == 0 by {
            if is_match(q, c.push(r)) {
                lemma_match_front(q, c, r);
            }
            lemma_none_after(q, sizes, c.push(r));
        }
        lemma_flat_empty(left);
        assert(every_choice_after(sizes, c).filter(passes).map_values(same) =~= every_choice_after(
            sizes,
            c,
        ).filter(passes));
    }
}

/// Lists with nothing flatten to nothing.
proof fn lemma_flat_empty<T>(lists: Seq<Seq<T>>)
    requires
        forall|r: int| 0 <= r < lists.len() ==> (#[trigger] lists[r]).len() == 0,
    ensures
        lists.flatten() == Seq::<T>::empty(),
    decreases lists.len(),
{
    if lists.len() == 0 {
        assert(lists.flatten() =~= Seq::<T>::empty());
    } else {
        let rest = lists.drop_first();
        assert forall|r: int| 0 <= r < rest.len() implies (#[trigger] rest[r]).len() == 0 by {
            assert(rest[r] == lists[r + 1]);
        }
        lemma_flat_empty(rest);
        assert(lists[0].len() == 0);
        assert(lists.flatten() =~= Seq::<T>::empty());
    }
}

/// A match without its last row is one.
proof fn lemma_match_front(q: Asked, c: Seq<int>, r: int)
    requires
        is_match(q, c.push(r)),
    ensures
        is_match(q, c),
{
    let rows = rows_at(q, c);
    let all = rows_at(q, c.push(r));
    assert(rows =~= all.drop_last());
    assert forall|i: int| 0 <= i < c.len() implies #[trigger] rows[i] == all[i] by {}
    assert forall|i: int| 0 <= i < c.len() implies is_read(
        q.missing,
        (q.keys)(i, (#[trigger] rows[i]).row),
    ) by {
        assert(rows[i] == all[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < c.len() implies {
        &&& as_keys((q.keys)(i, (#[trigger] rows[i]).row)) == as_keys(
            (q.keys)(j, (#[trigger] rows[j]).row),
        )
        &&& who(rows[i]) != who(rows[j])
        &&& close(time_at(q, i, rows[i]), time_at(q, j, rows[j]), q.within, q.edge)
    } by {
        assert(rows[i] == all[i]);
        assert(rows[j] == all[j]);
    }
    if q.in_order {
        assert forall|i: int| 0 < i < c.len() implies ahead(
            q,
            i - 1,
            rows[i - 1],
            i,
            #[trigger] rows[i],
        ) by {
            assert(rows[i - 1] == all[i - 1]);
            assert(rows[i] == all[i]);
        }
    }
    assert forall|i: int| 0 <= i < c.len() implies #[trigger] (q.meets)(
        i,
        records(rows.take(i + 1)),
    ) by {
        assert(rows.take(i + 1) =~= all.take(i + 1));
    }
}

/// A match of every step is one occurrence.
proof fn lemma_every_done(w: World, p: means::Plan, at: Scope, q: Asked, x: Search, c: Seq<int>)
    requires
        is_search(w, p, at, q, x),
        q.inputs.len() > 0,
        is_match(q, c),
        c.len() == q.inputs.len(),
    ensures
        every(x, entries_at(q, c)) == Ok::<Seq<Found>, Stop>(
            every_choice_after(sizes_of(q.inputs), c).filter(
                |d: Seq<int>| is_match(q, d),
            ).map_values(|d: Seq<int>| entries_at(q, d)),
        ),
{
    hide(is_match);
    let n = q.inputs.len();
    let found = entries_at(q, c);
    let passes = |d: Seq<int>| is_match(q, d);
    let made = |d: Seq<int>| entries_at(q, d);
    assert(x.wanted.len() == n);
    assert(found.len() == n);
    assert(every_choice_after(sizes_of(q.inputs), c) == seq![c]);
    reveal_with_fuel(Seq::filter, 2);
    assert(seq![c].drop_last() =~= Seq::<Seq<int>>::empty());
    assert(seq![c].filter(passes) =~= seq![c]);
    assert(seq![c].map_values(made) =~= seq![found]);
    assert(x.slots.len() == n);
    lemma_none_forbidden(x, found, x.slots.len());
    assert(!cut_off(x, found));
    assert(has_settled(x, found));
    assert(allowed(x, found) == Ok::<bool, Stop>(true));
}

/// What one row of the next step's table gives, where the matches with it are
/// known.
proof fn lemma_every_row(
    w: World,
    p: means::Plan,
    at: Scope,
    q: Asked,
    x: Search,
    good: spec_fn(int, Record) -> bool,
    c: Seq<int>,
    r: int,
)
    requires
        is_search(w, p, at, q, x),
        says_where(w, p->Sequence_steps, at, q.meets, good),
        forall|i: int, r: int|
            0 <= i < q.inputs.len() && 0 <= r < q.inputs[i].len() ==> good(
                i,
                (#[trigger] q.inputs[i][r]).row,
            ),
        is_match(q, c),
        c.len() < q.inputs.len(),
        forall|i: int| 0 <= i < c.len() ==> 0 <= #[trigger] c[i] < q.inputs[i].len(),
        read_row(q, c.len() as int, r),
        is_match(q, c.push(r)) ==> every(x, entries_at(q, c.push(r))) == Ok::<Seq<Found>, Stop>(
            every_choice_after(sizes_of(q.inputs), c.push(r)).filter(
                |d: Seq<int>| is_match(q, d),
            ).map_values(|d: Seq<int>| entries_at(q, d)),
        ),
    ensures
        ({
            let k = c.len() as int;
            let row = entry(k, q.inputs[k][r], r, q.keys, q.values);
            let found = entries_at(q, c);
            let out = every_choice_after(sizes_of(q.inputs), c.push(r)).filter(
                |d: Seq<int>| is_match(q, d),
            ).map_values(|d: Seq<int>| entries_at(q, d));
            if !extends(x, found, row) {
                out == Seq::<Found>::empty()
            } else {
                match fits(x, k, row, found) {
                    Err(_) => false,
                    Ok(false) => out == Seq::<Found>::empty(),
                    Ok(true) => every(x, found.push(row)) == Ok::<Seq<Found>, Stop>(out),
                }
            }
        }),
{
    hide(is_match);
    hide(extends);
    hide(fits);
    hide(every);
    let k = c.len() as int;
    let row = entry(k, q.inputs[k][r], r, q.keys, q.values);
    let found = entries_at(q, c);
    lemma_next(w, p, at, q, x, good, c, r);
    if is_match(q, c.push(r)) {
        assert(entries_at(q, c.push(r)) =~= found.push(row));
    } else {
        lemma_none_after(q, sizes_of(q.inputs), c.push(r));
        let passes = |d: Seq<int>| is_match(q, d);
        let made = |d: Seq<int>| entries_at(q, d);
        assert(every_choice_after(sizes_of(q.inputs), c.push(r)).filter(passes).map_values(made)
            =~= Seq::<Found>::empty());
    }
}

/// The matches that the engine finds from a match so far.
proof fn lemma_every(
    w: World,
    p: means::Plan,
    at: Scope,
    q: Asked,
    x: Search,
    good: spec_fn(int, Record) -> bool,
    c: Seq<int>,
)
    requires
        is_search(w, p, at, q, x),
        says_where(w, p->Sequence_steps, at, q.meets, good),
        q.inputs.len() > 0,
        forall|i: int, r: int|
            0 <= i < q.inputs.len() && 0 <= r < q.inputs[i].len() ==> good(
                i,
                (#[trigger] q.inputs[i][r]).row,
            ),
        is_match(q, c),
        c.len() <= q.inputs.len(),
        forall|i: int| 0 <= i < c.len() ==> 0 <= #[trigger] c[i] < q.inputs[i].len(),
    ensures
        every(x, entries_at(q, c)) == Ok::<Seq<Found>, Stop>(
            every_choice_after(sizes_of(q.inputs), c).filter(
                |d: Seq<int>| is_match(q, d),
            ).map_values(|d: Seq<int>| entries_at(q, d)),
        ),
    decreases q.inputs.len() - c.len(),
{
    let n = q.inputs.len();
    if c.len() >= n {
        lemma_every_done(w, p, at, q, x, c);
    } else {
        let k = c.len() as int;
        let found = entries_at(q, c);
        let sizes = sizes_of(q.inputs);
        let passes = |d: Seq<int>| is_match(q, d);
        let made = |d: Seq<int>| entries_at(q, d);
        assert(x.wanted[k] == k);
        assert(x.slots[k].step == k);
        let rows = x.tables[k];
        let lists = entry_lists(n, q.inputs[k], k, q.missing, q.keys, q.values);
        assert(rows == lists.flatten());
        let h = |i: int|
            if !extends(x, found, rows[i]) {
                Ok(Seq::empty())
            } else {
                match fits(x, k, rows[i], found) {
                    Err(stop) => Err(stop),
                    Ok(false) => Ok(Seq::empty()),
                    Ok(true) => every(x, found.push(rows[i])),
                }
            };
        let parts = choice_parts(sizes, c);
        let out = Seq::new(parts.len(), |r: int| parts[r].filter(passes).map_values(made));
        assert(sizes[k] == q.inputs[k].len());
        assert(lists.len() == out.len());
        assert forall|r: int| 0 <= r < lists.len() implies (#[trigger] lists[r]).len() <= 1 && (
        lists[r].len() == 0 ==> out[r].len() == 0) by {
            if lists[r].len() == 0 {
                assert(!is_read(q.missing, (q.keys)(k, q.inputs[k][r].row)));
                lemma_match_push(q, c, r);
                lemma_none_after(q, sizes, c.push(r));
            }
        }
        assert forall|r: int, i: int|
            #![trigger lists.take(r), h(i)]
            0 <= r < lists.len() && lists[r].len() == 1 && i == lists.take(
                r,
            ).flatten().len() implies h(i) == Ok::<Seq<Found>, Stop>(out[r]) by {
            lemma_at_read(lists, r);
            assert(read_row(q, k, r));
            assert(rows[i] == entry(k, q.inputs[k][r], r, q.keys, q.values));
            assert forall|j: int| 0 <= j < c.push(r).len() implies 0 <= #[trigger] c.push(r)[j]
                < q.inputs[j].len() by {
                if j < c.len() {
                    assert(c.push(r)[j] == c[j]);
                }
            }
            if is_match(q, c.push(r)) {
                lemma_every(w, p, at, q, x, good, c.push(r));
            }
            lemma_every_row(w, p, at, q, x, good, c, r);
        }
        lemma_over_read(lists, h, out, lists.len());
        assert(lists.take(lists.len() as int) =~= lists);
        assert(out.take(lists.len() as int) =~= out);
        lemma_flat_passing(parts, passes, made);
        lemma_choice_step(sizes, c);
        lemma_every_unfolds(x, found, k, h);
    }
}

/// The search from rows of fewer than every step goes through the next step's rows.
proof fn lemma_every_unfolds(x: Search, found: Found, k: int, h: spec_fn(int) -> Fate<Seq<Found>>)
    requires
        found.len() < x.wanted.len(),
        k == x.slots[x.wanted[found.len() as int]].step,
        forall|i: int|
            #![trigger h(i)]
            h(i) == if !extends(x, found, x.tables[k][i]) {
                Ok(Seq::empty())
            } else {
                match fits(x, k, x.tables[k][i], found) {
                    Err(stop) => Err(stop),
                    Ok(false) => Ok(Seq::empty()),
                    Ok(true) => every(x, found.push(x.tables[k][i])),
                }
            },
    ensures
        every(x, found) == each_row(x.tables[k].len(), h),
{
    let rows = x.tables[k];
    let g = |i: int|
        if !extends(x, found, rows[i]) {
            Ok(Seq::empty())
        } else {
            match fits(x, k, rows[i], found) {
                Err(stop) => Err(stop),
                Ok(false) => Ok(Seq::empty()),
                Ok(true) => every(x, found.push(rows[i])),
            }
        };
    broadcast use each_row_same;

    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] g(i) == h(i) by {}
    assert(every(x, found) == each_row(rows.len(), h));
}

/// With nothing forbidden, nothing is in the way.
proof fn lemma_none_forbidden(x: Search, found: Found, k: nat)
    requires
        k <= x.slots.len(),
        forall|i: int| 0 <= i < x.slots.len() ==> !(#[trigger] x.slots[i]).forbid,
    ensures
        none_forbidden(x, found, k) == Ok::<bool, Stop>(true),
    decreases k,
{
    if k > 0 {
        lemma_none_forbidden(x, found, (k - 1) as nat);
        assert(!x.slots[k - 1].forbid);
    }
}

/// The slots of steps that each stand once, none forbidden.
proof fn lemma_slots(s: SequenceOf, n: nat)
    requires
        n <= s.steps.len(),
        n <= s.times.len(),
        forall|i: int| 0 <= i < n ==> !(#[trigger] s.steps[i]).forbid && s.times[i] == 1,
    ensures
        slots(s, n) == Seq::new(n, |k: int| Slot { step: k, forbid: false }),
    decreases n,
{
    if n > 0 {
        let i = (n - 1) as nat;
        lemma_slots(s, i);
        assert(!s.steps[i as int].forbid);
        assert(slots(s, n) =~= Seq::new(n, |k: int| Slot { step: k, forbid: false }));
    } else {
        assert(slots(s, n) =~= Seq::new(n, |k: int| Slot { step: k, forbid: false }));
    }
}

// algebra: replace with algebra::seqs::lemma_filter_all, PR 4, once it is in (the plan's statement, a copy here)
/// Where each passes, a filter leaves all.
pub proof fn lemma_all_stay<T>(of: Seq<T>, passes: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> passes(#[trigger] of[i]),
    ensures
        of.filter(passes) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies passes(#[trigger] rest[i]) by {
            assert(rest[i] == of[i]);
        }
        lemma_all_stay(rest, passes);
        assert(passes(of[of.len() - 1]));
        assert(rest.push(of.last()) =~= of);
    }
}

/// Each match the filter leaves has a row of each step, of its table.
proof fn lemma_matches_long(sizes: Seq<nat>, c: Seq<int>, m: int, q: Asked)
    requires
        c.len() <= sizes.len(),
        forall|i: int| 0 <= i < c.len() ==> 0 <= #[trigger] c[i] < sizes[i],
        0 <= m < every_choice_after(sizes, c).filter(|d: Seq<int>| is_match(q, d)).len(),
    ensures
        ({
            let d = every_choice_after(sizes, c).filter(|d: Seq<int>| is_match(q, d))[m];
            &&& d.len() == sizes.len()
            &&& is_match(q, d)
            &&& forall|i: int| 0 <= i < d.len() ==> 0 <= #[trigger] d[i] < sizes[i]
        }),
{
    let passes = |d: Seq<int>| is_match(q, d);
    let all = every_choice_after(sizes, c);
    let d = all.filter(passes)[m];
    all.lemma_filter_pred(passes, m);
    assert(all.filter(passes).contains(d));
    all.lemma_filter_contains_rev(passes, d);
    lemma_choice(sizes, c, d);
}

/// The ways to go on, by the next number.
spec fn choice_parts(sizes: Seq<nat>, c: Seq<int>) -> Seq<Seq<Seq<int>>> {
    Seq::new(sizes[c.len() as int], |r: int| every_choice_after(sizes, c.push(r)))
}

/// The ways to go on are those of each next number in turn.
proof fn lemma_choice_step(sizes: Seq<nat>, c: Seq<int>)
    requires
        c.len() < sizes.len(),
    ensures
        every_choice_after(sizes, c) == choice_parts(sizes, c).flatten(),
{
    let parts = choice_parts(sizes, c);
    lemma_choices_below(sizes, c, parts.len());
    assert(parts.take(parts.len() as int) =~= parts);
}

/// The same for the numbers below `n`.
proof fn lemma_choices_below(sizes: Seq<nat>, c: Seq<int>, n: nat)
    requires
        c.len() < sizes.len(),
        n <= sizes[c.len() as int],
    ensures
        choices_below(sizes, c, n) == choice_parts(sizes, c).take(n as int).flatten(),
    decreases n,
{
    let parts = choice_parts(sizes, c);
    if n == 0 {
        assert(parts.take(0) =~= Seq::<Seq<Seq<int>>>::empty());
    } else {
        let k = (n - 1) as nat;
        lemma_choices_below(sizes, c, k);
        parts.take(k as int).lemma_flatten_push(parts[k as int]);
        assert(parts.take(n as int) =~= parts.take(k as int).push(parts[k as int]));
    }
}

/// What stands among the ways to go on is one row number of each table.
proof fn lemma_choice(sizes: Seq<nat>, c: Seq<int>, d: Seq<int>)
    requires
        c.len() <= sizes.len(),
        forall|i: int| 0 <= i < c.len() ==> 0 <= #[trigger] c[i] < sizes[i],
        every_choice_after(sizes, c).contains(d),
    ensures
        d.len() == sizes.len(),
        forall|i: int| 0 <= i < d.len() ==> 0 <= #[trigger] d[i] < sizes[i],
    decreases sizes.len() - c.len(),
{
    if c.len() >= sizes.len() {
        let k = choose|k: int| 0 <= k < seq![c].len() && seq![c][k] == d;
        assert(d == c);
    } else {
        let n = c.len() as int;
        let parts = choice_parts(sizes, c);
        lemma_choice_step(sizes, c);
        lemma_flat_has(parts, d);
        let r = choose|r: int| 0 <= r < parts.len() && (#[trigger] parts[r]).contains(d);
        assert forall|i: int| 0 <= i < c.push(r).len() implies 0 <= #[trigger] c.push(r)[i]
            < sizes[i] by {
            if i < n {
                assert(c.push(r)[i] == c[i]);
            }
        }
        lemma_choice(sizes, c.push(r), d);
    }
}

/// [`every_choice`] has each way to take one row number of each table, and nothing
/// else.
pub proof fn lemma_every_choice(sizes: Seq<nat>, d: Seq<int>)
    ensures
        every_choice(sizes).contains(d) <==> d.len() == sizes.len() && forall|i: int|
            0 <= i < d.len() ==> 0 <= #[trigger] d[i] < sizes[i],
{
    if every_choice(sizes).contains(d) {
        lemma_choice(sizes, Seq::empty(), d);
    }
    if d.len() == sizes.len() && forall|i: int|
        0 <= i < d.len() ==> 0 <= #[trigger] d[i] < sizes[i] {
        assert(d.take(0) =~= Seq::<int>::empty());
        lemma_choice_there(sizes, d, 0);
    }
}

/// A choice is among the ways to go on from each of its beginnings.
proof fn lemma_choice_there(sizes: Seq<nat>, d: Seq<int>, n: int)
    requires
        0 <= n <= d.len(),
        d.len() == sizes.len(),
        forall|i: int| 0 <= i < d.len() ==> 0 <= #[trigger] d[i] < sizes[i],
    ensures
        every_choice_after(sizes, d.take(n)).contains(d),
    decreases d.len() - n,
{
    let c = d.take(n);
    if n == d.len() {
        assert(c =~= d);
        assert(seq![c][0] == d);
    } else {
        let parts = choice_parts(sizes, c);
        lemma_choice_step(sizes, c);
        lemma_choice_there(sizes, d, n + 1);
        assert(c.push(d[n]) =~= d.take(n + 1));
        assert(0 <= d[n] < sizes[n]);
        assert(parts[d[n]].contains(d));
        lemma_flat_has(parts, d);
    }
}

/// The row of an occurrence is that of its match.
proof fn lemma_match_row(w: World, p: means::Plan, at: Scope, q: Asked, x: Search, c: Seq<int>)
    requires
        is_search(w, p, at, q, x),
        c.len() == q.inputs.len(),
        c.len() > 0,
    ensures
        ({
            let f = entries_at(q, c);
            let n = q.inputs.len();
            match_row(step_names(p->Sequence_steps), q, c) == (Tuple {
                row: with(
                    with(output(x, f, n), "first"@, end_of(x, x.seq.ties, f, false).at),
                    "last"@,
                    end_of(x, x.seq.ties, f, true).at,
                ),
                behind: behind(f.map_values(|r: Entry| r.tuple)),
            })
        }),
{
    let f = entries_at(q, c);
    let n = q.inputs.len();
    let rows = rows_at(q, c);
    let names = step_names(p->Sequence_steps);
    assert(f.map_values(|r: Entry| r.tuple) =~= rows);
    lemma_output(w, p, at, q, x, c, n);
    assert(rows.take(n as int) =~= rows);
    assert(f.take(n as int) =~= f);
    lemma_end_of(w, p, at, q, x, c, false, n);
    lemma_end_of(w, p, at, q, x, c, true, n);
    let first = end_at(q, c, false, n);
    let last = end_at(q, c, true, n);
    assert(f[first].at == time_at(q, first, rows[first]));
    assert(f[last].at == time_at(q, last, rows[last]));
}

/// The first or last of the first `k` rows of a match, in the order, as the node finds it.
proof fn lemma_end_of(
    w: World,
    p: means::Plan,
    at: Scope,
    q: Asked,
    x: Search,
    c: Seq<int>,
    latest: bool,
    k: nat,
)
    requires
        is_search(w, p, at, q, x),
        c.len() == q.inputs.len(),
        1 <= k <= c.len(),
    ensures
        0 <= end_at(q, c, latest, k) < k,
        end_of(x, x.seq.ties, entries_at(q, c).take(k as int), latest) == entries_at(q, c)[end_at(
            q,
            c,
            latest,
            k,
        )],
    decreases k,
{
    let f = entries_at(q, c);
    let rows = rows_at(q, c);
    if k > 1 {
        let before = (k - 1) as nat;
        lemma_end_of(w, p, at, q, x, c, latest, before);
        let best = end_at(q, c, latest, before);
        let taken = f.take(k as int);
        assert(taken.drop_last() =~= f.take(before as int));
        assert(taken.last() == f[(k - 1) as int]);
        let a = f[(k - 1) as int];
        let b = f[best];
        assert(a.who == who(rows[(k - 1) as int]) && b.who == who(rows[best]));
        assert(a.place == as_keys((q.values)((k - 1) as int, rows[(k - 1) as int].row)));
        assert(b.place == as_keys((q.values)(best, rows[best].row)));
        assert(stands_of(x, x.seq.ties, a, b) == stands_in(
            q,
            (k - 1) as int,
            rows[(k - 1) as int],
            best,
            rows[best],
        ));
    }
}

/// The columns of the first `k` steps.
proof fn lemma_output(w: World, p: means::Plan, at: Scope, q: Asked, x: Search, c: Seq<int>, k: nat)
    requires
        is_search(w, p, at, q, x),
        c.len() == q.inputs.len(),
        k <= c.len(),
    ensures
        output(x, entries_at(q, c), k) == under_names(
            step_names(p->Sequence_steps),
            rows_at(q, c).take(k as int),
        ),
    decreases k,
{
    let f = entries_at(q, c);
    let rows = rows_at(q, c);
    let names = step_names(p->Sequence_steps);
    if k > 0 {
        let i = k - 1;
        lemma_output(w, p, at, q, x, c, i as nat);
        let numbers = Seq::new(f.len(), |j: int| j);
        let of_step = |j: int| x.slots[x.wanted[j]].step == i;
        lemma_one_stays(numbers, of_step, i);
        let got = numbers.filter(of_step).map_values(|j: int| f[j].tuple.row);
        assert(got =~= seq![rows[i].row]);
        assert(reads_step(w, p->Sequence_steps[i], q.inputs[i], x.seq.steps[i]));
        assert(x.seq.steps[i].name == names[i]);
        assert(rows.take(k as int).drop_last() =~= rows.take(i));
        assert(rows.take(k as int).last() == rows[i]);
    } else {
        assert(rows.take(0) =~= Seq::<Tuple>::empty());
    }
}

// algebra: replace with algebra::seqs::lemma_filter_some (one place passes), PR 4, once it is in (the plan's statement, a copy here)
/// Where one item alone passes, a filter leaves it.
proof fn lemma_one_stays(of: Seq<int>, passes: spec_fn(int) -> bool, at: int)
    requires
        0 <= at < of.len(),
        forall|i: int| 0 <= i < of.len() ==> (passes(#[trigger] of[i]) <==> i == at),
    ensures
        of.filter(passes) == seq![of[at]],
    decreases of.len(),
{
    reveal(Seq::filter);
    let rest = of.drop_last();
    let last = of.len() - 1;
    assert(passes(of[last]) <==> last == at);
    if at == last {
        assert forall|i: int| 0 <= i < rest.len() implies !passes(#[trigger] rest[i]) by {
            assert(rest[i] == of[i]);
        }
        lemma_none_stay(rest, passes);
        assert(of.filter(passes) =~= seq![of[at]]);
    } else {
        assert forall|i: int| 0 <= i < rest.len() implies (passes(#[trigger] rest[i]) <==> i
            == at) by {
            assert(rest[i] == of[i]);
        }
        lemma_one_stays(rest, passes, at);
    }
}

// algebra: replace with algebra::seqs::lemma_filter_none, PR 4, once it is in (the plan's statement, a copy here)
/// Where none passes, a filter leaves none.
proof fn lemma_none_stay(of: Seq<int>, passes: spec_fn(int) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> !passes(#[trigger] of[i]),
    ensures
        of.filter(passes) == Seq::<int>::empty(),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies !passes(#[trigger] rest[i]) by {
            assert(rest[i] == of[i]);
        }
        lemma_none_stay(rest, passes);
        assert(!passes(of[of.len() - 1]));
    }
}

#[cfg(verus_keep_ghost)]
mod sane {
    use opentide_semantics::env::{Env, Table, Tuple, behind};
    use opentide_semantics::keys::{Group, as_keys, those};
    use opentide_semantics::module as means;
    use opentide_semantics::sequence::{Who, who};
    #[cfg(verus_keep_ghost)]
    use opentide_semantics::value::key;
    use opentide_semantics::value::{Record, Value, one, over, with};
    use opentide_semantics::words::{Dir, MissingKey, Place};
    use vstd::prelude::*;
    use super::super::groups::{counted, is_grouped, is_row_where, is_some_of};
    use super::super::rows::{is_sorted, stands};
    use super::{
        Asked,
        every_choice,
        is_engine_order,
        is_first_of_each,
        is_match,
        lemma_every_choice,
        match_row,
        one_place_each,
        read_row,
        rows_at,
        sizes_of,
        upto,
    };

    /// Three rows, told apart by their one value.
    spec fn row(i: int) -> Record {
        seq![(Seq::<char>::empty(), Value::Int(i))]
    }

    spec fn three() -> Table {
        Seq::new(3, |i: int| Tuple { row: row(i), behind: Set::empty() })
    }

    /// The third row has a key of its own.
    spec fn keys() -> spec_fn(Record) -> Seq<Seq<Value>> {
        |r: Record| seq![seq![Value::Bool(r == row(2))]]
    }

    /// The second row is earlier than the first.
    spec fn times() -> spec_fn(Record) -> Seq<Value> {
        |r: Record|
            seq![
                Value::Time(
                    if r == row(0) {
                        2
                    } else if r == row(1) {
                        1
                    } else {
                        5
                    },
                ),
            ]
    }

    spec fn by_time() -> Seq<(Dir, Place)> {
        seq![(Dir::Asc, Place::Last)]
    }

    proof fn lemma_rows_differ()
        ensures
            row(0) != row(1),
            row(0) != row(2),
            row(1) != row(2),
    {
        assert(row(0)[0].1 == Value::Int(0));
        assert(row(1)[0].1 == Value::Int(1));
        assert(row(2)[0].1 == Value::Int(2));
    }

    /// The first of each group may be the second and the third row.
    proof fn the_earliest_of_each_is_given()
        ensures
            is_first_of_each(three(), keys(), by_time(), times(), 1, seq![three()[1], three()[2]]),
    {
        lemma_rows_differ();
        let (no, yes) = (seq![Value::Bool(false)], seq![Value::Bool(true)]);
        let one = Group { values: no, rows: seq![0int, 1] };
        let two = Group { values: yes, rows: seq![2int] };
        let groups = seq![one, two];
        let turns = seq![seq![1int, 0], seq![2int]];
        let rows = three();
        assert(groups[0] == one && groups[1] == two);
        assert(one.rows[0] == 0 && one.rows[1] == 1 && two.rows[0] == 2);
        assert((keys())(rows[0].row) == seq![no]);
        assert((keys())(rows[1].row) == seq![no]);
        assert((keys())(rows[2].row) == seq![yes]);
        assert(opentide_semantics::keys::as_keys(no) != opentide_semantics::keys::as_keys(yes)) by {
            assert(opentide_semantics::keys::as_keys(no)[0] != opentide_semantics::keys::as_keys(
                yes,
            )[0]);
        }
        assert(is_grouped(rows, keys(), groups)) by {
            assert forall|g: int, i: int| 0 <= g < groups.len() implies (
            #[trigger] groups[g].rows.contains(i) <==> 0 <= i < rows.len()
                && super::super::groups::has_key((keys())(rows[i].row), groups[g].values)) by {
                if 0 <= i < 3 {
                    assert((keys())(rows[i].row)[0] == if i == 2 {
                        yes
                    } else {
                        no
                    });
                }
                if g == 0 && (i == 0 || i == 1) {
                    assert(one.rows[i] == i);
                }
                if g == 1 && i == 2 {
                    assert(two.rows[0] == i);
                }
            }
            assert forall|i: int, k: int|
                0 <= i < rows.len() && 0 <= k < (keys())(
                    rows[i].row,
                ).len() implies super::super::groups::in_a_group(
                groups,
                #[trigger] (keys())(rows[i].row)[k],
            ) by {
                let g = if i == 2 {
                    1int
                } else {
                    0
                };
                assert(groups[g].values == (keys())(rows[i].row)[k]);
            }
            assert forall|g: int| 0 <= g < groups.len() implies (keys())(
                rows[(#[trigger] groups[g]).rows[0]].row,
            ).contains(groups[g].values) by {
                assert((keys())(rows[groups[g].rows[0]].row)[0] == groups[g].values);
            }
        }
        assert forall|g: int| 0 <= g < groups.len() implies is_some_of(
            #[trigger] turns[g],
            groups[g].rows,
            groups[g].rows.len(),
        ) && is_sorted(rows, turns[g], by_time(), times()) by {
            if g == 0 {
                assert(turns[0][0] == 1 && turns[0][1] == 0);
                assert(one.rows.contains(1) && one.rows.contains(0));
                reveal_with_fuel(stands, 2);
            } else {
                assert(two.rows.contains(2));
            }
        }
        let lists = Seq::new(groups.len(), |g: int| upto(turns[g], 1));
        assert(lists =~= seq![seq![1int], seq![2int]]) by {
            assert(turns[0].take(1) =~= seq![1int]);
        }
        seq![seq![1int]].lemma_flatten_push(seq![2int]);
        seq![seq![1int]].lemma_flatten_one_element();
        assert(seq![seq![1int]].push(seq![2int]) =~= lists);
        assert(lists.flatten() =~= seq![1int, 2]);
        assert(those(rows, lists.flatten()) =~= seq![three()[1], three()[2]]);
        assert(turns.len() == groups.len());
    }

    /// The first row never is: the second has its key and is earlier.
    proof fn a_later_row_is_not_given(out: Table)
        requires
            is_first_of_each(three(), keys(), by_time(), times(), 1, out),
        ensures
            !out.contains(three()[0]),
    {
        lemma_rows_differ();
        let rows = three();
        let (groups, turns) = choose|groups: Seq<Group>, turns: Seq<Seq<int>>|
            #![trigger groups.len(), turns.len()]
            {
                &&& is_grouped(rows, keys(), groups)
                &&& turns.len() == groups.len()
                &&& forall|g: int|
                    0 <= g < groups.len() ==> is_some_of(
                        #[trigger] turns[g],
                        groups[g].rows,
                        groups[g].rows.len(),
                    ) && is_sorted(rows, turns[g], by_time(), times())
                &&& out == those(rows, Seq::new(groups.len(), |g: int| upto(turns[g], 1)).flatten())
            };
        let lists = Seq::new(groups.len(), |g: int| upto(turns[g], 1));
        if out.contains(rows[0]) {
            let at = choose|at: int| 0 <= at < out.len() && out[at] == rows[0];
            let x = lists.flatten()[at];
            assert(lists.flatten().contains(x));
            let (g, j) = lemma_in_one(lists, x);
            let turn = turns[g];
            assert(is_some_of(turns[g], groups[g].rows, groups[g].rows.len()));
            assert(j == 0 && lists[g][0] == turn[0]);
            assert(groups[g].rows.contains(turn[0]));
            assert(0 <= x < 3);
            assert(out[at] == rows[x]);
            assert(x == 0) by {
                assert(rows[x].row == row(x));
            }
            // Its group has the second row too, which is earlier.
            let key = groups[g].values;
            assert((keys())(rows[0].row) =~= seq![seq![Value::Bool(false)]]);
            assert((keys())(rows[1].row) =~= seq![seq![Value::Bool(false)]]);
            assert(super::super::groups::has_key((keys())(rows[0].row), key));
            assert(super::super::groups::has_key((keys())(rows[1].row), key));
            assert(groups[g].rows.contains(1));
            assert(turn.contains(1)) by {
                if !turn.contains(1) {
                    lemma_has_all(turn, groups[g].rows, 1);
                }
            }
            let k = choose|k: int| 0 <= k < turn.len() && turn[k] == 1;
            assert(k > 0);
            reveal_with_fuel(stands, 2);
            assert(stands(
                by_time(),
                opentide_semantics::keys::as_keys((times())(rows[turn[0]].row)),
                opentide_semantics::keys::as_keys((times())(rows[turn[k]].row)),
                1,
            ) is After);
            assert(false);
        }
    }

    /// What stands in a flattened list stands in one of its lists.
    proof fn lemma_in_one(lists: Seq<Seq<int>>, x: int) -> (found: (int, int))
        requires
            lists.flatten().contains(x),
        ensures
            0 <= found.0 < lists.len(),
            0 <= found.1 < lists[found.0].len(),
            lists[found.0][found.1] == x,
        decreases lists.len(),
    {
        assert(lists.len() > 0);
        let rest = lists.drop_first();
        assert(lists.flatten() == lists.first() + rest.flatten());
        let k = choose|k: int| 0 <= k < lists.flatten().len() && lists.flatten()[k] == x;
        if k < lists.first().len() {
            (0, k)
        } else {
            assert(rest.flatten()[k - lists.first().len()] == x);
            let (g, j) = lemma_in_one(rest, x);
            assert(rest[g] == lists[g + 1]);
            (g + 1, j)
        }
    }

    /// As many of some as there are, each once, are all of them.
    proof fn lemma_has_all(picked: Seq<int>, of: Seq<int>, x: int)
        requires
            is_some_of(picked, of, of.len()),
            of.contains(x),
            !picked.contains(x),
        ensures
            false,
    {
        assert(picked.no_duplicates());
        picked.unique_seq_to_set();
        of.lemma_cardinality_of_set();
        let rest = of.to_set().remove(x);
        assert forall|y: int| #[trigger] picked.to_set().contains(y) implies rest.contains(y) by {
            let k = choose|k: int| 0 <= k < picked.len() && picked[k] == y;
            assert(of.contains(picked[k]));
        }
        vstd::set_lib::lemma_len_subset(picked.to_set(), rest);
    }

    /// Of each group one row may be taken, and not both of the first.
    proof fn one_of_each_is_taken()
        ensures
            is_some_of(seq![1int], seq![0int, 1], 1),
            !is_some_of(seq![0int, 1], seq![0int, 1], 1),
    {
        assert(seq![0int, 1][1] == 1);
    }

    /// A count with a condition counts the rows of the group that it holds of.
    proof fn a_count_of_those_that_hold(e: Env, count: means::Aggregate, good: Tuple, bad: Tuple)
        requires
            count.agg is Count,
            count.of is None,
            good.behind == behind(those(three(), seq![0int, 1])),
            good.row == seq![(count.name, Value::Int(1))],
            bad.row == seq![(count.name, Value::Int(2))],
        ensures
            ({
                let group = Group { values: Seq::empty(), rows: seq![0int, 1] };
                let only = seq![Some(|r: Record| r == row(1))];
                &&& is_row_where(
                    e,
                    three(),
                    Seq::empty(),
                    seq![count],
                    seq![None],
                    only,
                    group,
                    good,
                )
                &&& !is_row_where(
                    e,
                    three(),
                    Seq::empty(),
                    seq![count],
                    seq![None],
                    only,
                    group,
                    bad,
                )
            }),
    {
        lemma_rows_differ();
        let group = Group { values: Seq::empty(), rows: seq![0int, 1] };
        let holds = |r: Record| r == row(1);
        let only = seq![Some(holds)];
        let members = counted(three(), group.rows, only[0]);
        assert(members =~= seq![1int]) by {
            reveal_with_fuel(Seq::filter, 3);
            let stays = |i: int| holds(three()[i].row);
            assert(group.rows.drop_last() =~= seq![0int]);
            assert(seq![0int].drop_last() =~= Seq::<int>::empty());
            assert(group.rows.filter(stays) =~= seq![1int]);
        }
        let none = Seq::<(Seq<char>, Value)>::empty();
        let columns = Seq::new(0, |c: int| (Seq::<Seq<char>>::empty()[c], group.values[c]));
        assert(columns =~= none);
        assert(over(none, columns) == none) by {
            reveal_with_fuel(over, 1);
        }
        assert forall|v: Value| #[trigger]
            over(none, seq![(count.name, v)]) == seq![(count.name, v)] by {
            reveal_with_fuel(over, 2);
            reveal_with_fuel(with, 1);
            assert(seq![(count.name, v)].drop_last() =~= none);
        }
        let said = seq![Value::Int(1)];
        assert(said.len() == 1 && said[0] == Value::Int(1));
        assert(Seq::new(1, |k: int| (seq![count][k].name, said[k])) =~= seq![
            (count.name, Value::Int(1)),
        ]);
        if is_row_where(e, three(), Seq::empty(), seq![count], seq![None], only, group, bad) {
            let found = choose|found: Seq<Value>|
                #![trigger found.len()]
                found.len() == seq![count].len() && (forall|k: int|
                    0 <= k < seq![count].len() ==> super::super::groups::is_said(
                        e,
                        seq![count][k],
                        three(),
                        counted(three(), group.rows, only[k]),
                        seq![None::<spec_fn(Record) -> Value>][k],
                        #[trigger] found[k],
                    )) && bad.row == over(
                    over(
                        Seq::empty(),
                        Seq::new(
                            Seq::<Seq<char>>::empty().len(),
                            |c: int| (Seq::<Seq<char>>::empty()[c], group.values[c]),
                        ),
                    ),
                    Seq::new(seq![count].len(), |k: int| (seq![count][k].name, found[k])),
                );
            assert(found[0] == Value::Int(1));
            assert(Seq::new(1, |k: int| (seq![count][k].name, found[k])) =~= seq![
                (count.name, Value::Int(1)),
            ]);
            assert(bad.row[0].1 == Value::Int(1));
            assert(false);
        }
    }

    /// A row at a time, with one event behind it.
    spec fn event(name: char, time: int) -> Tuple {
        Tuple { row: seq![(seq!['t'], Value::Time(time))], behind: Set::empty().insert(seq![name]) }
    }

    /// Two steps over tiny tables with no shared key, in the order of the steps: the
    /// first has one row, the second one that is earlier and one that is later.
    spec fn two_steps(turn: spec_fn(Who) -> int) -> Asked {
        Asked {
            inputs: seq![seq![event('a', 2)], seq![event('b', 1), event('c', 5)]],
            missing: MissingKey::Same,
            keys: |i: int, r: Record| Seq::<Value>::empty(),
            values: |i: int, r: Record| seq![r[0].1],
            in_order: true,
            within: None,
            edge: None,
            meets: |i: int, rows: Seq<Record>| true,
            turn,
            order: Seq::empty(),
        }
    }

    proof fn lemma_events_differ()
        ensures
            who(event('a', 2)) != who(event('b', 1)),
            who(event('a', 2)) != who(event('c', 5)),
            who(event('b', 1)) != who(event('c', 5)),
    {
        let (a, b, c) = (seq!['a'], seq!['b'], seq!['c']);
        assert(a != b && a != c && b != c) by {
            assert(a[0] == 'a' && b[0] == 'b' && c[0] == 'c');
        }
        assert(event('a', 2).behind.contains(a));
        assert(event('b', 1).behind.contains(b));
        assert(event('c', 5).behind.contains(c));
        assert(!event('b', 1).behind.contains(a));
        assert(!event('c', 5).behind.contains(a));
        assert(!event('c', 5).behind.contains(b));
    }

    /// There is an order the engine may pick, so what is said of each says something.
    proof fn there_is_an_order()
        ensures
            exists|turn: spec_fn(Who) -> int|
                is_engine_order(#[trigger] two_steps(turn), by_time()),
    {
        lemma_events_differ();
        let turn = |one: Who|
            if one == who(event('b', 1)) {
                0int
            } else if one == who(event('a', 2)) {
                1int
            } else {
                2int
            };
        let q = two_steps(turn);
        assert(is_engine_order(q, by_time())) by {
            reveal_with_fuel(stands, 2);
            assert forall|i: int, a: int| #![trigger q.inputs[i][a]] read_row(q, i, a) implies {
                ||| i == 0 && a == 0 && q.inputs[i][a] == event('a', 2) && (q.turn)(
                    who(q.inputs[i][a]),
                ) == 1
                ||| i == 1 && a == 0 && q.inputs[i][a] == event('b', 1) && (q.turn)(
                    who(q.inputs[i][a]),
                ) == 0
                ||| i == 1 && a == 1 && q.inputs[i][a] == event('c', 5) && (q.turn)(
                    who(q.inputs[i][a]),
                ) == 2
            } by {}
        }
    }

    /// The rows of the two steps, and how their times stand.
    proof fn lemma_times_stand()
        ensures
            stands(by_time(), seq![key(Value::Time(1))], seq![key(Value::Time(2))], 1) is Before,
            stands(by_time(), seq![key(Value::Time(2))], seq![key(Value::Time(5))], 1) is Before,
    {
        reveal_with_fuel(stands, 2);
    }

    /// Rows that are the same row are the same one of the three.
    proof fn lemma_one_place(turn: spec_fn(Who) -> int)
        ensures
            one_place_each(two_steps(turn)),
    {
        hide(who);
        lemma_events_differ();
        let q = two_steps(turn);
        let (a, b, c) = (event('a', 2), event('b', 1), event('c', 5));
        assert forall|i: int, x: int, j: int, y: int|
            #![trigger q.inputs[i][x], q.inputs[j][y]]
            read_row(q, i, x) && read_row(q, j, y) && who(q.inputs[i][x]) == who(
                q.inputs[j][y],
            ) implies as_keys((q.values)(i, q.inputs[i][x].row)) == as_keys(
            (q.values)(j, q.inputs[j][y].row),
        ) by {
            assert(i == 0 && x == 0 || i == 1 && (x == 0 || x == 1));
            assert(j == 0 && y == 0 || j == 1 && (y == 0 || y == 1));
            assert(i == j && x == y);
        }
    }

    /// The engine's order is that of the times.
    proof fn lemma_in_time(turn: spec_fn(Who) -> int)
        requires
            is_engine_order(two_steps(turn), by_time()),
        ensures
            turn(who(event('b', 1))) < turn(who(event('a', 2))),
            turn(who(event('a', 2))) < turn(who(event('c', 5))),
    {
        hide(who);
        hide(stands);
        hide(one_place_each);
        let q = two_steps(turn);
        let (a, b, c) = (event('a', 2), event('b', 1), event('c', 5));
        assert(q.inputs[0][0] == a && q.inputs[1][0] == b && q.inputs[1][1] == c);
        assert(Seq::<Value>::empty().map_values(|v: Value| one(v)) =~= Seq::<Value>::empty());
        assert(read_row(q, 0, 0) && read_row(q, 1, 0) && read_row(q, 1, 1));
        lemma_one_place(turn);
        lemma_times_stand();
        assert(as_keys((q.values)(0, q.inputs[0][0].row)) =~= seq![key(Value::Time(2))]);
        assert(as_keys((q.values)(1, q.inputs[1][0].row)) =~= seq![key(Value::Time(1))]);
        assert(as_keys((q.values)(1, q.inputs[1][1].row)) =~= seq![key(Value::Time(5))]);
    }

    /// In an order the engine picks, the later row follows the first step's and the
    /// earlier does not.
    proof fn one_row_follows(turn: spec_fn(Who) -> int)
        requires
            is_engine_order(two_steps(turn), by_time()),
        ensures
            is_match(two_steps(turn), seq![0int, 1]),
            !is_match(two_steps(turn), seq![0int, 0]),
    {
        hide(who);
        hide(is_engine_order);
        lemma_events_differ();
        let q = two_steps(turn);
        let (a, b, c) = (event('a', 2), event('b', 1), event('c', 5));
        lemma_in_time(turn);
        let yes = rows_at(q, seq![0int, 1]);
        assert(yes =~= seq![a, c]);
        assert(Seq::<Value>::empty().map_values(|v: Value| one(v)) =~= Seq::<Value>::empty());
        let no = rows_at(q, seq![0int, 0]);
        assert(no[0] == a && no[1] == b);
    }

    /// Whatever order the engine picks, the only match is with the later row.
    proof fn only_the_later_row_follows(
        turn: spec_fn(Who) -> int,
        names: Seq<Seq<char>>,
        out: Table,
    )
        requires
            is_engine_order(two_steps(turn), by_time()),
            out == every_choice(sizes_of(two_steps(turn).inputs)).filter(
                |c: Seq<int>| is_match(two_steps(turn), c),
            ).map_values(|c: Seq<int>| match_row(names, two_steps(turn), c)),
        ensures
            out.contains(match_row(names, two_steps(turn), seq![0int, 1])),
            forall|m: int|
                0 <= m < out.len() ==> #[trigger] out[m] == match_row(
                    names,
                    two_steps(turn),
                    seq![0int, 1],
                ),
    {
        hide(is_match);
        hide(match_row);
        let q = two_steps(turn);
        let (yes, no) = (seq![0int, 1], seq![0int, 0]);
        one_row_follows(turn);
        let sizes = sizes_of(q.inputs);
        assert(sizes =~= seq![1nat, 2]);
        let all = every_choice(sizes);
        let passes = |d: Seq<int>| is_match(q, d);
        let found = all.filter(passes);
        lemma_every_choice(sizes, yes);
        let at = choose|at: int| 0 <= at < all.len() && all[at] == yes;
        all.lemma_filter_contains(passes, at);
        assert(found.contains(yes));
        assert forall|m: int| 0 <= m < found.len() implies #[trigger] found[m] == yes by {
            let d = found[m];
            all.lemma_filter_pred(passes, m);
            assert(found.contains(d));
            all.lemma_filter_contains_rev(passes, d);
            lemma_every_choice(sizes, d);
            assert(d[0] == 0 && (d[1] == 0 || d[1] == 1));
            if d[1] == 0 {
                assert(d =~= no);
            }
            assert(d =~= yes);
        }
        let k = choose|k: int| 0 <= k < found.len() && found[k] == yes;
        assert(out[k] == match_row(names, q, yes));
    }

}

} // verus!

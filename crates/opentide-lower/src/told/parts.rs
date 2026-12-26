//! What the nodes give that read their input's rows in parts: a `keep` that takes
//! the first rows of each group in an order.
//!
//! What is proved: a `keep` with a `per` and an order gives, of the rows of each
//! key, the first `n` as the order has them.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Table, is_order, picked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::keep_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    By, Group, Groups, KeyedBy, Placed, as_keys, grouped_by, in_picked_order, ordered, place_of,
    places, those,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{keyed, ordering};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, turned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::groups::{
    are_rows, is_grouped, is_some_of, keys_by, lemma_all_grouped, lemma_members, lemma_picked_rows,
    lemma_rows_keys, lemma_same_rows, lemma_wide_keys,
};
#[cfg(verus_keep_ghost)]
use super::rows::{
    by_places, directions, is_sorted, lemma_places_order, lemma_places_sorted, lemma_read_values,
    lemma_sorted_order, within,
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
    lemma_places_sorted(w, of, rows, values, out, found);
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

} // verus!

#[cfg(verus_keep_ghost)]
mod sane {
    use opentide_semantics::env::{Env, Table, Tuple, behind};
    use opentide_semantics::keys::{Group, those};
    use opentide_semantics::module as means;
    use opentide_semantics::value::{Record, Value, over, with};
    use opentide_semantics::words::{Dir, Place};
    use vstd::prelude::*;

    use super::super::groups::{counted, is_grouped, is_row_where, is_some_of};
    use super::super::rows::{is_sorted, stands};
    use super::{is_first_of_each, upto};

    verus! {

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
    assert forall|y: int| picked.to_set().contains(y) implies rest.contains(y) by {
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
            &&& is_row_where(e, three(), Seq::empty(), seq![count], seq![None], only, group, good)
            &&& !is_row_where(e, three(), Seq::empty(), seq![count], seq![None], only, group, bad)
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

} // verus!
}

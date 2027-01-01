//! That the first row of each group, as a `keep` picks them, is the first of its group in one
//! order of the whole table.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Table as Tuples, Tuple, is_order};
use opentide_semantics::keys::{Group, as_keys};
use opentide_semantics::value::{Key, Record, Value};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use crate::told::arranged::lemma_some_order;
use crate::told::best::is_best_of_each;
use crate::told::rows::{is_sorted, lemma_stands_order, stands};

verus! {

/// Whether each pick is the first of its group in an order.
pub open spec fn picks_first(groups: Seq<Group>, picks: Seq<int>, turn: Seq<int>) -> bool {
    forall|g: int, a: int, b: int|
        #![trigger picks[g], turn[a], turn[b]]
        0 <= g < groups.len() && 0 <= a < b < turn.len() && turn[b] == picks[g]
            ==> !groups[g].rows.contains(turn[a])
}

/// An order that begins as a shorter one does says the same of what the shorter one reads.
proof fn lemma_stands_longer(
    by: Seq<(Dir, Place)>,
    last: (Dir, Place),
    a: Seq<Value>,
    b: Seq<Value>,
    x: Value,
    y: Value,
    n: nat,
)
    requires
        a.len() == by.len(),
        b.len() == by.len(),
        n <= by.len(),
    ensures
        stands(by.push(last), as_keys(a.push(x)), as_keys(b.push(y)), n) == stands(
            by,
            as_keys(a),
            as_keys(b),
            n,
        ),
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        lemma_stands_longer(by, last, a, b, x, y, i as nat);
        assert(by.push(last)[i] == by[i]);
        assert(as_keys(a.push(x))[i] == as_keys(a)[i]);
        assert(as_keys(b.push(y))[i] == as_keys(b)[i]);
    }
}

/// One more direction, upwards over a boolean, decides between rows that tie: false is first.
proof fn lemma_stands_marked(
    by: Seq<(Dir, Place)>,
    a: Seq<Value>,
    b: Seq<Value>,
    x: bool,
    y: bool,
)
    requires
        a.len() == by.len(),
        b.len() == by.len(),
    ensures
        ({
            let short = stands(by, as_keys(a), as_keys(b), by.len());
            let long = stands(
                by.push((Dir::Asc, Place::First)),
                as_keys(a.push(Value::Bool(x))),
                as_keys(b.push(Value::Bool(y))),
                by.len() + 1,
            );
            &&& !(short is Tied) ==> long == short
            &&& short is Tied && x && !y ==> long is After
        }),
{
    let last = (Dir::Asc, Place::First);
    let n = by.len();
    lemma_stands_longer(by, last, a, b, Value::Bool(x), Value::Bool(y), n);
    assert(by.push(last)[n as int] == last);
    assert(as_keys(a.push(Value::Bool(x)))[n as int] == Key::Bool(x));
    assert(as_keys(b.push(Value::Bool(y)))[n as int] == Key::Bool(y));
}

/// A row's values, and one more that is false where the row is a pick.
spec fn marked(
    rows: Tuples,
    values: spec_fn(Record) -> Seq<Value>,
    picks: Seq<int>,
    i: int,
) -> Seq<Value> {
    values(rows[i].row).push(Value::Bool(!picks.contains(i)))
}

/// A row of a group that may stand before the group's pick, once the picks come first among
/// ties, is that pick.
proof fn lemma_ahead_of_pick(
    rows: Tuples,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    picks: Seq<int>,
    out: Tuples,
    g: int,
    x: int,
)
    requires
        is_best_of_each(rows, keys, by, values, groups, picks, out),
        forall|row: Record| (#[trigger] keys(row)).len() == 1,
        forall|row: Record| (#[trigger] values(row)).len() == by.len(),
        0 <= g < groups.len(),
        groups[g].rows.contains(x),
        !(stands(
            by.push((Dir::Asc, Place::First)),
            as_keys(marked(rows, values, picks, x)),
            as_keys(marked(rows, values, picks, picks[g])),
            by.len() + 1,
        ) is After),
    ensures
        x == picks[g],
{
    let p = picks[g];
    let k = choose|k: int| 0 <= k < groups[g].rows.len() && groups[g].rows[k] == x;
    let ahead = values(rows[x].row);
    let best = values(rows[p].row);
    assert(!(stands(by, as_keys(best), as_keys(ahead), by.len()) is After));
    assert(picks.contains(p));
    lemma_stands_marked(by, ahead, best, !picks.contains(x), !picks.contains(p));
    // Neither stands after the other: they tie, and so `x` is marked as a pick too.
    lemma_stands_order(by, as_keys(best), as_keys(ahead), as_keys(best));
    assert(picks.contains(x));
    // A row has one key, so it is the pick of this group alone.
    let h = choose|h: int| 0 <= h < picks.len() && picks[h] == x;
    assert(groups[h].rows.contains(picks[h]));
    assert(groups[g].rows.contains(x));
    assert(keys(rows[x].row).len() == 1);
    assert(as_keys(groups[g].values) == as_keys(groups[h].values));
    assert(g == h);
}

/// What no other of its group stands before may come first: one order of the table has every
/// pick before the rest of its group.
pub proof fn lemma_picks_first(
    rows: Tuples,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    picks: Seq<int>,
    out: Tuples,
) -> (turn: Seq<int>)
    requires
        is_best_of_each(rows, keys, by, values, groups, picks, out),
        forall|row: Record| (#[trigger] keys(row)).len() == 1,
        forall|row: Record| (#[trigger] values(row)).len() == by.len(),
    ensures
        is_order(turn, rows.len()),
        is_sorted(rows, turn, by, values),
        picks_first(groups, picks, turn),
{
    // A table whose rows say which row they are, ordered by `by` and then the picks first.
    let tagged = Seq::new(
        rows.len(),
        |i: int| Tuple { row: seq![("i"@, Value::Int(i))], behind: Set::empty() },
    );
    let numbered = |rec: Record| marked(rows, values, picks, rec[0].1->Int_0);
    let longer = by.push((Dir::Asc, Place::First));
    let turn = lemma_some_order(tagged, longer, numbered);
    assert forall|a: int, b: int| 0 <= a < b < turn.len() implies !(stands(
        longer,
        as_keys(marked(rows, values, picks, #[trigger] turn[a])),
        as_keys(marked(rows, values, picks, #[trigger] turn[b])),
        longer.len(),
    ) is After) by {
        assert(numbered(tagged[turn[a]].row) == marked(rows, values, picks, turn[a]));
        assert(numbered(tagged[turn[b]].row) == marked(rows, values, picks, turn[b]));
    }
    assert forall|a: int, b: int| 0 <= a < b < turn.len() implies !(stands(
        by,
        as_keys(values(rows[#[trigger] turn[a]].row)),
        as_keys(values(rows[#[trigger] turn[b]].row)),
        by.len(),
    ) is After) by {
        let (x, y) = (turn[a], turn[b]);
        lemma_stands_marked(
            by,
            values(rows[x].row),
            values(rows[y].row),
            !picks.contains(x),
            !picks.contains(y),
        );
    }
    assert forall|g: int, a: int, b: int|
        #![trigger picks[g], turn[a], turn[b]]
        0 <= g < groups.len() && 0 <= a < b < turn.len() && turn[b]
            == picks[g] implies !groups[g].rows.contains(turn[a]) by {
        if groups[g].rows.contains(turn[a]) {
            lemma_ahead_of_pick(rows, keys, by, values, groups, picks, out, g, turn[a]);
        }
    }
    turn
}

} // verus!

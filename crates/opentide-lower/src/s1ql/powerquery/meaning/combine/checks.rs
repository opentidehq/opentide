//! What the definitions allow and refuse on tables of a row or two.
use super::*;
use crate::s1ql::powerquery::meaning::Row;

verus! {

/// A `lookup` takes a row that matches: of two rows, never the one that does not.
proof fn a_match_wins() {
    let second = |m: int| m == 1;
    let none = |m: int| 0int;
    assert(takes(second, false, none, 2, 1));
    assert(!takes(second, false, none, 2, 0));
}

/// "The most specific prefix wins regardless of row order": of a `/16` before a `/24`, the
/// second.
proof fn narrow_network_wins() {
    let both = |m: int| true;
    let prefix = |m: int|
        if m == 0 {
            16int
        } else {
            24int
        };
    assert(takes(both, true, prefix, 2, 1));
    assert(both(1));
    assert(!takes(both, true, prefix, 2, 0));
}

/// "`%` = zero or more characters": `a%` is had by `a`, and not by `b`.
proof fn percent_matches_empty() {
    reveal_with_fuel(like, 4);
    let pattern = seq!['a', '%'];
    let (a, b) = (seq!['a'], seq!['b']);
    assert(pattern.skip(1) =~= seq!['%']);
    assert(a.skip(1) =~= Seq::<char>::empty());
    assert(seq!['%'].skip(1) =~= Seq::<char>::empty());
    assert(like(seq!['%'], Seq::empty()));
    assert(like(pattern, a));
    assert(!like(pattern, b));
}

/// A subquery of no rows finds nothing: not a value.
proof fn empty_inner(s: Hunted, column: Text, sub: Flow, v: Value)
    requires
        sub.rows.len() == 0,
        v is Str,
    ensures
        values_found(s, column, false, sub, Value::Missing),
        !values_found(s, column, false, sub, v),
{
    assert(lists(s, column, false, sub, Seq::empty(), Seq::empty()));
    assert forall|which: Seq<int>, list: Seq<Value>| #[trigger]
        lists(s, column, false, sub, which, list) implies list.len() == 0 by {
        assert(those_found(s, column, false, sub, which));
        if which.len() > 0 {
            let r = which[0];
            assert(0 <= r);
            assert(r < sub.rows.len());
        }
    }
}

/// `union` of two queries of a row each: two rows, not one.
proof fn union_keeps_both(s: Hunted, of: Seq<Branch>, subs: Seq<Flow>, one_row: Flow)
    requires
        of.len() == 2,
        subs.len() == 2,
        subs[0].rows.len() == 1,
        subs[1].rows.len() == 1,
        one_row.rows.len() == 1,
    ensures
        !united(s, of, subs, one_row),
{
    assert forall|from: Seq<(int, int)>| !#[trigger] union_of(s, of, subs, one_row, from) by {
        if union_of(s, of, subs, one_row, from) {
            assert(is_row(subs, 0, 0));
            assert(is_row(subs, 1, 0));
            assert(from.contains((0int, 0int)));
            assert(from.contains((1int, 0int)));
        }
    }
}

/// An inner `join` without `sql` takes one match, also where two rows match: "a cartesian
/// product would have returned" more (the reference's pitfalls).
proof fn join_takes_one(s: Hunted, of: Join, left: Seq<Record>, sub: Flow, out: Seq<Record>)
    requires
        of.on@.len() == 2,
        of.on@[1]@.len() == 0,
        !of.every,
        of.keeps is None,
        left.len() == 1,
        sub.rows.len() == 2,
        out.len() == 2,
    ensures
        !stepped(s, of, 1, left, sub, out),
{
    assert forall|turn: Seq<int>, pairs: Seq<(int, int)>|
        !#[trigger] step_of(s, of, 1, left, sub, turn, pairs, out) by {
        if step_of(s, of, 1, left, sub, turn, pairs, out) {
            let keys = of.on@[1]@;
            let first = of.on@[0]@;
            let branch = of.queries@[1];
            assert forall|k: int| 0 <= k < 2 implies #[trigger] pairs[k] == (0int, turn[0]) by {
                let p = pairs[k];
                assert(is_pair(s, of, 1, left, sub, turn, p));
                assert(0 <= turn[0] < 2);
                assert(matched(s, branch, first, keys, left[0], sub, turn[0]));
                assert(first_match(s, branch, first, keys, left[p.0], sub, turn, p.1));
            }
            assert(pairs[0] != pairs[1]);
        }
    }
}

/// `dataset` gives every row of its table.
proof fn dataset_is_whole(
    s: Hunted,
    name: Text,
    at: ByteSpan,
    columns: Seq<String>,
    after: Flow,
    row: Row,
)
    requires
        name.len() > 0,
        (s.env.references)(name).len() == 2,
        after.rows == seq![row],
    ensures
        !dataset(s, name, at, columns, after),
{
}

} // verus!

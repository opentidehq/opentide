//! The rows of two tables that are put side by side, whatever order each comes in.
//!
//! A `join` of the module gives its rows in no order, with those that have no partner at the end.
//! Splunk gives them in the order of the first table, and those of one row in that of the second.
//! What is proved: both have the same rows, each as often ([`lemma_shuffled`]), so the one is the
//! other in some order ([`lemma_some_shuffle`]); and where in Splunk's order each row stands
//! ([`lemma_place`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Table as Tuples, Tuple, is_order};
use opentide_semantics::nodes::paired;
use opentide_semantics::value::{Record, Value};
use opentide_semantics::words::{Clash, MissingKey};
use vstd::multiset::{Multiset, group_multiset_axioms};
use vstd::prelude::*;
use vstd::seq_lib::group_to_multiset_ensures;

use crate::told::joined::{has_pair, is_out, is_pair, pairs_for, pairs_of, without_pair};
use crate::told::kept;

verus! {

// ---- Rows in another order
/// The rows of some tuples.
pub(in crate::spl) open spec fn rows_of(of: Tuples) -> Seq<Record> {
    of.map_values(|t: Tuple| t.row)
}

/// A list has a row as its multiset does.
proof fn lemma_among<T>(a: Seq<T>)
    ensures
        a.len() == a.to_multiset().len(),
        forall|x: T|
            #![trigger a.contains(x)]
            #![trigger a.to_multiset().count(x)]
            a.contains(x) <==> a.to_multiset().count(x) > 0,
{
    a.to_multiset_ensures();
}

/// The rows of both.
pub(in crate::spl) proof fn lemma_added<T>(a: Seq<T>, b: Seq<T>)
    ensures
        (a + b).to_multiset() =~= a.to_multiset().add(b.to_multiset()),
    decreases b.len(),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    if b.len() == 0 {
        assert(a + b =~= a);
        assert(b =~= Seq::<T>::empty());
    } else {
        lemma_added(a, b.drop_last());
        assert(a + b =~= (a + b.drop_last()).push(b.last()));
        assert(b =~= b.drop_last().push(b.last()));
    }
}

/// Two lists with the same rows, each as often, are one in two orders.
pub(in crate::spl) proof fn lemma_some_shuffle<T>(a: Seq<T>, b: Seq<T>) -> (found: Seq<int>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        is_order(found, a.len()),
        b == found.map_values(|i: int| a[i]),
    decreases b.len(),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    lemma_among(a);
    lemma_among(b);
    if b.len() == 0 {
        assert(a.len() == 0);
        let found = Seq::<int>::empty();
        assert(b =~= found.map_values(|i: int| a[i]));
        found
    } else {
        let (x, less) = (b.last(), b.drop_last());
        assert(b =~= less.push(x));
        assert(b.contains(x));
        assert(a.contains(x));
        let p = choose|p: int| 0 <= p < a.len() && a[p] == x;
        let rest = a.remove(p);
        assert(rest.to_multiset() =~= less.to_multiset());
        let of = lemma_some_shuffle(rest, less);
        let up = |i: int|
            if i < p {
                i
            } else {
                i + 1
            };
        let found = of.map_values(up).push(p);
        assert forall|i: int, j: int| 0 <= i < j < found.len() implies #[trigger] found[i]
            != #[trigger] found[j] by {
            if j < of.len() {
                assert(of[i] != of[j]);
            }
        }
        assert forall|i: int| 0 <= i < b.len() implies b[i] == a[#[trigger] found[i]] by {
            if i < less.len() {
                assert(less[i] == rest[of[i]]);
            }
        }
        assert(b =~= found.map_values(|i: int| a[i]));
        found
    }
}

/// An order of a list has its rows, each as often.
pub(in crate::spl) proof fn lemma_ordered<T>(a: Seq<T>, found: Seq<int>)
    requires
        is_order(found, a.len()),
    ensures
        found.map_values(|i: int| a[i]).to_multiset() == a.to_multiset(),
    decreases a.len(),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    let b = found.map_values(|i: int| a[i]);
    if a.len() == 0 {
        assert(b =~= a);
    } else {
        let p = found.last();
        let rest = a.remove(p);
        let down = |i: int|
            if i < p {
                i
            } else {
                i - 1
            };
        let of = found.drop_last().map_values(down);
        assert forall|i: int| 0 <= i < of.len() implies 0 <= #[trigger] of[i] < rest.len() by {
            assert(found[i] != found[found.len() - 1]);
        }
        assert forall|i: int, j: int| 0 <= i < j < of.len() implies #[trigger] of[i]
            != #[trigger] of[j] by {
            assert(found[i] != found[j]);
            assert(found[i] != found[found.len() - 1] && found[j] != found[found.len() - 1]);
        }
        lemma_ordered(rest, of);
        assert(b.drop_last() =~= of.map_values(|i: int| rest[i])) by {
            assert forall|i: int| 0 <= i < of.len() implies b[i] == rest[#[trigger] of[i]] by {
                assert(found[i] != found[found.len() - 1]);
            }
        }
        assert(b =~= b.drop_last().push(a[p]));
        assert(a.to_multiset() =~= rest.to_multiset().insert(a[p]));
    }
}

// ---- Rows side by side
/// Which rows are partners, and what the row of two is.
pub(in crate::spl) ghost struct Sides {
    /// Whether a row of the first table and one of the second are partners.
    pub meet: spec_fn(Record, Record) -> bool,
    /// The row of both.
    pub both: spec_fn(Record, Record) -> Record,
    /// Whether a row of the first table without a partner stays.
    pub left: bool,
}

/// The rows that one row of the first table gives with its partners.
pub(in crate::spl) open spec fn with_partners(of: Sides, a: Record, right: Seq<Record>) -> Seq<
    Record,
> {
    right.filter(|r: Record| (of.meet)(a, r)).map_values(|r: Record| (of.both)(a, r))
}

/// The rows that each gives, one after the other.
pub(in crate::spl) open spec fn all_with(of: Sides, left: Seq<Record>, right: Seq<Record>) -> Seq<
    Record,
>
    decreases left.len(),
{
    if left.len() == 0 {
        Seq::empty()
    } else {
        all_with(of, left.drop_last(), right) + with_partners(of, left.last(), right)
    }
}

/// The rows of the first table that have no partner.
pub(in crate::spl) open spec fn alone_in(of: Sides, left: Seq<Record>, right: Seq<Record>) -> Seq<
    Record,
> {
    left.filter(|a: Record| with_partners(of, a, right).len() == 0)
}

/// What becomes of one row: the rows with its partners, or it alone.
pub(in crate::spl) open spec fn becomes(of: Sides, a: Record, right: Seq<Record>) -> Seq<Record> {
    let all = with_partners(of, a, right);
    if all.len() == 0 && of.left {
        seq![a]
    } else {
        all
    }
}

/// What becomes of each row, one after the other.
pub(in crate::spl) open spec fn side_by_side(
    of: Sides,
    left: Seq<Record>,
    right: Seq<Record>,
) -> Seq<Record>
    decreases left.len(),
{
    if left.len() == 0 {
        Seq::empty()
    } else {
        side_by_side(of, left.drop_last(), right) + becomes(of, left.last(), right)
    }
}

/// The same rows as the module gives, each as often.
proof fn lemma_split(of: Sides, left: Seq<Record>, right: Seq<Record>)
    ensures
        side_by_side(of, left, right).to_multiset() =~= all_with(
            of,
            left,
            right,
        ).to_multiset().add(
            (if of.left {
                alone_in(of, left, right)
            } else {
                Seq::empty()
            }).to_multiset(),
        ),
    decreases left.len(),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    reveal(Seq::filter);
    if left.len() > 0 {
        let (rest, a) = (left.drop_last(), left.last());
        lemma_split(of, rest, right);
        lemma_added(side_by_side(of, rest, right), becomes(of, a, right));
        lemma_added(all_with(of, rest, right), with_partners(of, a, right));
        let none = Seq::<Record>::empty();
        assert(none.push(a) =~= seq![a]);
        if with_partners(of, a, right).len() == 0 {
            assert(with_partners(of, a, right) =~= none);
            assert(alone_in(of, left, right) =~= alone_in(of, rest, right).push(a));
        } else {
            assert(alone_in(of, left, right) =~= alone_in(of, rest, right));
        }
    }
}

/// The rows that pass, of lists that have the same rows.
proof fn lemma_filter_alike(a: Seq<Record>, b: Seq<Record>, f: spec_fn(Record) -> bool)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        a.filter(f).to_multiset() =~= b.filter(f).to_multiset(),
{
    lemma_filter_counts(a, f);
    lemma_filter_counts(b, f);
}

proof fn lemma_filter_counts(a: Seq<Record>, f: spec_fn(Record) -> bool)
    ensures
        forall|x: Record| #[trigger]
            a.filter(f).to_multiset().count(x) == if f(x) {
                a.to_multiset().count(x)
            } else {
                0
            },
    decreases a.len(),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    reveal(Seq::filter);
    if a.len() > 0 {
        let (less, y) = (a.drop_last(), a.last());
        lemma_filter_counts(less, f);
        assert(a =~= less.push(y));
        assert(a.to_multiset() == less.to_multiset().insert(y));
        if f(y) {
            assert(a.filter(f) == less.filter(f).push(y));
            assert(a.filter(f).to_multiset() == less.filter(f).to_multiset().insert(y));
        } else {
            assert(a.filter(f) == less.filter(f));
        }
    } else {
        assert(a.filter(f) =~= a);
        lemma_among(a);
    }
}

/// The rows that each becomes, of lists that have the same rows.
proof fn lemma_map_alike(a: Seq<Record>, b: Seq<Record>, f: spec_fn(Record) -> Record)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        a.map_values(f).to_multiset() == b.map_values(f).to_multiset(),
{
    let found = lemma_some_shuffle(a, b);
    let (x, y) = (a.map_values(f), b.map_values(f));
    lemma_ordered(x, found);
    assert(y =~= found.map_values(|i: int| x[i]));
}

/// The partners of a row, whatever order the second table comes in.
proof fn lemma_partners_alike(of: Sides, a: Record, right: Seq<Record>, other: Seq<Record>)
    requires
        right.to_multiset() == other.to_multiset(),
    ensures
        with_partners(of, a, right).to_multiset() == with_partners(of, a, other).to_multiset(),
        with_partners(of, a, right).len() == with_partners(of, a, other).len(),
{
    broadcast use group_to_multiset_ensures;

    let f = |r: Record| (of.meet)(a, r);
    lemma_filter_alike(right, other, f);
    lemma_map_alike(right.filter(f), other.filter(f), |r: Record| (of.both)(a, r));
    lemma_among(with_partners(of, a, right));
    lemma_among(with_partners(of, a, other));
}

/// The rows side by side, whatever order the second table comes in.
proof fn lemma_right_alike(of: Sides, left: Seq<Record>, right: Seq<Record>, other: Seq<Record>)
    requires
        right.to_multiset() == other.to_multiset(),
    ensures
        side_by_side(of, left, right).to_multiset() =~= side_by_side(of, left, other).to_multiset(),
    decreases left.len(),
{
    broadcast use group_to_multiset_ensures;

    if left.len() > 0 {
        let (rest, a) = (left.drop_last(), left.last());
        lemma_right_alike(of, rest, right, other);
        lemma_partners_alike(of, a, right, other);
        lemma_added(side_by_side(of, rest, right), becomes(of, a, right));
        lemma_added(side_by_side(of, rest, other), becomes(of, a, other));
    }
}

/// The rows side by side of one part of the first table, and then of the other.
proof fn lemma_in_parts(of: Sides, one: Seq<Record>, two: Seq<Record>, right: Seq<Record>)
    ensures
        side_by_side(of, one + two, right) =~= side_by_side(of, one, right) + side_by_side(
            of,
            two,
            right,
        ),
    decreases two.len(),
{
    if two.len() == 0 {
        assert(one + two =~= one);
    } else {
        assert((one + two).drop_last() =~= one + two.drop_last());
        lemma_in_parts(of, one, two.drop_last(), right);
    }
}

/// The rows side by side, whatever order the first table comes in.
proof fn lemma_left_alike(of: Sides, left: Seq<Record>, other: Seq<Record>, right: Seq<Record>)
    requires
        left.to_multiset() == other.to_multiset(),
    ensures
        side_by_side(of, left, right).to_multiset() =~= side_by_side(of, other, right).to_multiset(),
    decreases left.len(),
{
    broadcast use group_to_multiset_ensures, group_multiset_axioms;

    lemma_among(left);
    lemma_among(other);
    if left.len() == 0 {
        assert(left =~= other);
    } else {
        let (rest, a) = (left.drop_last(), left.last());
        assert(left =~= rest.push(a));
        assert(left.contains(a));
        assert(other.contains(a));
        let p = choose|p: int| 0 <= p < other.len() && other[p] == a;
        let (one, two) = (other.take(p), other.skip(p + 1));
        assert(other.remove(p) =~= one + two);
        assert((one + two).to_multiset() =~= rest.to_multiset());
        lemma_left_alike(of, rest, one + two, right);
        let it = seq![a];
        assert(other =~= (one + it) + two);
        lemma_in_parts(of, one + it, two, right);
        lemma_in_parts(of, one, it, right);
        lemma_in_parts(of, one, two, right);
        assert(it.drop_last() =~= Seq::<Record>::empty());
        reveal_with_fuel(side_by_side, 2);
        assert(side_by_side(of, it, right) =~= becomes(of, a, right));
        let (x, y, z) = (
            side_by_side(of, one, right),
            side_by_side(of, two, right),
            becomes(of, a, right),
        );
        lemma_added(side_by_side(of, rest, right), z);
        lemma_added(x + z, y);
        lemma_added(x, z);
        lemma_added(x, y);
    }
}

// ---- The rows of the module
/// Which rows are partners, by the values of their keys, and which side's column stays.
pub(in crate::spl) open spec fn sides(
    a: spec_fn(Record) -> Seq<Value>,
    b: spec_fn(Record) -> Seq<Value>,
    clash: Clash,
    left: bool,
) -> Sides {
    Sides {
        meet: |x: Record, y: Record| is_pair(MissingKey::Same, a(x), b(y)),
        both: |x: Record, y: Record| paired(x, y, clash),
        left,
    }
}

/// The rows of the tuples that are kept.
proof fn lemma_kept_rows(rows: Tuples, f: spec_fn(Record) -> bool)
    ensures
        rows_of(kept(rows, f)) =~= rows_of(rows).filter(f),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        lemma_kept_rows(rows.drop_last(), f);
        assert(rows_of(rows).drop_last() =~= rows_of(rows.drop_last()));
    }
}

/// The pairs of the module.
proof fn lemma_pairs_rows(
    l: Tuples,
    r: Tuples,
    a: spec_fn(Record) -> Seq<Value>,
    b: spec_fn(Record) -> Seq<Value>,
    clash: Clash,
    left: bool,
)
    ensures
        rows_of(pairs_of(MissingKey::Same, l, r, a, b, clash)) =~= all_with(
            sides(a, b, clash, left),
            rows_of(l),
            rows_of(r),
        ),
    decreases l.len(),
{
    let of = sides(a, b, clash, left);
    let each = Seq::new(
        l.len(),
        |i: int| pairs_for(MissingKey::Same, l[i], r, a, b, clash),
    );
    if l.len() == 0 {
        assert(each =~= Seq::<Tuples>::empty());
    } else {
        let less = l.drop_last();
        lemma_pairs_rows(less, r, a, b, clash, left);
        let before = Seq::new(
            less.len(),
            |i: int| pairs_for(MissingKey::Same, less[i], r, a, b, clash),
        );
        assert(each =~= before.push(each.last()));
        before.lemma_flatten_push(each.last());
        assert(rows_of(l).drop_last() =~= rows_of(less));
        let one = l.last();
        let f = |row: Record| is_pair(MissingKey::Same, a(one.row), b(row));
        lemma_kept_rows(r, f);
        assert((|x: Record| (of.meet)(one.row, x)) =~= f);
        assert(rows_of(each.last()) =~= with_partners(of, one.row, rows_of(r))) by {
            assert forall|k: int| 0 <= k < kept(r, f).len() implies rows_of(kept(r, f))[k]
                == #[trigger] kept(r, f)[k].row by {}
        }
        assert(rows_of(before.flatten() + each.last()) =~= rows_of(before.flatten()) + rows_of(
            each.last(),
        ));
    }
}

/// The rows of the module without a partner.
proof fn lemma_alone_rows(
    l: Tuples,
    r: Tuples,
    a: spec_fn(Record) -> Seq<Value>,
    b: spec_fn(Record) -> Seq<Value>,
    clash: Clash,
)
    ensures
        rows_of(without_pair(MissingKey::Same, l, r, a, b)) =~= alone_in(
            sides(a, b, clash, true),
            rows_of(l),
            rows_of(r),
        ),
{
    let of = sides(a, b, clash, true);
    let f = |row: Record|
        !is_out(MissingKey::Same, a(row)) && !has_pair(MissingKey::Same, a(row), r, b);
    let g = |x: Record| with_partners(of, x, rows_of(r)).len() == 0;
    lemma_kept_rows(l, f);
    assert forall|x: Record| #[trigger] f(x) == g(x) by {
        let meets = |y: Record| (of.meet)(x, y);
        lemma_none_pass(rows_of(r), meets);
        if has_pair(MissingKey::Same, a(x), r, b) {
            let j = choose|j: int|
                0 <= j < r.len() && is_pair(MissingKey::Same, a(x), #[trigger] b(r[j].row));
            assert(meets(rows_of(r)[j]));
        }
        if exists|j: int| 0 <= j < r.len() && meets(#[trigger] rows_of(r)[j]) {
            let j = choose|j: int| 0 <= j < r.len() && meets(#[trigger] rows_of(r)[j]);
            assert(is_pair(MissingKey::Same, a(x), b(r[j].row)));
        }
    }
    super::cells::lemma_same_filter(rows_of(l), f, g);
}

/// No row is kept where none passes.
proof fn lemma_none_pass(rows: Seq<Record>, f: spec_fn(Record) -> bool)
    ensures
        rows.filter(f).len() == 0 <==> !exists|j: int| 0 <= j < rows.len() && f(#[trigger] rows[j]),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        let less = rows.drop_last();
        lemma_none_pass(less, f);
        assert forall|j: int| 0 <= j < less.len() implies #[trigger] less[j] == rows[j] by {}
        if exists|j: int| 0 <= j < rows.len() && f(#[trigger] rows[j]) && !f(rows.last()) {
            let j = choose|j: int| 0 <= j < rows.len() && f(#[trigger] rows[j]);
            assert(f(less[j]));
        }
        if f(rows.last()) {
            assert(f(rows[rows.len() - 1]));
        }
    }
}

/// The rows that a `join` gives, `inner` or `left`.
pub(in crate::spl) open spec fn joins(
    l: Tuples,
    r: Tuples,
    a: spec_fn(Record) -> Seq<Value>,
    b: spec_fn(Record) -> Seq<Value>,
    clash: Clash,
    left: bool,
) -> Tuples {
    if left {
        pairs_of(MissingKey::Same, l, r, a, b, clash) + without_pair(MissingKey::Same, l, r, a, b)
    } else {
        pairs_of(MissingKey::Same, l, r, a, b, clash)
    }
}

/// The rows of a `join`, in some order, are those side by side of the two tables, each in its own.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_shuffled(
    l: Tuples,
    r: Tuples,
    a: spec_fn(Record) -> Seq<Value>,
    b: spec_fn(Record) -> Seq<Value>,
    clash: Clash,
    left: bool,
    first: Seq<int>,
    then: Seq<int>,
) -> (found: Seq<int>)
    requires
        is_order(first, l.len()),
        is_order(then, r.len()),
    ensures
        is_order(found, joins(l, r, a, b, clash, left).len()),
        crate::told::arranged::arranged(joins(l, r, a, b, clash, left), found) == side_by_side(
            sides(a, b, clash, left),
            crate::told::arranged::arranged(l, first),
            crate::told::arranged::arranged(r, then),
        ),
{
    use crate::told::arranged::arranged;
    let of = sides(a, b, clash, left);
    let out = joins(l, r, a, b, clash, left);
    let (x, y) = (rows_of(l), rows_of(r));
    let (p, q) = (arranged(l, first), arranged(r, then));
    lemma_ordered(x, first);
    lemma_ordered(y, then);
    assert(p =~= first.map_values(|i: int| x[i]));
    assert(q =~= then.map_values(|i: int| y[i]));
    lemma_pairs_rows(l, r, a, b, clash, left);
    lemma_split(of, x, y);
    let pairs = pairs_of(MissingKey::Same, l, r, a, b, clash);
    if left {
        lemma_alone_rows(l, r, a, b, clash);
        let alone = without_pair(MissingKey::Same, l, r, a, b);
        assert(rows_of(out) =~= rows_of(pairs) + rows_of(alone));
        lemma_added(rows_of(pairs), rows_of(alone));
    } else {
        broadcast use group_to_multiset_ensures, group_multiset_axioms;

        assert(rows_of(out).to_multiset() =~= side_by_side(of, x, y).to_multiset());
    }
    lemma_left_alike(of, x, p, y);
    lemma_right_alike(of, p, y, q);
    let want = side_by_side(of, p, q);
    let found = lemma_some_shuffle(rows_of(out), want);
    assert(arranged(out, found) =~= want);
    found
}

// ---- Where each row stands
/// How many rows the first `n` become.
pub(in crate::spl) open spec fn before_it(
    of: Sides,
    left: Seq<Record>,
    right: Seq<Record>,
    n: int,
) -> int
    decreases n,
{
    if n <= 0 || n > left.len() {
        0
    } else {
        before_it(of, left, right, n - 1) + becomes(of, left[n - 1], right).len()
    }
}

/// The rows that the `n`th row becomes stand behind those of the rows before it.
pub(in crate::spl) proof fn lemma_place(
    of: Sides,
    left: Seq<Record>,
    right: Seq<Record>,
)
    ensures
        side_by_side(of, left, right).len() == before_it(of, left, right, left.len() as int),
        forall|n: int, k: int|
            0 <= n < left.len() && 0 <= k < becomes(of, left[n], right).len() ==> {
                let at = #[trigger] stands_at(of, left, right, n, k);
                &&& 0 <= at < side_by_side(of, left, right).len()
                &&& side_by_side(of, left, right)[at] == becomes(of, left[n], right)[k]
            },
    decreases left.len(),
{
    let m = left.len() as int;
    if m > 0 {
        let less = left.drop_last();
        lemma_place(of, less, right);
        lemma_before_less(of, left, right, m - 1);
        assert forall|n: int, k: int|
            0 <= n < left.len() && 0 <= k < becomes(of, left[n], right).len() implies {
            let at = #[trigger] stands_at(of, left, right, n, k);
            &&& 0 <= at < side_by_side(of, left, right).len()
            &&& side_by_side(of, left, right)[at] == becomes(of, left[n], right)[k]
        } by {
            lemma_before_less(of, left, right, n);
            if n < m - 1 {
                assert(less[n] == left[n]);
                let at = stands_at(of, less, right, n, k);
                assert(side_by_side(of, less, right)[at] == becomes(of, less[n], right)[k]);
            } else {
                lemma_before_grows(of, left, right, m - 1);
            }
        }
    }
}

/// The place of the `k`th row that the `n`th becomes.
pub(in crate::spl) open spec fn stands_at(
    of: Sides,
    left: Seq<Record>,
    right: Seq<Record>,
    n: int,
    k: int,
) -> int {
    before_it(of, left, right, n) + k
}

proof fn lemma_before_grows(of: Sides, left: Seq<Record>, right: Seq<Record>, n: int)
    ensures
        before_it(of, left, right, n) >= 0,
    decreases n,
{
    if 0 < n <= left.len() {
        lemma_before_grows(of, left, right, n - 1);
    }
}

proof fn lemma_before_less(of: Sides, left: Seq<Record>, right: Seq<Record>, n: int)
    requires
        n < left.len(),
    ensures
        before_it(of, left, right, n) == before_it(of, left.drop_last(), right, n),
    decreases n,
{
    if n > 0 {
        lemma_before_less(of, left, right, n - 1);
    }
}

} // verus!

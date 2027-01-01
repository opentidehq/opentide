//! The first rows of each key, in the order that a later node reads the rows in.
//!
//! A `keep` with a `per` gives the first rows of each key as its order has them, and gives them in
//! no order ([`is_first_of_each`]). A language whose tables run in an order says which rows it
//! keeps by going through them: a row stays where fewer than `n` before it have its key
//! ([`is_early`]).
//!
//! What is proved: the rows of the `keep`, arranged in any order that the keys of the order allow,
//! are the rows that are kept by going through *all* rows in one that they allow
//! ([`lemma_first_of_each_arranged`]). That order puts a row that the `keep` took before each that
//! ties with it and that it did not take ([`lemma_taken_first`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::algebra::seqs;
use opentide_semantics::env::{Table, is_order};
use opentide_semantics::function::sorted;
use opentide_semantics::keys::{Group, as_keys, those};
use opentide_semantics::value::{Key, Order, Record, Value, turned};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::arranged::arranged;
use super::groups::{has_key, in_a_group, is_grouped, is_some_of};
use super::parts::{is_first_of_each, upto};
use super::rows::{is_sorted, lemma_sorted_order, lemma_stands_order, stands};

verus! {

// ---- What is said
/// The key of a row that has one at most.
pub open spec fn key_in(keys: Seq<Seq<Value>>) -> Option<Seq<Key>> {
    if keys.len() == 0 {
        None
    } else {
        Some(as_keys(keys[0]))
    }
}

/// Whether a row has a key, and fewer than `n` of the rows before it have the same.
pub open spec fn is_early(
    rows: Seq<Record>,
    key: spec_fn(Record) -> Option<Seq<Key>>,
    n: nat,
    i: int,
) -> bool {
    key(rows[i]) is Some && rows.take(i).filter(|r: Record| key(r) == key(rows[i])).len() < n
}

/// The rows at the places of which a test holds, in their order.
pub open spec fn at_places(rows: Seq<Record>, test: spec_fn(int) -> bool) -> Seq<Record> {
    Seq::new(rows.len(), |i: int| (i, rows[i])).filter(|p: (int, Record)| test(p.0)).map_values(
        |p: (int, Record)| p.1,
    )
}

// ---- An order that takes some rows first
/// How the rows of two numbers stand.
spec fn by_row(
    rows: Table,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    i: int,
    j: int,
) -> Order {
    stands(by, as_keys(values(rows[i].row)), as_keys(values(rows[j].row)), by.len())
}

/// Where a number stands in some, or after them all.
spec fn rank(of: Seq<int>, i: int) -> int {
    if of.contains(i) {
        of.index_of(i)
    } else {
        of.len() as int
    }
}

/// How two numbers stand: as their rows do, and where those tie, as `of` has them.
spec fn ranked(
    rows: Table,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    of: Seq<int>,
) -> spec_fn(int, int) -> Order {
    |i: int, j: int|
        match by_row(rows, by, values, i, j) {
            Order::Tied => if rank(of, i) < rank(of, j) {
                Order::Before
            } else if rank(of, i) == rank(of, j) {
                Order::Tied
            } else {
                Order::After
            },
            said => said,
        }
}

proof fn lemma_row_order(
    rows: Table,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    i: int,
    j: int,
    k: int,
)
    ensures
        by_row(rows, by, values, j, i) == turned(by_row(rows, by, values, i, j)),
        !(by_row(rows, by, values, i, j) is After) && !(by_row(rows, by, values, j, k) is After)
            ==> !(by_row(rows, by, values, i, k) is After),
{
    hide(stands);
    lemma_stands_order(
        by,
        as_keys(values(rows[i].row)),
        as_keys(values(rows[j].row)),
        as_keys(values(rows[k].row)),
    );
}

/// `ranked` is an order.
proof fn lemma_ranked(
    rows: Table,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    of: Seq<int>,
    i: int,
    j: int,
    k: int,
)
    ensures
        ranked(rows, by, values, of)(j, i) == turned(ranked(rows, by, values, of)(i, j)),
        !(ranked(rows, by, values, of)(i, j) is After) && !(ranked(rows, by, values, of)(
            j,
            k,
        ) is After) ==> !(ranked(rows, by, values, of)(i, k) is After),
{
    hide(by_row);
    lemma_row_order(rows, by, values, i, j, k);
    lemma_row_order(rows, by, values, k, i, j);
    lemma_row_order(rows, by, values, j, k, i);
    lemma_row_order(rows, by, values, i, k, j);
}

/// Whether some numbers come first among those that tie with them, in their own order.
spec fn taken_first(
    rows: Table,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    of: Seq<int>,
    all: Seq<int>,
) -> bool {
    forall|i: int, j: int|
        #![trigger all[i], all[j]]
        0 <= i < j < all.len() && of.contains(all[j]) ==> if of.contains(all[i]) {
            of.index_of(all[i]) < of.index_of(all[j])
        } else {
            by_row(rows, by, values, all[i], all[j]) is Before
        }
}

/// There is an order of all rows in which some, that stand in no wrong order, come first among
/// those that tie with them.
#[verifier::spinoff_prover]
proof fn lemma_taken_first(
    rows: Table,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    of: Seq<int>,
) -> (all: Seq<int>)
    requires
        of.no_duplicates(),
        is_sorted(rows, of, by, values),
        forall|i: int| 0 <= i < of.len() ==> 0 <= #[trigger] of[i] < rows.len(),
    ensures
        is_order(all, rows.len()),
        is_sorted(rows, all, by, values),
        taken_first(rows, by, values, of, all),
{
    hide(stands);
    let numbers = Seq::new(rows.len(), |i: int| i);
    let cmp = ranked(rows, by, values, of);
    let all = sorted(numbers, cmp);
    assert forall|a: int, b: int| #[trigger] cmp(b, a) == turned(cmp(a, b)) by {
        lemma_ranked(rows, by, values, of, a, b, a);
    }
    assert forall|a: int, b: int, c: int|
        !(#[trigger] cmp(a, b) is After) && !(#[trigger] cmp(b, c) is After) implies !(cmp(
        a,
        c,
    ) is After) by {
        lemma_ranked(rows, by, values, of, a, b, c);
    }
    lemma_sorted_order(numbers, cmp, |i: int| i);
    assert forall|i: int| 0 <= i < all.len() implies 0 <= #[trigger] all[i] < rows.len() by {
        assert(numbers.contains(all[i]));
    }
    assert forall|i: int, j: int| #![trigger all[i], all[j]] 0 <= i < j < all.len() implies !(
    by_row(rows, by, values, all[i], all[j]) is After) && (of.contains(all[j]) ==> if of.contains(
        all[i],
    ) {
        of.index_of(all[i]) < of.index_of(all[j])
    } else {
        by_row(rows, by, values, all[i], all[j]) is Before
    }) by {
        let (a, b) = (all[i], all[j]);
        assert(!(cmp(a, b) is After));
        assert(a != b);
        if of.contains(a) && of.contains(b) {
            let (p, q) = (of.index_of(a), of.index_of(b));
            assert(of[p] == a && of[q] == b);
            if q < p {
                assert(!(by_row(rows, by, values, of[q], of[p]) is After));
                lemma_row_order(rows, by, values, a, b, a);
            }
        } else if of.contains(b) {
            assert(of[of.index_of(b)] == b);
        }
    }
    assert(is_sorted(rows, all, by, values)) by {
        assert forall|i: int, j: int| #![trigger all[i], all[j]] 0 <= i < j < all.len() implies !(
        stands(
            by,
            as_keys(values(rows[all[i]].row)),
            as_keys(values(rows[all[j]].row)),
            by.len(),
        ) is After) by {
            assert(!(by_row(rows, by, values, all[i], all[j]) is After));
        }
    }
    all
}

// ---- Some of an order
/// Two lists of the same numbers, each once, in one order are the same.
proof fn lemma_one_order(a: Seq<int>, b: Seq<int>)
    requires
        a.no_duplicates(),
        b.no_duplicates(),
        forall|x: int| #[trigger] a.contains(x) <==> b.contains(x),
        forall|i: int, j: int|
            #![trigger a[i], a[j]]
            0 <= i < j < a.len() ==> b.index_of(a[i]) < b.index_of(a[j]),
    ensures
        a == b,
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
        assert(a.contains(x));
        assert(b.contains(x));
        let k = b.index_of(x);
        assert(b[k] == x);
        if k < b.len() - 1 {
            let y = b.last();
            assert(b.contains(y));
            assert(a.contains(y));
            let i = a.index_of(y);
            assert(a[i] == y);
            assert(b.index_of(y) == b.len() - 1) by {
                assert(b[b.index_of(y)] == y);
            }
            assert(y != x);
            assert(i < a.len() - 1);
            assert(b.index_of(a[i]) < b.index_of(a[a.len() - 1]));
        }
        let (front, rest) = (a.drop_last(), b.drop_last());
        assert forall|z: int| #[trigger] front.contains(z) <==> rest.contains(z) by {
            if front.contains(z) {
                let i = front.index_of(z);
                assert(a[i] == z);
                assert(a.contains(z));
                let j = b.index_of(z);
                assert(b[j] == z);
                assert(z != x);
                assert(rest[j] == z);
            }
            if rest.contains(z) {
                let i = rest.index_of(z);
                assert(b[i] == z);
                assert(b.contains(z));
                assert(a.contains(z));
                let j = a.index_of(z);
                assert(a[j] == z);
                assert(z != x);
                assert(front[j] == z);
            }
        }
        assert forall|i: int, j: int|
            #![trigger front[i], front[j]]
            0 <= i < j < front.len() implies rest.index_of(front[i]) < rest.index_of(front[j]) by {
            assert(a[i] == front[i] && a[j] == front[j]);
            assert(front.contains(front[i]) && front.contains(front[j]));
            assert(rest.contains(front[i]) && rest.contains(front[j]));
            lemma_place_in(rest, b, front[i]);
            lemma_place_in(rest, b, front[j]);
        }
        lemma_one_order(front, rest);
        assert(a =~= front.push(x));
        assert(b =~= rest.push(x));
    }
}

/// A number stands where it does in the first of some.
proof fn lemma_place_in(rest: Seq<int>, all: Seq<int>, x: int)
    requires
        all.no_duplicates(),
        all.len() > 0,
        rest == all.drop_last(),
        rest.contains(x),
    ensures
        rest.index_of(x) == all.index_of(x),
{
    let i = rest.index_of(x);
    assert(rest[i] == x);
    assert(all[i] == x);
    assert(all.contains(x));
    assert(all[all.index_of(x)] == x);
}

/// A filter keeps the order.
proof fn lemma_filter_order(all: Seq<int>, f: spec_fn(int) -> bool)
    requires
        all.no_duplicates(),
    ensures
        all.filter(f).no_duplicates(),
        forall|x: int| #[trigger] all.filter(f).contains(x) <==> all.contains(x) && f(x),
        forall|i: int, j: int|
            #![trigger all.filter(f)[i], all.filter(f)[j]]
            0 <= i < j < all.filter(f).len() ==> all.index_of(all.filter(f)[i]) < all.index_of(
                all.filter(f)[j],
            ),
    decreases all.len(),
{
    reveal(Seq::filter);
    if all.len() > 0 {
        let (rest, last) = (all.drop_last(), all.last());
        lemma_filter_order(rest, f);
        let (had, some) = (rest.filter(f), all.filter(f));
        assert(some == if f(last) {
            had.push(last)
        } else {
            had
        });
        assert(all.contains(last)) by {
            assert(all[all.len() - 1] == last);
        }
        assert(all.index_of(last) == all.len() - 1) by {
            assert(all[all.index_of(last)] == last);
        }
        assert(!rest.contains(last)) by {
            if rest.contains(last) {
                assert(all[rest.index_of(last)] == last);
            }
        }
        assert forall|x: int| all.contains(x) <==> rest.contains(x) || x == last by {
            if rest.contains(x) {
                assert(all[rest.index_of(x)] == x);
            }
            if all.contains(x) && x != last {
                assert(rest[all.index_of(x)] == x);
            }
        }
        assert forall|x: int| #[trigger] some.contains(x) <==> all.contains(x) && f(x) by {
            if had.contains(x) {
                assert(some[had.index_of(x)] == x);
            }
            if some.contains(x) && !had.contains(x) {
                let i = some.index_of(x);
                assert(some[i] == x);
                if i < had.len() {
                    assert(had[i] == x);
                }
            }
            if f(last) {
                assert(some[some.len() - 1] == last);
            }
        }
        assert forall|i: int, j: int|
            #![trigger some[i], some[j]]
            0 <= i < j < some.len() implies some[i] != some[j] && all.index_of(some[i])
            < all.index_of(some[j]) by {
            assert(some[i] == had[i]);
            assert(had.contains(had[i]));
            assert(rest.contains(had[i]));
            lemma_place_in(rest, all, had[i]);
            if j < had.len() {
                assert(some[j] == had[j]);
                assert(had.contains(had[j]));
                assert(rest.contains(had[j]));
                lemma_place_in(rest, all, had[j]);
            } else {
                assert(0 <= rest.index_of(had[i]) < rest.len()) by {
                    assert(rest[rest.index_of(had[i])] == had[i]);
                }
            }
        }
    }
}

/// Those that come first among their ties, picked from all, are in the order they had.
proof fn lemma_taken_kept(
    rows: Table,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    of: Seq<int>,
    all: Seq<int>,
)
    requires
        of.no_duplicates(),
        forall|i: int| 0 <= i < of.len() ==> 0 <= #[trigger] of[i] < rows.len(),
        is_order(all, rows.len()),
        taken_first(rows, by, values, of, all),
    ensures
        all.filter(|x: int| of.contains(x)) == of,
{
    hide(by_row);
    let member = |x: int| of.contains(x);
    let some = all.filter(member);
    lemma_filter_order(all, member);
    assert forall|x: int| #[trigger] some.contains(x) <==> of.contains(x) by {
        if of.contains(x) {
            assert(of[of.index_of(x)] == x);
            super::arranged::lemma_order_has(all, rows.len(), x);
        }
    }
    assert forall|i: int, j: int|
        #![trigger some[i], some[j]]
        0 <= i < j < some.len() implies of.index_of(some[i]) < of.index_of(some[j]) by {
        assert(some.contains(some[i]) && some.contains(some[j]));
        let (p, q) = (all.index_of(some[i]), all.index_of(some[j]));
        assert(all.contains(some[i]) && all.contains(some[j]));
        assert(all[p] == some[i] && all[q] == some[j]);
        assert(p < q);
    }
    lemma_one_order(some, of);
}

/// A filter of what two tests say the same of.
pub proof fn lemma_kept_alike<A>(s: Seq<A>, f: spec_fn(A) -> bool, g: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> f(#[trigger] s[i]) == g(s[i]),
    ensures
        s.filter(f) == s.filter(g),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        assert forall|i: int| 0 <= i < s.len() - 1 implies f(#[trigger] s.drop_last()[i]) == g(
            s.drop_last()[i],
        ) by {
            assert(s.drop_last()[i] == s[i]);
        }
        lemma_kept_alike(s.drop_last(), f, g);
        assert(s.last() == s[s.len() - 1]);
    }
}

/// The rows at the places of which two tests say the same.
pub proof fn lemma_places_alike(rows: Seq<Record>, f: spec_fn(int) -> bool, g: spec_fn(int) -> bool)
    requires
        forall|i: int| 0 <= i < rows.len() ==> #[trigger] f(i) == g(i),
    ensures
        at_places(rows, f) == at_places(rows, g),
{
    let all = Seq::new(rows.len(), |i: int| (i, rows[i]));
    let (a, b) = (|p: (int, Record)| f(p.0), |p: (int, Record)| g(p.0));
    assert forall|i: int| 0 <= i < all.len() implies a(#[trigger] all[i]) == b(all[i]) by {
        assert(f(i) == g(i));
    }
    lemma_kept_alike(all, a, b);
}

/// The rows of an order at the places whose numbers a test keeps are those of the numbers it
/// keeps.
proof fn lemma_places_kept(rows: Table, all: Seq<int>, keep: spec_fn(int) -> bool)
    ensures
        at_places(arranged(rows, all), |i: int| keep(all[i])) == arranged(rows, all.filter(keep)),
{
    let n = all.len();
    let numbers = Seq::new(n, |i: int| i);
    let run = arranged(rows, all);
    let pair = |i: int| (i, run[i]);
    let pairs = Seq::new(run.len(), |i: int| (i, run[i]));
    let test = |p: (int, Record)| keep(all[p.0]);
    assert(numbers.map_values(pair) =~= pairs);
    seqs::lemma_filter_map(numbers, pair, test);
    let at = |i: int| all[i];
    assert(numbers.map_values(at) =~= all);
    seqs::lemma_filter_map(numbers, at, keep);
    let (f, g) = (|i: int| test(pair(i)), |i: int| keep(at(i)));
    lemma_kept_alike(numbers, f, g);
    let left = numbers.filter(f);
    seqs::lemma_filter_some(numbers, f);
    assert forall|k: int| 0 <= k < left.len() implies 0 <= #[trigger] left[k] < n by {
        lemma_filter_from(numbers, f, k);
    }
    assert(at_places(run, |i: int| keep(all[i])) =~= arranged(rows, all.filter(keep))) by {
        let test_too = |p: (int, Record)| (|i: int| keep(all[i]))(p.0);
        lemma_kept_alike(pairs, test, test_too);
        assert(at_places(run, |i: int| keep(all[i])) =~= left.map_values(pair).map_values(
            |p: (int, Record)| p.1,
        ));
        assert(all.filter(keep) == left.map_values(at));
    }
}

/// What a filter keeps is there.
proof fn lemma_filter_from<A>(s: Seq<A>, f: spec_fn(A) -> bool, k: int)
    requires
        0 <= k < s.filter(f).len(),
    ensures
        s.contains(s.filter(f)[k]),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let rest = s.drop_last();
        if k < rest.filter(f).len() {
            lemma_filter_from(rest, f, k);
            let i = rest.index_of(rest.filter(f)[k]);
            assert(rest[i] == rest.filter(f)[k]);
            assert(s[i] == rest[i]);
        } else {
            assert(s[s.len() - 1] == s.last());
        }
    }
}

// ---- Groups
/// Each of a list of lists is in one of them.
proof fn lemma_flat_has(all: Seq<Seq<int>>, x: int)
    ensures
        all.flatten().contains(x) <==> exists|g: int|
            0 <= g < all.len() && (#[trigger] all[g]).contains(x),
    decreases all.len(),
{
    if all.len() > 0 {
        let (first, rest) = (all.first(), all.drop_first());
        lemma_flat_has(rest, x);
        let whole = first + rest.flatten();
        assert(all.flatten() == whole);
        if whole.contains(x) {
            let i = whole.index_of(x);
            assert(whole[i] == x);
            if i < first.len() {
                assert(first[i] == x);
                assert(all[0].contains(x));
            } else {
                assert(rest.flatten()[i - first.len()] == x);
                let g = choose|g: int| 0 <= g < rest.len() && (#[trigger] rest[g]).contains(x);
                assert(all[g + 1] == rest[g]);
            }
        }
        if exists|g: int| 0 <= g < all.len() && (#[trigger] all[g]).contains(x) {
            let g = choose|g: int| 0 <= g < all.len() && (#[trigger] all[g]).contains(x);
            if g == 0 {
                assert(whole[first.index_of(x)] == x);
            } else {
                assert(rest[g - 1] == all[g]);
                let i = rest.flatten().index_of(x);
                assert(whole[first.len() + i] == x);
            }
        }
    }
}

/// Lists that have no number twice nor one in common have none twice in all.
proof fn lemma_flat_once(all: Seq<Seq<int>>)
    requires
        forall|g: int| 0 <= g < all.len() ==> (#[trigger] all[g]).no_duplicates(),
        forall|g: int, h: int, x: int|
            0 <= g < h < all.len() && #[trigger] all[g].contains(x) ==> !#[trigger] all[h].contains(
                x,
            ),
    ensures
        all.flatten().no_duplicates(),
    decreases all.len(),
{
    if all.len() > 0 {
        let (first, rest) = (all.first(), all.drop_first());
        assert forall|g: int| 0 <= g < rest.len() implies (#[trigger] rest[g]).no_duplicates() by {
            assert(rest[g] == all[g + 1]);
        }
        assert forall|g: int, h: int, x: int|
            0 <= g < h < rest.len() && #[trigger] rest[g].contains(
                x,
            ) implies !#[trigger] rest[h].contains(x) by {
            assert(all[g + 1].contains(x));
            assert(rest[h] == all[h + 1]);
        }
        lemma_flat_once(rest);
        let (more, whole) = (rest.flatten(), first + rest.flatten());
        assert(all.flatten() == whole);
        assert(first == all[0]);
        assert forall|i: int, j: int| 0 <= i < j < whole.len() implies whole[i] != whole[j] by {
            if j < first.len() {
                assert(first[i] != first[j]);
            } else if i >= first.len() {
                assert(more[i - first.len()] != more[j - first.len()]);
            } else if whole[i] == whole[j] {
                let x = whole[i];
                assert(first[i] == x);
                assert(more[j - first.len()] == x);
                lemma_flat_has(rest, x);
                assert(more.contains(x));
                let h = choose|h: int| 0 <= h < rest.len() && (#[trigger] rest[h]).contains(x);
                assert(rest[h] == all[h + 1]);
                assert(all[0].contains(x));
                assert(!all[h + 1].contains(x));
            }
        }
    }
}

/// All of some, each once, are those.
proof fn lemma_turn_has(turn: Seq<int>, of: Seq<int>)
    requires
        is_some_of(turn, of, of.len()),
        of.no_duplicates(),
    ensures
        turn.no_duplicates(),
        forall|x: int| #[trigger] turn.contains(x) <==> of.contains(x),
{
    turn.unique_seq_to_set();
    of.unique_seq_to_set();
    assert(turn.to_set().subset_of(of.to_set()));
    vstd::set_lib::lemma_subset_equality(turn.to_set(), of.to_set());
    assert forall|x: int| #[trigger] turn.contains(x) <==> of.contains(x) by {
        assert(turn.to_set().contains(x) <==> of.to_set().contains(x));
    }
}

/// Some that are each there once are no more than those they are of.
proof fn lemma_no_more(some: Seq<int>, of: Seq<int>)
    requires
        some.no_duplicates(),
        of.no_duplicates(),
        forall|x: int| #[trigger] some.contains(x) ==> of.contains(x),
    ensures
        some.len() <= of.len(),
{
    some.unique_seq_to_set();
    of.unique_seq_to_set();
    assert(some.to_set().subset_of(of.to_set())) by {
        assert forall|x: int| some.to_set().contains(x) implies of.to_set().contains(x) by {
            assert(some.contains(x));
        }
    }
    vstd::set_lib::lemma_len_subset(some.to_set(), of.to_set());
}

/// What a row's key says of its group, and which of the group are taken.
#[verifier::spinoff_prover]
proof fn lemma_one_early(
    rows: Table,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    of: Seq<int>,
    all: Seq<int>,
    turn: Seq<int>,
    n: nat,
    i: int,
)
    requires
        is_order(all, rows.len()),
        taken_first(rows, by, values, of, all),
        turn.no_duplicates(),
        is_sorted(rows, turn, by, values),
        0 <= i < all.len(),
        turn.contains(all[i]),
        forall|x: int| #[trigger]
            turn.contains(x) ==> 0 <= x < rows.len() && (of.contains(x) <==> upto(turn, n).contains(
                x,
            )),
    ensures
        all.take(i).filter(|x: int| turn.contains(x)).len() < n <==> of.contains(all[i]),
{
    hide(stands);
    let (x, first) = (all[i], upto(turn, n));
    let early = all.take(i);
    let same = |y: int| turn.contains(y);
    let before = early.filter(same);
    lemma_filter_order(early, same);
    assert forall|y: int| #[trigger] first.contains(y) implies turn.contains(y) by {
        assert(turn[first.index_of(y)] == y);
    }
    if of.contains(x) {
        assert forall|y: int| #[trigger] before.contains(y) implies first.contains(y) && y != x by {
            let j = early.index_of(y);
            assert(early[j] == y);
            assert(all[j] == y && j < i);
            if !first.contains(y) {
                assert(!of.contains(y));
                assert(by_row(rows, by, values, all[j], all[i]) is Before);
                let (p, q) = (first.index_of(x), turn.index_of(y));
                assert(first[p] == x);
                assert(turn[p] == x && turn[q] == y);
                assert(p < q) by {
                    if q < first.len() {
                        assert(first[q] == y);
                    }
                }
                assert(!(by_row(rows, by, values, turn[p], turn[q]) is After));
                lemma_row_order(rows, by, values, y, x, y);
            }
        }
        let k = first.index_of(x);
        assert(first[k] == x);
        assert(first.no_duplicates());
        let rest = first.remove(k);
        assert(rest.no_duplicates());
        assert forall|y: int| #[trigger] before.contains(y) implies rest.contains(y) by {
            let j = first.index_of(y);
            assert(first[j] == y);
            assert(rest[if j < k {
                j
            } else {
                j - 1
            }] == y);
        }
        lemma_no_more(before, rest);
    } else {
        let q = turn.index_of(x);
        assert(turn[q] == x);
        assert(first.len() == n && q >= n) by {
            if q < first.len() {
                assert(first[q] == x);
            }
        }
        assert forall|m: int| #[trigger] first.contains(m) implies before.contains(m) by {
            let p = first.index_of(m);
            assert(first[p] == m && turn[p] == m);
            assert(p < q);
            assert(!(by_row(rows, by, values, turn[p], turn[q]) is After));
            assert(turn.contains(m));
            assert(of.contains(m));
            super::arranged::lemma_order_has(all, rows.len(), m);
            let j = all.index_of(m);
            assert(all[j] == m);
            if j > i {
                assert(by_row(rows, by, values, all[i], all[j]) is Before);
                lemma_row_order(rows, by, values, x, m, x);
            }
            assert(j < i);
            assert(early[j] == m);
        }
        assert(first.no_duplicates());
        lemma_no_more(first, before);
    }
}

/// The groups of a table, as an order of their rows has them.
spec fn is_turned(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    turns: Seq<Seq<int>>,
) -> bool {
    &&& is_grouped(rows, keys, groups)
    &&& turns.len() == groups.len()
    &&& forall|g: int|
        0 <= g < groups.len() ==> is_some_of(
            #[trigger] turns[g],
            groups[g].rows,
            groups[g].rows.len(),
        ) && is_sorted(rows, turns[g], by, values)
}

/// The rows of one group are those with its key, each once.
proof fn lemma_group_has(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    turns: Seq<Seq<int>>,
    g: int,
)
    requires
        is_turned(rows, keys, by, values, groups, turns),
        forall|i: int| 0 <= i < rows.len() ==> keys(#[trigger] rows[i].row).len() <= 1,
        0 <= g < groups.len(),
    ensures
        turns[g].no_duplicates(),
        is_sorted(rows, turns[g], by, values),
        forall|x: int| #[trigger]
            turns[g].contains(x) <==> 0 <= x < rows.len() && key_in(keys(rows[x].row)) == Some(
                as_keys(groups[g].values),
            ),
{
    hide(stands);
    let one = groups[g];
    assert(is_some_of(turns[g], groups[g].rows, groups[g].rows.len()));
    assert(one.rows.no_duplicates());
    lemma_turn_has(turns[g], one.rows);
    assert forall|x: int| #[trigger]
        turns[g].contains(x) <==> 0 <= x < rows.len() && key_in(keys(rows[x].row)) == Some(
            as_keys(groups[g].values),
        ) by {
        assert(groups[g].rows.contains(x) <==> 0 <= x < rows.len() && has_key(
            keys(rows[x].row),
            groups[g].values,
        ));
        if 0 <= x < rows.len() {
            let own = keys(rows[x].row);
            assert(own.len() <= 1);
            if own.len() == 1 {
                assert(as_keys(own[0]) == as_keys(groups[g].values) ==> has_key(
                    own,
                    groups[g].values,
                ));
            }
        }
    }
}

/// The rows that a `keep` takes of each key, arranged, are those that going through all rows in
/// one of their orders keeps.
#[verifier::spinoff_prover]
pub proof fn lemma_first_of_each_arranged(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    n: nat,
    out: Table,
    left: Seq<int>,
) -> (all: Seq<int>)
    requires
        is_first_of_each(rows, keys, by, values, n, out),
        forall|i: int| 0 <= i < rows.len() ==> keys(#[trigger] rows[i].row).len() <= 1,
        is_order(left, out.len()),
        is_sorted(out, left, by, values),
    ensures
        forall|i: int| 0 <= i < out.len() ==> rows.contains(#[trigger] out[i]),
        is_order(all, rows.len()),
        is_sorted(rows, all, by, values),
        arranged(out, left) == at_places(
            arranged(rows, all),
            |i: int| is_early(arranged(rows, all), |r: Record| key_in(keys(r)), n, i),
        ),
{
    hide(stands);
    hide(is_grouped);
    let (groups, turns) = choose|groups: Seq<Group>, turns: Seq<Seq<int>>|
        #![trigger groups.len(), turns.len()]
        is_turned(rows, keys, by, values, groups, turns) && out == those(
            rows,
            Seq::new(groups.len(), |g: int| upto(turns[g], n)).flatten(),
        );
    let firsts = Seq::new(groups.len(), |g: int| upto(turns[g], n));
    let picked = firsts.flatten();
    let key = |r: Record| key_in(keys(r));
    assert forall|g: int| 0 <= g < groups.len() implies (#[trigger] firsts[g]).no_duplicates()
        && forall|x: int| #[trigger] firsts[g].contains(x) ==> turns[g].contains(x) by {
        lemma_group_has(rows, keys, by, values, groups, turns, g);
        assert forall|x: int| #[trigger] firsts[g].contains(x) implies turns[g].contains(x) by {
            assert(turns[g][firsts[g].index_of(x)] == x);
        }
    }
    assert forall|g: int, h: int, x: int|
        #![trigger turns[g], turns[h].contains(x)]
        #![trigger turns[g].contains(x), turns[h]]
        0 <= g < groups.len() && 0 <= h < groups.len() && turns[g].contains(x) && turns[h].contains(
            x,
        ) implies g == h by {
        lemma_group_has(rows, keys, by, values, groups, turns, g);
        lemma_group_has(rows, keys, by, values, groups, turns, h);
        reveal(is_grouped);
        assert(as_keys(groups[g].values) == as_keys(groups[h].values));
    }
    assert forall|g: int, h: int, x: int|
        0 <= g < h < firsts.len() && #[trigger] firsts[g].contains(
            x,
        ) implies !#[trigger] firsts[h].contains(x) by {
        if firsts[h].contains(x) {
            assert(turns[g].contains(x) && turns[h].contains(x));
        }
    }
    lemma_flat_once(firsts);
    assert forall|k: int| 0 <= k < picked.len() implies 0 <= #[trigger] picked[k] < rows.len() by {
        assert(picked.contains(picked[k]));
        lemma_flat_has(firsts, picked[k]);
        let g = choose|g: int| 0 <= g < firsts.len() && (#[trigger] firsts[g]).contains(picked[k]);
        lemma_group_has(rows, keys, by, values, groups, turns, g);
        assert(turns[g].contains(picked[k]));
    }
    assert forall|i: int| 0 <= i < out.len() implies rows.contains(#[trigger] out[i]) by {
        assert(out[i] == rows[picked[i]]);
    }
    let of = left.map_values(|i: int| picked[i]);
    assert forall|i: int| 0 <= i < of.len() implies of[i] == picked[left[i]] && 0 <= left[i]
        < picked.len() && out[left[i]] == rows[#[trigger] of[i]] by {}
    assert(of.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < j < of.len() implies of[i] != of[j] by {
            assert(left[i] != left[j]);
        }
    }
    assert forall|x: int| #[trigger] of.contains(x) <==> picked.contains(x) by {
        if of.contains(x) {
            assert(of[of.index_of(x)] == x);
        }
        if picked.contains(x) {
            let k = picked.index_of(x);
            assert(picked[k] == x);
            super::arranged::lemma_order_has(left, out.len(), k);
            assert(of[left.index_of(k)] == x);
        }
    }
    assert(is_sorted(rows, of, by, values)) by {
        assert forall|i: int, j: int| #![trigger of[i], of[j]] 0 <= i < j < of.len() implies !(
        stands(
            by,
            as_keys(values(rows[of[i]].row)),
            as_keys(values(rows[of[j]].row)),
            by.len(),
        ) is After) by {
            assert(out[left[i]] == rows[of[i]] && out[left[j]] == rows[of[j]]);
        }
    }
    let all = lemma_taken_first(rows, by, values, of);
    lemma_taken_kept(rows, by, values, of, all);
    let run = arranged(rows, all);
    let member = |x: int| of.contains(x);
    let early = |i: int| is_early(run, key, n, i);
    assert forall|i: int| 0 <= i < run.len() implies (|i: int| member(all[i]))(i)
        == #[trigger] early(i) by {
        let x = all[i];
        assert(run[i] == rows[x].row);
        if key(run[i]) is Some {
            let own = keys(rows[x].row);
            assert(in_a_group(groups, own[0])) by {
                reveal(is_grouped);
            }
            let g = choose|g: int|
                0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(own[0]);
            lemma_group_has(rows, keys, by, values, groups, turns, g);
            assert(turns[g].contains(x));
            assert forall|y: int| #[trigger] turns[g].contains(y) implies 0 <= y < rows.len() && (
            of.contains(y) <==> upto(turns[g], n).contains(y)) by {
                lemma_flat_has(firsts, y);
                if of.contains(y) {
                    assert(picked.contains(y));
                    let h = choose|h: int|
                        0 <= h < firsts.len() && (#[trigger] firsts[h]).contains(y);
                    assert(turns[h].contains(y));
                    assert(h == g);
                }
                if firsts[g].contains(y) {
                    assert(picked.contains(y));
                }
            }
            lemma_one_early(rows, by, values, of, all, turns[g], n, i);
            let row = |y: int| rows[y].row;
            let same = |r: Record| key(r) == key(run[i]);
            assert(run.take(i) =~= all.take(i).map_values(row));
            seqs::lemma_filter_map(all.take(i), row, same);
            let (f, h) = (|y: int| same(row(y)), |y: int| turns[g].contains(y));
            assert forall|j: int| 0 <= j < all.take(i).len() implies f(#[trigger] all.take(i)[j])
                == h(all.take(i)[j]) by {
                assert(0 <= all[j] < rows.len());
            }
            lemma_kept_alike(all.take(i), f, h);
            assert(run.take(i).filter(same).len() == all.take(i).filter(h).len());
        } else if of.contains(x) {
            assert(picked.contains(x));
            lemma_flat_has(firsts, x);
            let g = choose|g: int| 0 <= g < firsts.len() && (#[trigger] firsts[g]).contains(x);
            lemma_group_has(rows, keys, by, values, groups, turns, g);
            assert(turns[g].contains(x));
        }
    }
    lemma_places_alike(run, |i: int| member(all[i]), early);
    lemma_places_kept(rows, all, member);
    assert(arranged(out, left) =~= arranged(rows, of));
    all
}

} // verus!

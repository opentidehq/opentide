//! The order a run sends Falco definitions and Splunk search macros in: each
//! after what it needs on the tenant (sysdig-falco-1.0 and splunk-macros-1.0,
//! "Ordering").
//!
//! An entry dropped here is never sent and no row says so; one that goes
//! before what it needs is refused by the tenant. So the order is one
//! function, on positions alone, and proved (#4804).
//!
//! Proved with Verus, on [`needs_first`]: every position comes out exactly
//! once, after each position it needs, unless that one needs it back through
//! a cycle. That entries with no need between them keep the order they came
//! in is held by tests. A normal build erases the specs and proofs.

use vstd::prelude::*;

/// *items*, each after the ones it needs: `needs[i]` holds the positions of
/// what item `i` needs. A cycle is broken where it closes; otherwise the items
/// stay in the order given.
pub(crate) fn after_needs<T>(items: Vec<T>, needs: &[Vec<usize>]) -> Vec<T> {
    debug_assert_eq!(items.len(), needs.len());
    let mut slots: Vec<Option<T>> = items.into_iter().map(Some).collect();
    needs_first(needs)
        .into_iter()
        .filter_map(|at| slots[at].take())
        .collect()
}

/// The positions of `needs`, each after the positions it needs: a walk in
/// depth from each position in turn, on a stack of its own, so a long chain
/// can't exhaust the thread's. A position that is not one of `needs` is no
/// need.
#[verus_spec(r => ensures is_order(needs@, r@))]
fn needs_first(needs: &[Vec<usize>]) -> Vec<usize> {
    let mut seen: Vec<bool> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            seen.len() <= needs.len(),
            forall|i: int| 0 <= i < seen.len() ==> !#[trigger] seen@[i],
        decreases needs.len() - seen.len(),
    ))]
    while seen.len() < needs.len() {
        seen.push(false);
    }
    let mut out: Vec<usize> = Vec::with_capacity(needs.len());
    let mut start = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= needs.len(),
            walked(needs@, seen@, out@, Seq::empty()),
            forall|i: int| 0 <= i < start ==> #[trigger] seen@[i],
        decreases needs.len() - start,
    ))]
    while start < needs.len() {
        if !seen[start] {
            // The positions being walked, each with how many of its needs
            // were looked at.
            let mut stack: Vec<(usize, usize)> = Vec::new();
            proof! {
                lemma_push(needs@, seen@, out@, Seq::empty(), start);
            }
            seen.set(start, true);
            stack.push((start, 0));
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    start < needs.len(),
                    walked(needs@, seen@, out@, stack@),
                    forall|i: int| 0 <= i <= start ==> #[trigger] seen@[i],
                decreases
                    needs.len() - out.len() - stack.len(),
                    stack.len(),
                    if stack.len() > 0 {
                        needs@[stack@.last().0 as int].len() - stack@.last().1
                    } else {
                        0
                    },
            ))]
            while !stack.is_empty() {
                proof! {
                    lemma_room(needs@, seen@, out@, stack@);
                }
                let top = stack.len() - 1;
                let (at, next) = stack[top];
                if next < needs[at].len() {
                    let need = needs[at][next];
                    proof! {
                        lemma_looked(needs@, seen@, out@, stack@);
                    }
                    stack.set(top, (at, next + 1));
                    if need < needs.len() && !seen[need] {
                        proof! {
                            lemma_push(needs@, seen@, out@, stack@, need);
                        }
                        seen.set(need, true);
                        stack.push((need, 0));
                        proof! {
                            lemma_room(needs@, seen@, out@, stack@);
                        }
                    }
                } else {
                    proof! {
                        lemma_pop(needs@, seen@, out@, stack@);
                    }
                    stack.pop();
                    out.push(at);
                }
            }
            proof! { assert(stack@ =~= Seq::empty()); }
        }
        start += 1;
    }
    proof! { lemma_all(needs@, seen@, out@); }
    out
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// `a` needs `b`, both positions of `needs`.
pub(crate) open spec fn needs_it(needs: Seq<Vec<usize>>, a: int, b: int) -> bool {
    &&& 0 <= a < needs.len()
    &&& 0 <= b < needs.len()
    &&& exists|k: int| 0 <= k < needs[a]@.len() && #[trigger] needs[a]@[k] == b
}

/// Each position of `path` needs the next.
pub(crate) open spec fn chain(needs: Seq<Vec<usize>>, path: Seq<int>) -> bool {
    &&& path.len() > 0
    &&& forall|i: int, j: int|
        0 <= i && j == i + 1 && j < path.len() ==> needs_it(
            needs,
            #[trigger] path[i],
            #[trigger] path[j],
        )
}

/// `a` needs `b`, itself or through others; or they are the same.
#[verifier::opaque]
pub(crate) open spec fn leads(needs: Seq<Vec<usize>>, a: int, b: int) -> bool {
    exists|path: Seq<int>| #[trigger] chain(needs, path) && path[0] == a && path.last() == b
}

/// Whether `b` is in `out` before `end`.
pub(crate) open spec fn is_before(out: Seq<usize>, end: int, b: int) -> bool {
    exists|q: int| 0 <= q < end && #[trigger] out[q] == b
}

/// Each position of `out` is after each it needs, but for one that leads back
/// to it.
pub(crate) open spec fn respects(needs: Seq<Vec<usize>>, out: Seq<usize>) -> bool {
    forall|p: int, b: int|
        0 <= p < out.len() && #[trigger] needs_it(needs, out[p] as int, b) ==> is_before(out, p, b)
            || leads(needs, b, out[p] as int)
}

/// `out` is every position of `needs`, each once, after what it needs.
pub(crate) open spec fn is_order(needs: Seq<Vec<usize>>, out: Seq<usize>) -> bool {
    &&& out.len() == needs.len()
    &&& out.no_duplicates()
    &&& forall|i: int| 0 <= i < needs.len() ==> #[trigger] out.contains(i as usize)
    &&& forall|p: int| 0 <= p < out.len() ==> #[trigger] out[p] < needs.len()
    &&& respects(needs, out)
}

/// The positions on the stack.
spec fn nodes(stack: Seq<(usize, usize)>) -> Seq<usize> {
    Seq::new(stack.len(), |k: int| stack[k].0)
}

/// Need `e` of the position at `k` of the stack is dealt with: it is out, it
/// leads back, or it is the position being walked above.
spec fn dealt(
    needs: Seq<Vec<usize>>,
    out: Seq<usize>,
    stack: Seq<(usize, usize)>,
    k: int,
    e: int,
) -> bool {
    let at = stack[k].0 as int;
    let b = needs[at]@[e];
    ||| b >= needs.len()
    ||| out.contains(b)
    ||| leads(needs, b as int, at)
    ||| k + 1 < stack.len() && e == stack[k].1 - 1
}

/// The position at `k` of the stack looked last at the one above it.
spec fn linked(needs: Seq<Vec<usize>>, stack: Seq<(usize, usize)>, k: int) -> bool {
    &&& stack[k].1 >= 1
    &&& needs[stack[k].0 as int]@[stack[k].1 - 1] == stack[k + 1].0
}

/// What holds between two steps of the walk.
spec fn walked(
    needs: Seq<Vec<usize>>,
    seen: Seq<bool>,
    out: Seq<usize>,
    stack: Seq<(usize, usize)>,
) -> bool {
    &&& seen.len() == needs.len()
    &&& needs.len() <= usize::MAX
    &&& (out + nodes(stack)).no_duplicates()
    &&& forall|p: int| 0 <= p < out.len() ==> #[trigger] out[p] < needs.len()
    &&& forall|k: int| 0 <= k < stack.len() ==> (#[trigger] stack[k]).0 < needs.len()
    &&& forall|x: usize|
        x < needs.len() ==> (#[trigger] seen[x as int] <==> (out + nodes(stack)).contains(x))
    &&& forall|k: int|
        0 <= k < stack.len() ==> (#[trigger] stack[k]).1 <= needs[stack[k].0 as int]@.len()
    &&& forall|k: int| 0 <= k < stack.len() - 1 ==> #[trigger] linked(needs, stack, k)
    &&& respects(needs, out)
    &&& forall|k: int, e: int|
        0 <= k < stack.len() && 0 <= e < stack[k].1 ==> #[trigger] dealt(needs, out, stack, k, e)
}

/// A position on the stack leads to every one above it.
proof fn lemma_stack_leads(
    needs: Seq<Vec<usize>>,
    seen: Seq<bool>,
    out: Seq<usize>,
    stack: Seq<(usize, usize)>,
    low: int,
    high: int,
)
    requires
        walked(needs, seen, out, stack),
        0 <= low <= high < stack.len(),
    ensures
        leads(needs, stack[low].0 as int, stack[high].0 as int),
{
    reveal(leads);
    let path = Seq::new((high - low + 1) as nat, |i: int| stack[low + i].0 as int);
    assert forall|i: int, j: int| 0 <= i && j == i + 1 && j < path.len() implies needs_it(
        needs,
        #[trigger] path[i],
        #[trigger] path[j],
    ) by {
        let k = low + i;
        let l = low + j;
        assert(linked(needs, stack, k));
        assert(stack[k].0 < needs.len() && stack[l].0 < needs.len());
        assert(stack[k].1 <= needs[stack[k].0 as int]@.len());
    }
    assert(chain(needs, path));
}

/// The walk moves to `at`, never seen.
proof fn lemma_push(
    needs: Seq<Vec<usize>>,
    seen: Seq<bool>,
    out: Seq<usize>,
    stack: Seq<(usize, usize)>,
    at: usize,
)
    requires
        at < needs.len(),
        !seen[at as int],
        stack.len() > 0 ==> stack.last().1 >= 1 && needs[stack.last().0 as int]@[stack.last().1 - 1]
            == at,
        stack.len() == 0 ==> walked(needs, seen, out, stack),
        stack.len() > 0 ==> almost(needs, seen, out, stack),
    ensures
        walked(needs, seen.update(at as int, true), out, stack.push((at, 0))),
{
    let after = stack.push((at, 0usize));
    let was = out + nodes(stack);
    let now = out + nodes(after);
    if stack.len() > 0 {
        let top = stack.len() - 1;
        let before = stack.update(top, (stack[top].0, (stack[top].1 - 1) as usize));
        assert(nodes(before) =~= nodes(stack));
        assert(walked(needs, seen, out, before));
        assert(before[top].0 == stack[top].0);
        assert forall|k: int| 0 <= k < top implies before[k] == stack[k] by {}
        assert forall|k: int| 0 <= k < after.len() - 1 implies #[trigger] linked(
            needs,
            after,
            k,
        ) by {
            assert(after[k] == stack[k]);
            if k < top {
                assert(linked(needs, before, k));
                assert(after[k + 1] == stack[k + 1]);
            }
        }
        assert forall|k: int, e: int|
            0 <= k < stack.len() && 0 <= e < stack[k].1 && !(k == top && e == stack[k].1
                - 1) implies #[trigger] dealt(needs, out, stack, k, e) by {
            assert(dealt(needs, out, before, k, e));
        }
        assert forall|k: int| 0 <= k < stack.len() implies (#[trigger] stack[k]).0 < needs.len()
            && stack[k].1 <= needs[stack[k].0 as int]@.len() by {
            assert(before[k].0 == stack[k].0);
        }
    }
    assert(now =~= was.push(at));
    assert(!was.contains(at));
    assert forall|x: usize| x < needs.len() implies (#[trigger] seen.update(
        at as int,
        true,
    )[x as int] <==> now.contains(x)) by {
        if was.contains(x) {
            let i = choose|i: int| 0 <= i < was.len() && was[i] == x;
            assert(now[i] == x);
        }
        if x == at {
            assert(now[was.len() as int] == x);
        }
        if now.contains(x) && x != at {
            let i = choose|i: int| 0 <= i < now.len() && now[i] == x;
            assert(was[i] == x);
        }
        assert(seen[x as int] <==> was.contains(x));
    }
    assert forall|k: int, e: int|
        0 <= k < after.len() && 0 <= e < after[k].1 implies #[trigger] dealt(
        needs,
        out,
        after,
        k,
        e,
    ) by {
        assert(k < stack.len());
        assert(after[k] == stack[k]);
        if !(k == stack.len() - 1 && e == stack[k].1 - 1) {
            assert(dealt(needs, out, stack, k, e));
        }
    }
}

/// [`walked`], but for the need the top of the stack looked at last.
spec fn almost(
    needs: Seq<Vec<usize>>,
    seen: Seq<bool>,
    out: Seq<usize>,
    stack: Seq<(usize, usize)>,
) -> bool {
    let top = stack.len() - 1;
    &&& stack.len() > 0
    &&& stack[top].1 >= 1
    &&& walked(needs, seen, out, stack.update(top, (stack[top].0, (stack[top].1 - 1) as usize)))
    &&& stack[top].1 <= needs[stack[top].0 as int]@.len()
}

/// The top of the stack looks at its next need: dealt with when it was seen.
proof fn lemma_looked(
    needs: Seq<Vec<usize>>,
    seen: Seq<bool>,
    out: Seq<usize>,
    stack: Seq<(usize, usize)>,
)
    requires
        walked(needs, seen, out, stack),
        stack.len() > 0,
        stack.last().1 < needs[stack.last().0 as int]@.len(),
    ensures
        ({
            let (at, next) = stack.last();
            let after = stack.update(stack.len() - 1, (at, (next + 1) as usize));
            let need = needs[at as int]@[next as int];
            &&& almost(needs, seen, out, after)
            &&& need >= needs.len() || seen[need as int] ==> walked(needs, seen, out, after)
        }),
{
    let top = stack.len() - 1;
    let (at, next) = stack.last();
    let after = stack.update(top, (at, (next + 1) as usize));
    let need = needs[at as int]@[next as int];
    // A `Vec` is never longer than a `usize` counts.
    assert(needs[at as int].len() == needs[at as int]@.len());
    assert(next + 1 <= usize::MAX);
    assert((after[top].1 - 1) as usize == next);
    assert(after.update(top, (at, next)) =~= stack);
    assert(almost(needs, seen, out, after));
    if need >= needs.len() || seen[need as int] {
        assert(nodes(after) =~= nodes(stack));
        assert forall|k: int| 0 <= k < after.len() implies (#[trigger] after[k]).0 < needs.len()
            && after[k].1 <= needs[after[k].0 as int]@.len() by {
            assert(after[k].0 == stack[k].0);
        }
        assert forall|k: int| 0 <= k < after.len() - 1 implies #[trigger] linked(
            needs,
            after,
            k,
        ) by {
            assert(linked(needs, stack, k));
            assert(after[k] == stack[k] && after[k + 1].0 == stack[k + 1].0);
        }
        assert forall|k: int, e: int|
            0 <= k < after.len() && 0 <= e < after[k].1 implies #[trigger] dealt(
            needs,
            out,
            after,
            k,
            e,
        ) by {
            if k == top && e == next {
                if need < needs.len() && !out.contains(need) {
                    let all = out + nodes(stack);
                    assert(all.contains(need));
                    let i = choose|i: int| 0 <= i < all.len() && all[i] == need;
                    if i < out.len() {
                        assert(out[i] == need);
                    }
                    let low = i - out.len();
                    assert(stack[low].0 == need);
                    lemma_stack_leads(needs, seen, out, stack, low, top);
                }
            } else {
                assert(dealt(needs, out, stack, k, e));
            }
        }
    }
}

/// The top of the stack, with every need dealt with, goes out.
proof fn lemma_pop(
    needs: Seq<Vec<usize>>,
    seen: Seq<bool>,
    out: Seq<usize>,
    stack: Seq<(usize, usize)>,
)
    requires
        walked(needs, seen, out, stack),
        stack.len() > 0,
        stack.last().1 >= needs[stack.last().0 as int]@.len(),
    ensures
        walked(needs, seen, out.push(stack.last().0), stack.drop_last()),
{
    let top = stack.len() - 1;
    let at = stack.last().0;
    let left = stack.drop_last();
    let now = out.push(at);
    let was = out + nodes(stack);
    let all = now + nodes(left);
    // The same positions, the last of the stack moved to the end of `out`.
    let back = |i: int|
        if i < out.len() {
            i
        } else if i == out.len() {
            was.len() - 1
        } else {
            i - 1
        };
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] all[i] == was[back(i)] by {}
    assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < all.len() && i != j implies all[i]
        != all[j] by {
        assert(was[back(i)] != was[back(j)]);
    }
    assert forall|x: usize| x < needs.len() implies (#[trigger] seen[x as int] <==> all.contains(
        x,
    )) by {
        if all.contains(x) {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == x;
            assert(was[back(i)] == x);
        }
        if was.contains(x) {
            let i = choose|i: int| 0 <= i < was.len() && was[i] == x;
            let j = if i < out.len() {
                i
            } else if i == was.len() - 1 {
                out.len() as int
            } else {
                i + 1
            };
            assert(all[j] == x);
        }
    }
    assert forall|k: int| 0 <= k < left.len() - 1 implies #[trigger] linked(needs, left, k) by {
        assert(linked(needs, stack, k));
        assert(left[k] == stack[k] && left[k + 1] == stack[k + 1]);
    }
    assert forall|k: int| 0 <= k < left.len() implies (#[trigger] left[k]).0 < needs.len()
        && left[k].1 <= needs[left[k].0 as int]@.len() by {
        assert(left[k] == stack[k]);
    }
    assert forall|p: int| 0 <= p < now.len() implies #[trigger] now[p] < needs.len() by {
        if p < out.len() {
            assert(now[p] == out[p]);
        }
    }
    assert forall|p: int, b: int|
        0 <= p < now.len() && #[trigger] needs_it(needs, now[p] as int, b) implies is_before(
        now,
        p,
        b,
    ) || leads(needs, b, now[p] as int) by {
        if p < out.len() {
            assert(needs_it(needs, out[p] as int, b));
            if is_before(out, p, b) {
                let q = choose|q: int| 0 <= q < p && #[trigger] out[q] == b;
                assert(now[q] == b);
            }
        } else {
            let e = choose|e: int|
                0 <= e < needs[at as int]@.len() && #[trigger] needs[at as int]@[e] == b;
            assert(dealt(needs, out, stack, top, e));
            if out.contains(b as usize) {
                let q = choose|q: int| 0 <= q < out.len() && out[q] == b as usize;
                assert(now[q] == b);
            }
        }
    }
    assert forall|k: int, e: int|
        0 <= k < left.len() && 0 <= e < left[k].1 implies #[trigger] dealt(
        needs,
        now,
        left,
        k,
        e,
    ) by {
        assert(left[k] == stack[k]);
        assert(dealt(needs, out, stack, k, e));
        let b = needs[left[k].0 as int]@[e];
        if out.contains(b) {
            let q = choose|q: int| 0 <= q < out.len() && out[q] == b;
            assert(now[q] == b);
        }
        if k == top - 1 && e == stack[k].1 - 1 {
            assert(linked(needs, stack, k));
            assert(stack[k + 1].0 == b);
            assert(now[out.len() as int] == b);
        }
    }
}

/// There are never more positions out and on the stack than there are.
proof fn lemma_room(
    needs: Seq<Vec<usize>>,
    seen: Seq<bool>,
    out: Seq<usize>,
    stack: Seq<(usize, usize)>,
)
    requires
        walked(needs, seen, out, stack),
    ensures
        out.len() + stack.len() <= needs.len(),
{
    let all = out + nodes(stack);
    lemma_fits(all, needs.len() as int);
}

/// Distinct positions below `n` are at most `n`.
proof fn lemma_fits(all: Seq<usize>, n: int)
    requires
        0 <= n,
        all.no_duplicates(),
        forall|i: int| 0 <= i < all.len() ==> #[trigger] all[i] < n,
    ensures
        all.len() <= n,
{
    let ints = Seq::new(all.len(), |i: int| all[i] as int);
    assert(ints.no_duplicates());
    ints.unique_seq_to_set();
    vstd::set_lib::lemma_int_range(0, n);
    assert(ints.to_set().subset_of(vstd::set_lib::set_int_range(0, n)));
    vstd::set_lib::lemma_len_subset(ints.to_set(), vstd::set_lib::set_int_range(0, n));
}

/// Once every position was seen and the stack is empty, all are out.
proof fn lemma_all(needs: Seq<Vec<usize>>, seen: Seq<bool>, out: Seq<usize>)
    requires
        walked(needs, seen, out, Seq::empty()),
        forall|i: int| 0 <= i < needs.len() ==> #[trigger] seen[i],
    ensures
        is_order(needs, out),
{
    assert(out + nodes(Seq::empty()) =~= out);
    assert forall|i: int| 0 <= i < needs.len() implies #[trigger] out.contains(i as usize) by {
        assert(seen[(i as usize) as int]);
    }
    lemma_fits(out, needs.len() as int);
    // As many as there are positions: each is a different place of `out`.
    let ints = Seq::new(out.len(), |i: int| out[i] as int);
    assert(ints.no_duplicates());
    ints.unique_seq_to_set();
    vstd::set_lib::lemma_int_range(0, needs.len() as int);
    assert forall|x: int| 0 <= x < needs.len() implies #[trigger] ints.to_set().contains(x) by {
        assert(out.contains(x as usize));
        let i = choose|i: int| 0 <= i < out.len() && out[i] == x as usize;
        assert(ints[i] == x);
    }
    vstd::set_lib::lemma_len_subset(
        vstd::set_lib::set_int_range(0, needs.len() as int),
        ints.to_set(),
    );
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn items_with_no_need_between_them_keep_their_order() {
        assert_eq!(
            after_needs(vec!["a", "b", "c"], &[vec![], vec![], vec![]]),
            ["a", "b", "c"]
        );
        assert_eq!(needs_first(&[]), [0_usize; 0]);
    }

    #[test]
    fn an_item_goes_after_all_it_needs_and_pulls_only_those_forward() {
        // 0 needs 3 then 2, 3 needs 1; 4 needs nothing.
        let needs = [vec![3, 2], vec![], vec![], vec![1], vec![]];
        assert_eq!(needs_first(&needs), [1, 3, 2, 0, 4]);
    }

    #[test]
    fn a_cycle_is_broken_where_it_closes_and_drops_nothing() {
        assert_eq!(needs_first(&[vec![1], vec![2], vec![0]]), [2, 1, 0]);
        assert_eq!(needs_first(&[vec![0, 1], vec![1]]), [1, 0]);
    }

    #[test]
    fn a_position_that_is_not_there_is_no_need() {
        assert_eq!(needs_first(&[vec![9, 1], vec![2]]), [1, 0]);
    }

    /// The walk as recursion writes it: what the runs sent by before #4804.
    fn visit(at: usize, needs: &[Vec<usize>], seen: &mut [bool], out: &mut Vec<usize>) {
        if std::mem::replace(&mut seen[at], true) {
            return;
        }
        for &need in &needs[at] {
            visit(need, needs, seen, out);
        }
        out.push(at);
    }

    #[test]
    fn the_order_is_the_recursive_walks_on_every_graph_of_three_and_on_odd_ones() {
        let same = |needs: &[Vec<usize>]| {
            let (mut seen, mut out) = (vec![false; needs.len()], Vec::new());
            for at in 0..needs.len() {
                visit(at, needs, &mut seen, &mut out);
            }
            assert_eq!(needs_first(needs), out, "{needs:?}");
        };
        for bits in 0..512_usize {
            let needs: Vec<Vec<usize>> = (0..3)
                .map(|at| (0..3).filter(|to| bits >> (at * 3 + to) & 1 == 1).collect())
                .collect();
            same(&needs);
        }
        for seed in 1..200_usize {
            let needs: Vec<Vec<usize>> = (0..12)
                .map(|at| {
                    (0..at * seed % 4)
                        .map(|k| (at * 7 + seed * (k + 3)) % 12)
                        .collect()
                })
                .collect();
            same(&needs);
        }
    }

    #[test]
    fn a_long_chain_does_not_exhaust_the_stack() {
        let long = 200_000;
        let needs: Vec<Vec<usize>> = (0..long).map(|at| vec![at + 1]).collect();
        let order = needs_first(&needs);
        assert!(order.iter().rev().copied().eq(0..long));
    }
}

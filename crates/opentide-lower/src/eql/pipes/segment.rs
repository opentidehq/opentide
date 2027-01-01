//! One order for a chain of pipes: each `keep` of the chain sorts the rows that are left of the
//! pipes before it, picking its own order among rows that tie, and yet the rows that stay are
//! the ones that one order of all the rows leaves.
//!
//! The rows are numbers, the places they have in the input. A line is those numbers in one
//! order that is sorted by a relation `ok` (a number may stand before the numbers after it).
//! The steps leave a segment of the line. A step that sorts the rows of the segment again
//! only moves rows inside it, and a line with the segment sorted in its place is sorted still,
//! because each row of the segment stood at a place inside it.
//!
//! Only ghost code: a normal build has none of it.
use super::Step;
use super::model::{after_of, applied, first_of, greater, last_of, lesser};
use opentide_semantics::env::is_order;
use vstd::prelude::*;

verus! {

/// Whether each number may stand before every one after it.
pub(in crate::eql) open(in crate::eql) spec fn sorted_by(
    line: Seq<int>,
    ok: spec_fn(int, int) -> bool,
) -> bool {
    forall|p: int, q: int| 0 <= p < q < line.len() ==> #[trigger] ok(line[p], line[q])
}

/// The relation read the other way.
pub(in crate::eql) open(in crate::eql) spec fn flipped(ok: spec_fn(int, int) -> bool) -> spec_fn(
    int,
    int,
) -> bool {
    |x: int, y: int| ok(y, x)
}

/// Whether `t` holds the numbers of `s`, each once.
pub(in crate::eql) open(in crate::eql) spec fn arranges(t: Seq<int>, s: Seq<int>) -> bool {
    &&& t.len() == s.len()
    &&& t.no_duplicates()
    &&& forall|x: int| t.contains(x) <==> s.contains(x)
}

/// A line with the numbers from `a` and before `b` replaced.
pub(in crate::eql) open(in crate::eql) spec fn replaced(
    line: Seq<int>,
    a: int,
    b: int,
    mid: Seq<int>,
) -> Seq<int> {
    line.subrange(0, a) + mid + line.subrange(b, line.len() as int)
}

/// What a step leaves of the numbers before it.
pub(in crate::eql) open(in crate::eql) spec fn apply_one(
    s: Step,
    front: bool,
    before: Seq<int>,
) -> Seq<int> {
    match s {
        Step::Keep { count, latest } => if latest == front {
            first_of(before, count as int)
        } else {
            last_of(before, count as int)
        },
        Step::After { skip, latest } => if latest == front {
            after_of(before, skip as int)
        } else {
            first_of(before, before.len() - skip as int)
        },
        Step::Box => before,
    }
}

/// What a node does to the numbers of the rows it is given, as the numbers it gives, by an
/// arrangement `t` of those that is sorted: a `keep` gives the first of them, and what skips
/// places gives, in an order that is not said, all but the first.
pub(in crate::eql) open(in crate::eql) spec fn node_gives(
    s: Step,
    front: bool,
    cur: Seq<int>,
    next: Seq<int>,
    ok: spec_fn(int, int) -> bool,
) -> bool {
    match s {
        Step::Keep { count, latest } => exists|t: Seq<int>|
            #![trigger arranges(t, cur)]
            arranges(t, cur) && sorted_by(
                t,
                if latest == front {
                    ok
                } else {
                    flipped(ok)
                },
            ) && next == t.take(lesser(greater(count as int, 0), cur.len() as int)),
        Step::After { skip, latest } => exists|t: Seq<int>|
            #![trigger arranges(t, cur)]
            arranges(t, cur) && sorted_by(t, ok) && arranges(
                next,
                t.skip(lesser(greater(skip as int, 0), cur.len() as int)),
            ),
        Step::Box => next == cur,
    }
}

/// The numbers that are left after the steps, as the places of the first and the last.
pub(in crate::eql) open(in crate::eql) spec fn bounds(steps: Seq<Step>, front: bool, n: int) -> (
    int,
    int,
)
    decreases steps.len(),
{
    if steps.len() == 0 {
        (0, n)
    } else {
        let (a, b) = bounds(steps.drop_last(), front, n);
        let m = b - a;
        match steps.last() {
            Step::Keep { count, latest } => if latest == front {
                (a, a + lesser(greater(count as int, 0), m))
            } else {
                (a + greater(m - greater(count as int, 0), 0), b)
            },
            Step::After { skip, latest } => if latest == front {
                (a + lesser(greater(skip as int, 0), m), b)
            } else {
                (a, a + lesser(greater(m - skip as int, 0), m))
            },
            Step::Box => (a, b),
        }
    }
}

/// What the steps leave of a line is a part of it, the same one for lines of one length.
pub(in crate::eql) proof fn lemma_bounds(steps: Seq<Step>, front: bool, line: Seq<int>)
    ensures
        0 <= bounds(steps, front, line.len() as int).0 <= bounds(steps, front, line.len() as int).1
            <= line.len(),
        applied(steps, front, line) =~= line.subrange(
            bounds(steps, front, line.len() as int).0,
            bounds(steps, front, line.len() as int).1,
        ),
    decreases steps.len(),
{
    if steps.len() == 0 {
        assert(line.subrange(0, line.len() as int) =~= line);
    } else {
        lemma_bounds(steps.drop_last(), front, line);
        let (a, b) = bounds(steps.drop_last(), front, line.len() as int);
        let before = line.subrange(a, b);
        assert(applied(steps.drop_last(), front, line) =~= before);
        let (c, d) = bounds(steps, front, line.len() as int);
        match steps.last() {
            Step::Keep { count, latest } => {
                if latest == front {
                    assert(before.take(lesser(greater(count as int, 0), b - a)) =~= line.subrange(
                        c,
                        d,
                    ));
                } else {
                    assert(before.skip(greater(b - a - greater(count as int, 0), 0))
                        =~= line.subrange(c, d));
                }
            },
            Step::After { skip, latest } => {
                if latest == front {
                    assert(before.skip(lesser(greater(skip as int, 0), b - a)) =~= line.subrange(
                        c,
                        d,
                    ));
                } else {
                    assert(before.take(lesser(greater(b - a - skip as int, 0), b - a))
                        =~= line.subrange(c, d));
                }
            },
            Step::Box => {},
        }
    }
}

/// The numbers a line has at a place of a part that is put in another order are those of
/// that part.
pub(in crate::eql) proof fn lemma_in_part(line: Seq<int>, a: int, b: int, x: int)
    requires
        0 <= a <= b <= line.len(),
        line.subrange(a, b).contains(x),
    ensures
        exists|t: int| a <= t < b && #[trigger] line[t] == x,
{
    let i = choose|i: int| 0 <= i < line.subrange(a, b).len() && line.subrange(a, b)[i] == x;
    assert(line[a + i] == x);
}

/// A number of the new part stood in the part.
proof fn lemma_where(line: Seq<int>, a: int, b: int, mid: Seq<int>, j: int)
    requires
        0 <= a <= b <= line.len(),
        arranges(mid, line.subrange(a, b)),
        0 <= j < mid.len(),
    ensures
        exists|t: int| a <= t < b && #[trigger] line[t] == mid[j],
{
    assert(mid.contains(mid[j]));
    assert(line.subrange(a, b).contains(mid[j]));
    lemma_in_part(line, a, b, mid[j]);
}

/// A line with its part put in another order that is sorted is sorted, and it has the same
/// numbers.
pub(in crate::eql) proof fn lemma_replaced(
    line: Seq<int>,
    a: int,
    b: int,
    mid: Seq<int>,
    ok: spec_fn(int, int) -> bool,
)
    requires
        0 <= a <= b <= line.len(),
        arranges(mid, line.subrange(a, b)),
        sorted_by(line, ok),
        sorted_by(mid, ok),
    ensures
        replaced(line, a, b, mid).len() == line.len(),
        sorted_by(replaced(line, a, b, mid), ok),
        line.no_duplicates() ==> replaced(line, a, b, mid).no_duplicates(),
        forall|i: int|
            0 <= i < line.len() ==> line.contains(#[trigger] replaced(line, a, b, mid)[i]),
{
    let r = replaced(line, a, b, mid);
    let n = line.len() as int;
    assert(r.len() == n);
    assert forall|i: int| 0 <= i < n implies (i < a ==> r[i] == line[i]) && (a <= i < b ==> r[i]
        == mid[i - a]) && (b <= i ==> r[i] == line[i]) by {}
    assert forall|p: int, q: int| 0 <= p < q < n implies #[trigger] ok(r[p], r[q]) by {
        if q < a || p >= b {
            assert(ok(line[p], line[q]));
        } else if p < a && b <= q {
            assert(ok(line[p], line[q]));
        } else if p < a {
            // q is in the part.
            lemma_where(line, a, b, mid, q - a);
            let t = choose|t: int| a <= t < b && line[t] == mid[q - a];
            assert(ok(line[p], line[t]));
        } else if b <= q {
            lemma_where(line, a, b, mid, p - a);
            let t = choose|t: int| a <= t < b && line[t] == mid[p - a];
            assert(ok(line[t], line[q]));
        } else {
            assert(ok(mid[p - a], mid[q - a]));
        }
    }
    assert forall|i: int| 0 <= i < n implies line.contains(#[trigger] r[i]) by {
        if a <= i < b {
            lemma_where(line, a, b, mid, i - a);
            let t = choose|t: int| a <= t < b && line[t] == mid[i - a];
            assert(line[t] == r[i]);
        } else {
            assert(line[i] == r[i]);
        }
    }
    if line.no_duplicates() {
        assert forall|p: int, q: int| 0 <= p < q < n implies r[p] != r[q] by {
            if q < a || p >= b {
                assert(line[p] != line[q]);
            } else if p < a && b <= q {
                assert(line[p] != line[q]);
            } else if p < a {
                lemma_where(line, a, b, mid, q - a);
                let t = choose|t: int| a <= t < b && line[t] == mid[q - a];
                assert(line[p] != line[t]);
            } else if b <= q {
                lemma_where(line, a, b, mid, p - a);
                let t = choose|t: int| a <= t < b && line[t] == mid[p - a];
                assert(line[t] != line[q]);
            } else {
                assert(mid[p - a] != mid[q - a]);
            }
        }
    }
}

/// The reverse of a line that is sorted by the relation read the other way is sorted.
pub(in crate::eql) proof fn lemma_reverse_sorted(t: Seq<int>, ok: spec_fn(int, int) -> bool)
    requires
        sorted_by(t, flipped(ok)),
    ensures
        sorted_by(t.reverse(), ok),
{
    let r = t.reverse();
    assert forall|p: int, q: int| 0 <= p < q < r.len() implies #[trigger] ok(r[p], r[q]) by {
        let (i, j) = (t.len() - 1 - q, t.len() - 1 - p);
        assert(r[p] == t[j]);
        assert(r[q] == t[i]);
        assert(flipped(ok)(t[i], t[j]));
    }
}

/// The reverse of some numbers holds those numbers.
pub(in crate::eql) proof fn lemma_reverse_arranges(t: Seq<int>)
    requires
        t.no_duplicates(),
    ensures
        arranges(t.reverse(), t),
{
    let r = t.reverse();
    assert forall|i: int| 0 <= i < r.len() implies r[i] == t[t.len() - 1 - i] by {}
    assert forall|p: int, q: int| 0 <= p < q < r.len() implies r[p] != r[q] by {
        assert(r[p] == t[t.len() - 1 - p]);
        assert(r[q] == t[t.len() - 1 - q]);
    }
    assert forall|x: int| r.contains(x) <==> t.contains(x) by {
        if r.contains(x) {
            let i = choose|i: int| 0 <= i < r.len() && r[i] == x;
            assert(t[t.len() - 1 - i] == x);
        }
        if t.contains(x) {
            let i = choose|i: int| 0 <= i < t.len() && t[i] == x;
            assert(r[t.len() - 1 - i] == x);
        }
    }
}

/// A part of some numbers that hold none twice holds none twice.
pub(in crate::eql) proof fn lemma_arranged(t: Seq<int>)
    requires
        t.no_duplicates(),
    ensures
        arranges(t, t),
{
}

/// One node of a chain: the numbers it gives are what the step leaves of an arrangement that
/// is sorted by the relation, going the way of the line.
pub(in crate::eql) proof fn lemma_node(
    s: Step,
    front: bool,
    cur: Seq<int>,
    next: Seq<int>,
    ok: spec_fn(int, int) -> bool,
)
    requires
        node_gives(s, front, cur, next, ok),
        !(s is Box),
        s matches Step::After { latest, .. } ==> latest == front,
    ensures
        exists|t: Seq<int>| #[trigger]
            arranges(t, cur) && sorted_by(t, ok) && arranges(next, apply_one(s, front, t)),
{
    match s {
        Step::Keep { count, latest } => {
            let t = choose|t: Seq<int>| #[trigger]
                arranges(t, cur) && sorted_by(
                    t,
                    if latest == front {
                        ok
                    } else {
                        flipped(ok)
                    },
                ) && next == t.take(lesser(greater(count as int, 0), cur.len() as int));
            let m = t.len() as int;
            let c = lesser(greater(count as int, 0), m);
            assert(next =~= t.take(c));
            assert(t.take(c).no_duplicates());
            if latest == front {
                assert(apply_one(s, front, t) =~= t.take(c));
                assert(arranges(t, cur) && sorted_by(t, ok) && arranges(
                    next,
                    apply_one(s, front, t),
                ));
            } else {
                lemma_reverse_sorted(t, ok);
                lemma_reverse_arranges(t);
                let r = t.reverse();
                assert(arranges(r, cur));
                assert(apply_one(s, front, r) =~= r.skip(m - c));
                let kept = t.take(c);
                lemma_reverse_arranges(kept);
                assert(r.skip(m - c) =~= kept.reverse()) by {
                    assert forall|i: int| 0 <= i < c implies r.skip(m - c)[i]
                        == kept.reverse()[i] by {
                        assert(r[m - c + i] == t[m - 1 - (m - c + i)]);
                        assert(kept.reverse()[i] == kept[c - 1 - i]);
                    }
                }
                assert(arranges(r, cur) && sorted_by(r, ok) && arranges(
                    next,
                    apply_one(s, front, r),
                ));
                assert(arranges(next, kept.reverse())) by {
                    lemma_reverse_arranges(kept);
                    assert(kept.reverse().no_duplicates());
                    assert forall|x: int| #[trigger]
                        next.contains(x) <==> kept.reverse().contains(x) by {
                        if next.contains(x) {
                            let i = choose|i: int| 0 <= i < next.len() && next[i] == x;
                            assert(kept.reverse()[c - 1 - i] == x);
                        }
                        if kept.reverse().contains(x) {
                            let i = choose|i: int|
                                0 <= i < kept.reverse().len() && kept.reverse()[i] == x;
                            assert(next[c - 1 - i] == x);
                        }
                    }
                }
            }
        },
        Step::After { skip, latest } => {
            let t = choose|t: Seq<int>|
                #![trigger arranges(t, cur)]
                #![trigger sorted_by(t, ok)]
                arranges(t, cur) && sorted_by(t, ok) && arranges(
                    next,
                    t.skip(lesser(greater(skip as int, 0), cur.len() as int)),
                );
            assert(apply_one(s, front, t) =~= t.skip(
                lesser(greater(skip as int, 0), cur.len() as int),
            ));
        },
        Step::Box => {},
    }
}

} // verus!

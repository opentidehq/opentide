//! Numbers in the order of what they name, those tied as they stood
//! (specs/mir.md, "Keys, order and frames").

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{placed, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, numbers, turned};

#[cfg(verus_keep_ghost)]
use crate::double::ordering;
#[cfg(verus_keep_ghost)]
use crate::grouping::ints_of;
#[cfg(verus_keep_ghost)]
use crate::key_order::chained;

verus! {

/// Things that stand in an order, by their numbers.
pub(crate) trait Stands {
    /// How two of them stand.
    spec fn by(&self) -> spec_fn(int, int) -> Order;

    /// How many there are.
    spec fn many(&self) -> nat;

    /// Whether any two can be compared.
    spec fn whole(&self) -> bool;

    /// The order is one.
    proof fn lemma_order(&self, i: int, j: int, k: int)
        ensures
            chained(self.by()(i, j), self.by()(j, k), self.by()(i, k)),
            self.by()(j, i) == turned(self.by()(i, j)),
    ;

    /// How two of them stand.
    fn stands(&self, i: usize, j: usize) -> (r: Ordering)
        requires
            self.whole(),
            i < self.many(),
            j < self.many(),
        ensures
            r == ordering(self.by()(i as int, j as int)),
    ;
}

/// The first `n` numbers.
pub open(crate) spec fn first(n: nat) -> Seq<int> {
    Seq::new(n, |i: int| i)
}

/// Whether every number is below `n`.
pub open(crate) spec fn below(of: Seq<int>, n: int) -> bool {
    forall|k: int| 0 <= k < of.len() ==> 0 <= #[trigger] of[k] < n
}

/// Whether none stands after a later one.
pub open(crate) spec fn ordered(of: Seq<int>, by: spec_fn(int, int) -> Order) -> bool {
    forall|k: int, l: int|
        0 <= k < l < of.len() ==> !(by(#[trigger] of[k], #[trigger] of[l]) is After)
}

/// One more goes behind all that do not stand after it.
proof fn lemma_placed_at(of: Seq<int>, x: int, by: spec_fn(int, int) -> Order, at: int)
    requires
        0 <= at <= of.len(),
        at > 0 ==> !(by(of[at - 1], x) is After),
        forall|k: int| at <= k < of.len() ==> by(#[trigger] of[k], x) is After,
    ensures
        placed(of, x, by) == of.insert(at, x),
    decreases of.len(),
{
    if at == of.len() {
        assert(of.insert(at, x) =~= of.push(x));
    } else {
        lemma_placed_at(of.drop_last(), x, by, at);
        assert(of.drop_last().insert(at, x).push(of.last()) =~= of.insert(at, x));
    }
}

/// Puts one more number in its place among some already in order.
fn place<S: Stands>(s: &S, of: &mut Vec<usize>, x: usize)
    requires
        s.whole(),
        x < s.many(),
        below(ints_of(old(of)@), s.many() as int),
        ordered(ints_of(old(of)@), s.by()),
    ensures
        ints_of(final(of)@) == placed(ints_of(old(of)@), x as int, s.by()),
        below(ints_of(final(of)@), s.many() as int),
        ordered(ints_of(final(of)@), s.by()),
{
    let ghost was = ints_of(of@);
    let ghost by = s.by();
    let ghost put = x as int;
    let mut low: usize = 0;
    let mut high: usize = of.len();
    // Most come in order already: the last is looked at first.
    let mut middle: usize = if high > 0 {
        high - 1
    } else {
        0
    };
    while low < high
        invariant
            low <= high <= of@.len(),
            low < high ==> low <= middle < high,
            of@ == old(of)@,
            was == ints_of(of@),
            by == s.by(),
            put == x,
            s.whole(),
            x < s.many(),
            below(was, s.many() as int),
            ordered(was, by),
            forall|k: int| 0 <= k < low ==> !(by(#[trigger] was[k], put) is After),
            forall|k: int| high <= k < was.len() ==> by(#[trigger] was[k], put) is After,
        decreases high - low,
    {
        assert(was[middle as int] == of@[middle as int]);
        let after = matches!(s.stands(of[middle], x), Ordering::Greater);
        proof {
            let here = was[middle as int];
            assert forall|k: int| 0 <= k < middle && !after implies !(by(
                #[trigger] was[k],
                put,
            ) is After) by {
                s.lemma_order(was[k], here, put);
            }
            assert forall|k: int| middle < k < was.len() && after implies by(
                #[trigger] was[k],
                put,
            ) is After by {
                s.lemma_order(here, was[k], put);
                s.lemma_order(was[k], here, put);
            }
        }
        if after {
            high = middle;
        } else {
            low = middle + 1;
        }
        middle = low + (high - low) / 2;
    }
    of.insert(low, x);
    proof {
        lemma_placed_at(was, put, by, low as int);
        let now = ints_of(of@);
        assert(now =~= was.insert(low as int, put));
        assert forall|k: int, l: int| 0 <= k < l < now.len() implies !(by(
            #[trigger] now[k],
            #[trigger] now[l],
        ) is After) by {
            if k == low {
                assert(now[l] == was[l - 1]);
                s.lemma_order(was[l - 1], put, put);
            } else if l == low {
                assert(now[k] == was[k]);
            } else {
                assert(now[k] == was[if k < low {
                    k
                } else {
                    k - 1
                }]);
                assert(now[l] == was[if l < low {
                    l
                } else {
                    l - 1
                }]);
            }
        }
    }
    ;
}

/// The numbers of some things in order, those tied as they stood.
pub(crate) fn numbers_in_order<S: Stands>(s: &S, n: usize) -> (r: Vec<usize>)
    requires
        s.whole(),
        n == s.many(),
    ensures
        ints_of(r@) == sorted(first(n as nat), s.by()),
        below(ints_of(r@), n as int),
{
    let mut out: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    assert(ints_of(out@) =~= sorted(first(0), s.by()));
    while i < n
        invariant
            i <= n,
            n == s.many(),
            s.whole(),
            ints_of(out@) == sorted(first(i as nat), s.by()),
            below(ints_of(out@), n as int),
            ordered(ints_of(out@), s.by()),
        decreases n - i,
    {
        proof {
            assert(first((i + 1) as nat).drop_last() =~= first(i as nat));
            assert(first((i + 1) as nat).last() == i);
        }
        place(s, &mut out, i);
        i += 1;
    }
    out
}

/// Numbers that stand by their size.
pub(crate) struct Sizes<'a> {
    /// The numbers.
    of: &'a Vec<usize>,
}

/// How two of some numbers stand by their size.
pub open(crate) spec fn by_size(of: Seq<usize>) -> spec_fn(int, int) -> Order {
    |i: int, j: int| numbers(of[i] as int, of[j] as int)
}

impl Stands for Sizes<'_> {
    closed spec fn by(&self) -> spec_fn(int, int) -> Order {
        by_size(self.of@)
    }

    closed spec fn many(&self) -> nat {
        self.of@.len()
    }

    closed spec fn whole(&self) -> bool {
        true
    }

    proof fn lemma_order(&self, i: int, j: int, k: int) {
    }

    fn stands(&self, i: usize, j: usize) -> Ordering {
        let (a, b) = (self.of[i], self.of[j]);
        if a < b {
            Ordering::Less
        } else if b < a {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

/// The numbers of some numbers in the order of their size, those tied as they
/// stood.
pub(crate) fn sizes_in_order(of: &Vec<usize>) -> (r: Vec<usize>)
    ensures
        ints_of(r@) == sorted(first(of@.len()), by_size(of@)),
        below(ints_of(r@), of@.len() as int),
{
    numbers_in_order(&Sizes { of }, of.len())
}

} // verus!

//! The numbers of some texts in the order of the texts, to look one up by
//! halving, and to take repeats out, without a look at each for each.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::function::sorted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::stood::lemma_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, texts, turned};
#[cfg(verus_keep_ghost)]
use vstd::utf8::encode_utf8;

#[cfg(verus_keep_ghost)]
use crate::among::lemma_sorted_has;
#[cfg(verus_keep_ghost)]
use crate::asked::lists;
use crate::constant::compare;
#[cfg(verus_keep_ghost)]
use crate::double::ordering;
#[cfg(verus_keep_ghost)]
use crate::grouping::ints_of;
#[cfg(verus_keep_ghost)]
use crate::key_order::{chained, lemma_texts_chain, lemma_texts_turn};
use crate::sorting::{Stands, numbers_in_order};
#[cfg(verus_keep_ghost)]
use crate::sorting::{first, ordered};

/// Texts that stand by their size, and those of one size by their code points.
#[verus_verify]
struct Texts<'a> {
    of: &'a Vec<String>,
}

verus! {

/// How many bytes a text has.
pub(crate) open(crate) spec fn size(a: Seq<char>) -> usize {
    encode_utf8(a).len() as usize
}

/// How two texts stand: the shorter comes first, and of one size the one that
/// is less by code point. Many names asked of a row begin alike (`a`, `a.b`,
/// `a.b.c`), and a look at their characters first would go through all that
/// they share each time.
pub(crate) open(crate) spec fn stands_by(a: Seq<char>, b: Seq<char>) -> Order {
    if size(a) < size(b) {
        Order::Before
    } else if size(a) > size(b) {
        Order::After
    } else {
        texts(a, b)
    }
}

/// Texts turn round.
proof fn lemma_turn(a: Seq<char>, b: Seq<char>)
    ensures
        stands_by(b, a) == turned(stands_by(a, b)),
{
    lemma_texts_turn(a, b);
}

/// Texts chain.
proof fn lemma_chain(a: Seq<char>, b: Seq<char>, c: Seq<char>)
    ensures
        chained(stands_by(a, b), stands_by(b, c), stands_by(a, c)),
{
    lemma_texts_chain(a, b, c);
}

/// How two of some texts stand.
spec fn by_text(of: Seq<String>) -> spec_fn(int, int) -> Order {
    |i: int, j: int| stands_by(of[i]@, of[j]@)
}

impl Stands for Texts<'_> {
    closed spec fn by(&self) -> spec_fn(int, int) -> Order {
        by_text(self.of@)
    }

    closed spec fn many(&self) -> nat {
        self.of@.len()
    }

    closed spec fn whole(&self) -> bool {
        true
    }

    proof fn lemma_order(&self, i: int, j: int, k: int) {
        lemma_chain(self.of@[i]@, self.of@[j]@, self.of@[k]@);
        lemma_turn(self.of@[i]@, self.of@[j]@);
    }

    fn stands(&self, i: usize, j: usize) -> (r: Ordering) {
        stand(self.of[i].as_str(), self.of[j].as_str())
    }
}

/// Whether some numbers are those of some texts, all of them, in the order of
/// the texts.
pub(crate) open(crate) spec fn indexes(at: Seq<usize>, of: Seq<String>) -> bool {
    &&& forall|k: int| 0 <= k < at.len() ==> #[trigger] at[k] < of.len()
    &&& forall|i: usize| i < of.len() ==> #[trigger] at.contains(i)
    &&& forall|k: int, l: int|
        0 <= k < l < at.len() ==> !(stands_by(
            of[#[trigger] at[k] as int]@,
            of[#[trigger] at[l] as int]@,
        ) is After)
}

/// Two texts are tied exactly when they are the same.
proof fn lemma_tied(a: Seq<char>, b: Seq<char>)
    ensures
        stands_by(a, b) is Tied <==> a == b,
{
    lemma_keys(Key::Str(a), Key::Str(b));
}

} // verus!

/// Which of two texts comes first.
#[verus_spec(r =>
    ensures
        r == ordering(stands_by(a@, b@)),
)]
fn stand(a: &str, b: &str) -> Ordering {
    proof! { lemma_tied(a@, b@); }
    if a.len() < b.len() {
        Ordering::Less
    } else if a.len() > b.len() {
        Ordering::Greater
    } else if a == b {
        Ordering::Equal
    } else {
        compare(a, b)
    }
}

/// The numbers of some texts in order.
#[verus_spec(r =>
    ensures
        indexes(r@, of@),
)]
pub(crate) fn indexed(of: &Vec<String>) -> Vec<usize> {
    let texts_of = Texts { of };
    let at = numbers_in_order(&texts_of, of.len());
    proof! {
        let n = of@.len();
        assert forall|i: usize| i < n implies #[trigger] at@.contains(i) by {
            let one = i as int;
            assert(first(n)[one] == one);
            assert(first(n).contains(one));
            lemma_sorted_has(first(n), texts_of.by(), one);
            let k = choose|k: int| 0 <= k < at@.len() && ints_of(at@)[k] == one;
            assert(at@[k] == i);
        }
        assert forall|k: int| 0 <= k < at@.len() implies #[trigger] at@[k] < n by {
            assert(ints_of(at@)[k] == at@[k]);
        }
        assert forall|k: int, l: int| 0 <= k < l < at@.len() implies !(stands_by(
            of@[#[trigger] at@[k] as int]@,
            of@[#[trigger] at@[l] as int]@,
        ) is After) by {
            assert(ints_of(at@)[k] == at@[k]);
            assert(ints_of(at@)[l] == at@[l]);
            assert(!(texts_of.by()(ints_of(at@)[k], ints_of(at@)[l]) is After));
        }
    }
    at
}

/// The first place in the order whose text is not before a name, found by
/// halving.
#[verus_spec(r =>
    requires
        indexes(at@, of@),
    ensures
        r <= at@.len(),
        forall|k: int| 0 <= k < r ==> stands_by(of@[#[trigger] at@[k] as int]@, name@) is Before,
        forall|k: int| r <= k < at@.len() ==> !(stands_by(of@[#[trigger] at@[k] as int]@, name@) is Before),
)]
fn lower(of: &Vec<String>, at: &Vec<usize>, name: &str) -> usize {
    let mut low: usize = 0;
    let mut high: usize = at.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            indexes(at@, of@),
            low <= high <= at@.len(),
            forall|k: int| 0 <= k < low ==> stands_by(of@[#[trigger] at@[k] as int]@, name@) is Before,
            forall|k: int| high <= k < at@.len() ==> !(stands_by(of@[#[trigger] at@[k] as int]@, name@) is Before),
        decreases high - low,
    ))]
    while low < high {
        let middle = low + (high - low) / 2;
        let here = at[middle];
        let found = stand(of[here].as_str(), name);
        proof_decl! { let ghost there = of@[here as int]@; }
        if matches!(found, Ordering::Less) {
            proof! {
                assert forall|k: int| 0 <= k < middle implies stands_by(
                    of@[#[trigger] at@[k] as int]@,
                    name@,
                ) is Before by {
                    lemma_chain(of@[at@[k] as int]@, there, name@);
                }
            }
            low = middle + 1;
        } else {
            proof! {
                assert forall|k: int| middle < k < at@.len() implies !(stands_by(
                    of@[#[trigger] at@[k] as int]@,
                    name@,
                ) is Before) by {
                    let other = of@[at@[k] as int]@;
                    lemma_chain(there, other, name@);
                    lemma_turn(there, other);
                }
            }
            high = middle;
        }
    }
    low
}

/// Whether a list has a name, by halving its texts in order.
#[verus_spec(r =>
    requires
        indexes(at@, of@),
    ensures
        r == lists(of@, name@),
)]
pub(crate) fn has_indexed(of: &Vec<String>, at: &Vec<usize>, name: &str) -> bool {
    first_indexed(of, at, name).is_some()
}

/// Where a name stands first in a list, found by halving its texts in order:
/// those that are the name stand together there.
#[verus_spec(r =>
    requires
        indexes(at@, of@),
    ensures
        r matches Some(i) ==> i < of@.len() && of@[i as int]@ == name@
            && forall|j: int| 0 <= j < i ==> (#[trigger] of@[j])@ != name@,
        r is None ==> !lists(of@, name@),
)]
pub(crate) fn first_indexed(of: &Vec<String>, at: &Vec<usize>, name: &str) -> Option<usize> {
    let from = lower(of, at, name);
    let mut k: usize = from;
    let mut first: Option<usize> = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            indexes(at@, of@),
            from <= k <= at@.len(),
            forall|l: int| 0 <= l < from ==> stands_by(of@[#[trigger] at@[l] as int]@, name@) is Before,
            forall|l: int| from <= l < at@.len() ==> !(stands_by(of@[#[trigger] at@[l] as int]@, name@) is Before),
            first matches Some(i) ==> i < of@.len() && of@[i as int]@ == name@,
            first matches Some(i) ==> forall|l: int| from <= l < k ==> i <= #[trigger] at@[l],
            first is None ==> k == from,
        invariant_except_break
            forall|l: int| from <= l < k ==> of@[#[trigger] at@[l] as int]@ == name@,
        ensures
            forall|l: int| from <= l < at@.len() && of@[#[trigger] at@[l] as int]@ == name@ ==> l < k,
        decreases at@.len() - k,
    ))]
    while k < at.len() {
        let here = at[k];
        if !matches!(stand(of[here].as_str(), name), Ordering::Equal) {
            proof! {
                lemma_tied(of@[here as int]@, name@);
                assert forall|l: int| from <= l < at@.len() && of@[#[trigger] at@[l] as int]@ == name@
                    implies l < k by {
                    if l > k {
                        let (there, other) = (of@[here as int]@, of@[at@[l] as int]@);
                        lemma_tied(other, name@);
                        lemma_turn(there, name@);
                        lemma_chain(there, other, name@);
                    } else if l == k {
                        lemma_tied(name@, name@);
                    }
                }
            }
            break;
        }
        proof! { lemma_tied(of@[here as int]@, name@); }
        first = match first {
            Some(i) if i < here => Some(i),
            _ => Some(here),
        };
        k += 1;
    }
    proof! {
        assert forall|j: int| 0 <= j < of@.len() && (#[trigger] of@[j])@ == name@ implies (first matches Some(i) && i <= j) by {
            assert(of@.len() == of.len());
            assert(at@.contains(j as usize));
            let l = choose|l: int| 0 <= l < at@.len() && at@[l] == j as usize;
            lemma_tied(name@, name@);
            assert(of@[at@[l] as int]@ == name@);
            assert(from <= l);
            assert(l < k);
        }
        if lists(of@, name@) {
            let j = choose|j: int| 0 <= j < of@.len() && (#[trigger] of@[j])@ == name@;
            assert(first is Some);
        }
    }
    first
}

/// The same names, each once: the shorter first, and those of one size by code
/// point.
#[verus_spec(r =>
    ensures
        forall|c: Seq<char>| #[trigger] lists(r@, c) == lists(of@, c),
)]
pub(crate) fn once(of: &Vec<String>) -> Vec<String> {
    let at = indexed(of);
    let mut out: Vec<String> = Vec::new();
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            indexes(at@, of@),
            k <= at@.len(),
            forall|c: Seq<char>| #[trigger] lists(out@, c) ==> lists(of@, c),
            forall|j: int| 0 <= j < k ==> lists(out@, (#[trigger] of@[at@[j] as int])@),
        decreases at@.len() - k,
    ))]
    while k < at.len() {
        let name = of[at[k]].as_str();
        let new = k == 0 || of[at[k - 1]].as_str() != name;
        proof_decl! { let ghost before = out@; }
        proof! { assert(lists(of@, of@[at@[k as int] as int]@)); }
        if new {
            out.push(name.to_owned());
            proof! {
                assert(out@[before.len() as int]@ == name@);
                assert forall|c: Seq<char>| #[trigger] lists(out@, c) implies lists(of@, c) by {
                    let i = choose|i: int| 0 <= i < out@.len() && (#[trigger] out@[i])@ == c;
                    if i < before.len() {
                        assert(before[i]@ == c);
                        assert(lists(before, c));
                    }
                }
                assert forall|c: Seq<char>| #[trigger] lists(before, c) implies lists(out@, c) by {
                    let i = choose|i: int| 0 <= i < before.len() && (#[trigger] before[i])@ == c;
                    assert(out@[i]@ == c);
                }
            }
        }
        proof! {
            assert forall|j: int| 0 <= j < k + 1 implies lists(out@, (#[trigger] of@[at@[j] as int])@) by {
                if j < k {
                    assert(lists(before, of@[at@[j] as int]@));
                } else if !new {
                    assert(of@[at@[k - 1] as int]@ == name@);
                    assert(lists(before, of@[at@[k - 1] as int]@));
                }
            }
        }
        k += 1;
    }
    proof! {
        assert forall|c: Seq<char>| lists(of@, c) implies #[trigger] lists(out@, c) by {
            let i = choose|i: int| 0 <= i < of@.len() && (#[trigger] of@[i])@ == c;
            assert(of@.len() == of.len());
            assert(at@.contains(i as usize));
            let j = choose|j: int| 0 <= j < at@.len() && at@[j] == i as usize;
            assert(lists(out@, of@[at@[j] as int]@));
        }
    }
    out
}

/// The first text in a list's own order that stands earlier in it too.
#[verus_spec(r =>
    ensures
        r matches Some(i) ==> {
            &&& i < of@.len()
            &&& exists|a: int| 0 <= a < i && (#[trigger] of@[a])@ == of@[i as int]@
            &&& forall|a: int, b: int| 0 <= a < b < i ==> (#[trigger] of@[a])@ != (#[trigger] of@[b])@
        },
        r is None ==> forall|a: int, b: int| 0 <= a < b < of@.len() ==> (#[trigger] of@[a])@ != (#[trigger] of@[b])@,
)]
pub(crate) fn repeated(of: &Vec<String>) -> Option<usize> {
    let at = indexed(of);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            indexes(at@, of@),
            i <= of@.len(),
            forall|a: int, b: int| 0 <= a < b < i ==> (#[trigger] of@[a])@ != (#[trigger] of@[b])@,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let first = first_indexed(of, &at, of[i].as_str());
        proof! { assert(lists(of@, of@[i as int]@)); }
        if let Some(first) = first {
            if first < i {
                proof! { assert(of@[first as int]@ == of@[i as int]@); }
                return Some(i);
            }
            proof! {
                assert forall|a: int| 0 <= a < i implies (#[trigger] of@[a])@ != of@[i as int]@ by {}
            }
        }
        i += 1;
    }
    None
}

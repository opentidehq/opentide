//! The numbers of some texts in the order of the texts, to look one up by
//! halving, and to take repeats out, without a look at each for each.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::function::sorted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::stood::lemma_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, texts};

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
use crate::key_order::{lemma_texts_chain, lemma_texts_turn};
use crate::sorting::{Stands, numbers_in_order};
#[cfg(verus_keep_ghost)]
use crate::sorting::{first, ordered};

/// Texts that stand by their code points.
#[verus_verify]
struct Texts<'a> {
    of: &'a Vec<String>,
}

verus! {

/// How two of some texts stand.
spec fn by_text(of: Seq<String>) -> spec_fn(int, int) -> Order {
    |i: int, j: int| texts(of[i]@, of[j]@)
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
        lemma_texts_chain(self.of@[i]@, self.of@[j]@, self.of@[k]@);
        lemma_texts_turn(self.of@[i]@, self.of@[j]@);
    }

    fn stands(&self, i: usize, j: usize) -> (r: Ordering) {
        compare(self.of[i].as_str(), self.of[j].as_str())
    }
}

/// Whether some numbers are those of some texts, all of them, in the order of
/// the texts.
pub(crate) open(crate) spec fn indexes(at: Seq<usize>, of: Seq<String>) -> bool {
    &&& forall|k: int| 0 <= k < at.len() ==> #[trigger] at[k] < of.len()
    &&& forall|i: usize| i < of.len() ==> #[trigger] at.contains(i)
    &&& forall|k: int, l: int|
        0 <= k < l < at.len() ==> !(texts(of[#[trigger] at[k] as int]@, of[#[trigger] at[l] as int]@)
            is After)
}

/// Two texts are tied exactly when they are the same.
proof fn lemma_tied(a: Seq<char>, b: Seq<char>)
    ensures
        texts(a, b) is Tied <==> a == b,
{
    lemma_keys(Key::Str(a), Key::Str(b));
}

} // verus!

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
        assert forall|k: int, l: int| 0 <= k < l < at@.len() implies !(texts(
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

/// Whether a list has a name, by halving its texts in order.
#[verus_spec(r =>
    requires
        indexes(at@, of@),
    ensures
        r == lists(of@, name@),
)]
pub(crate) fn has_indexed(of: &Vec<String>, at: &Vec<usize>, name: &str) -> bool {
    let mut low: usize = 0;
    let mut high: usize = at.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            indexes(at@, of@),
            low <= high <= at@.len(),
            forall|k: int| 0 <= k < low ==> texts(of@[#[trigger] at@[k] as int]@, name@) is Before,
            forall|k: int| high <= k < at@.len() ==> texts(of@[#[trigger] at@[k] as int]@, name@) is After,
        decreases high - low,
    ))]
    while low < high {
        let middle = low + (high - low) / 2;
        let here = at[middle];
        let found = compare(of[here].as_str(), name);
        proof_decl! { let ghost there = of@[here as int]@; }
        match found {
            Ordering::Equal => {
                proof! {
                    lemma_tied(there, name@);
                    assert(of@[here as int]@ == name@);
                }
                return true;
            }
            Ordering::Less => {
                proof! {
                    assert forall|k: int| 0 <= k < middle implies texts(
                        of@[#[trigger] at@[k] as int]@,
                        name@,
                    ) is Before by {
                        lemma_texts_chain(of@[at@[k] as int]@, there, name@);
                    }
                }
                low = middle + 1;
            }
            Ordering::Greater => {
                proof! {
                    assert forall|k: int| middle < k < at@.len() implies texts(
                        of@[#[trigger] at@[k] as int]@,
                        name@,
                    ) is After by {
                        let other = of@[at@[k] as int]@;
                        lemma_texts_turn(there, name@);
                        lemma_texts_turn(other, name@);
                        lemma_texts_chain(name@, there, other);
                    }
                }
                high = middle;
            }
        }
    }
    proof! {
        if lists(of@, name@) {
            let i = choose|i: int| 0 <= i < of@.len() && (#[trigger] of@[i])@ == name@;
            assert(of@.len() == of.len());
            assert(at@.contains(i as usize));
            let k = choose|k: int| 0 <= k < at@.len() && at@[k] == i as usize;
            lemma_tied(name@, name@);
        }
    }
    false
}

/// The same names, each once, in order.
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

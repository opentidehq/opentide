//! What of a whole condition changes how a part of it is lowered.

use super::shape::{is_field, literal_of, reads_a_field, without_plus};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    is_number, is_ored, is_twice, is_worked_out, looked_for, looked_for_in, ored_below,
};
use crate::eql::value::Literal;
use opentide_eql::reading::{Expr, How, Says};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{
    lemma_parts_smaller, lemma_same_both_ways, lemma_same_further, parts_of, same_says,
};
use vstd::prelude::*;

/// Where Elasticsearch makes `==` of `in` and the other way round: of `x in (1.5)` in an
/// `or`, and of `x == 1.5 or x == 7`. What a script computes is rounded beside a list alone.
#[verus_verify]
#[derive(Default)]
pub(in crate::eql) struct Merged {
    /// Whether it has an `or`, also one that it makes of the negation of an `and`.
    pub(super) ored: bool,
    /// What a script computes and is looked for more than once.
    pub(super) twice: Vec<Expr>,
}

#[verus_verify]
impl Merged {
    #[verus_spec(r => ensures r.is_of(*node))]
    pub(super) fn of(node: &Expr) -> Self {
        let mut twice: Vec<Expr> = Vec::new();
        if !may_be_ored(node, false) {
            let r = Self { ored: false, twice };
            proof! { lemma_not_merged(r, *node); }
            return r;
        }
        let mut all = Vec::new();
        gather_looked_for(node, &mut all);
        proof_decl! { let ghost said = looked_for(*node); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= all@.len(),
                views(all@) == said,
                forall|k: int| 0 <= k < twice@.len() ==> again(said, #[trigger] twice@[k], n as int),
                forall|j: int| 0 <= j < n && #[trigger] said_before(said, j) ==> among(twice@, said[j]),
            decreases all@.len() - n,
        ))]
        while n < all.len() {
            let one = all[n];
            proof_decl! { let ghost before = twice@; }
            let before_it = is_among(&all, n, one);
            if before_it && !is_one_of(&twice, one) {
                twice.push(copy_of(one));
            }
            proof! {
                assert(said[n as int] == *one);
                assert(before_it == said_before(said, n as int)) by {
                    if before_it {
                        let i = choose|i: int| 0 <= i < n && same_says(*#[trigger] all@[i], *one);
                        assert(said[i] == *all@[i]);
                        assert(same_says(said[i], said[n as int]));
                    }
                    if said_before(said, n as int) {
                        let i = choose|i: int| 0 <= i < n && same_says(#[trigger] said[i], said[n as int]);
                        assert(said[i] == *all@[i]);
                        assert(same_says(*all@[i], *one));
                    }
                }
                if before_it && !among(before, *one) {
                    assert(twice@.drop_last() =~= before);
                }
                lemma_more_twice(said, before, twice@, n as int);
            }
            n += 1;
        }
        let r = Self { ored: true, twice };
        proof! { lemma_merged(r, *node, said); }
        r
    }
}

/// Whether one of the first `n` says the same as this.
#[verus_spec(r =>
    requires
        n <= all@.len(),
    ensures
        r == exists|i: int| 0 <= i < n && same_says(*#[trigger] all@[i], *one),
)]
fn is_among(all: &[&Expr], n: usize, one: &Expr) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n <= all@.len(),
            forall|k: int| 0 <= k < i ==> !same_says(*#[trigger] all@[k], *one),
        decreases n - i,
    ))]
    while i < n {
        if all[i].same(one) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether one of them says the same as this.
#[verus_spec(r => ensures r == among(all@, *one))]
fn is_one_of(all: &[Expr], one: &Expr) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> !same_says(#[trigger] all@[k], *one),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i].same(one) {
            return true;
        }
        i += 1;
    }
    false
}

/// The expression once more.
// unproved(library): the derived clone of an expression
#[verus_verify(external_body)]
#[verus_spec(r => ensures same_says(r, *of))]
pub(super) fn copy_of(of: &Expr) -> Expr {
    of.clone()
}

/// Whether a condition has an `or`, or a negation of an `and`.
#[verus_spec(r =>
    ensures
        r == ored_below(*node, negated),
    decreases node,
)]
fn may_be_ored(node: &Expr, negated: bool) -> bool {
    let inner = match &node.says {
        Says::Or(_) => return true,
        Says::And(_) if negated => return true,
        // `(a and b) == false` is a negation too.
        Says::Not(_) | Says::Compare(..) => true,
        _ => negated,
    };
    let parts = node.parts();
    proof! { lemma_parts_smaller(*node); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            parts@.len() == parts_of(*node).len(),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
            forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
            forall|i: int| 0 <= i < n ==> !ored_below(#[trigger] parts_of(*node)[i], inner),
            inner == (negated || node.says is Not || node.says is Compare),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
        if may_be_ored(parts[n], inner) {
            proof! { assert(ored_below(parts_of(*node)[n as int], inner)); }
            return true;
        }
        n += 1;
    }
    false
}

/// Whether a script computes it from a field.
#[verus_spec(r => ensures r == is_worked_out(*node))]
fn is_computed(node: &Expr) -> bool {
    reads_a_field(node) && !is_field(node)
}

/// Whether the query writes a number.
#[verus_spec(r => ensures r == is_number(*node))]
fn is_a_number(node: &Expr) -> bool {
    matches!(literal_of(node), Some(Literal::Real(..) | Literal::Int(_)))
}

/// Adds what a script computes and compares with a number, or looks for in a list.
#[verus_spec(
    ensures
        views(final(all)@) == views(old(all)@) + looked_for(*node),
    decreases node,
)]
fn gather_looked_for<'e>(node: &'e Expr, all: &mut Vec<&'e Expr>) {
    proof_decl! { let ghost was = all@; }
    let found = match &node.says {
        Says::Compare(left, _, right) if is_computed(left) && is_a_number(right) => {
            Some(without_plus(left))
        }
        Says::Compare(left, _, right) if is_computed(right) && is_a_number(left) => {
            Some(without_plus(right))
        }
        Says::Among {
            of, how: How::In, ..
        } if is_computed(of) => Some(without_plus(of)),
        _ => None,
    };
    if let Some(found) = found {
        all.push(found);
        proof! { assert(views(all@) =~= views(was) + looked_for(*node)); }
        return;
    }
    let parts = node.parts();
    proof! {
        lemma_parts_smaller(*node);
        assert(views(all@) =~= views(was) + looked_for_in(*node, 0));
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            parts@.len() == parts_of(*node).len(),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
            forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
            views(all@) == views(was) + looked_for_in(*node, n as nat),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! { assert(is_smaller_than(parts_of(*node)[n as int], *node)); }
        gather_looked_for(parts[n], all);
        proof! {
            assert(looked_for_in(*node, (n + 1) as nat) == looked_for_in(*node, n as nat) + looked_for(parts_of(*node)[n as int]));
            assert(views(all@) =~= views(was) + looked_for_in(*node, (n + 1) as nat));
        }
        n += 1;
    }
}

verus! {

// What is looked for more than once ------------------------------------------
pub(super) open(super) spec fn views(all: Seq<&Expr>) -> Seq<Expr> {
    all.map_values(|of: &Expr| *of)
}

/// Whether one of them says the same as this.
pub(super) open(super) spec fn among(all: Seq<Expr>, side: Expr) -> bool {
    exists|k: int| 0 <= k < all.len() && same_says(#[trigger] all[k], side)
}

/// Whether what stands at `j` is said before it.
pub(super) open(super) spec fn said_before(said: Seq<Expr>, j: int) -> bool {
    exists|i: int| 0 <= i < j && same_says(#[trigger] said[i], said[j])
}

/// Whether this says what is said again among the first `n`.
pub(super) open(super) spec fn again(said: Seq<Expr>, known: Expr, n: int) -> bool {
    exists|j: int| 0 <= j < n && #[trigger] said_before(said, j) && same_says(known, said[j])
}

impl Merged {
    /// Whether it is that of a condition.
    pub(in crate::eql) closed spec fn is_of(self, whole: Expr) -> bool {
        &&& self.ored == is_ored(whole)
        &&& forall|side: Expr| #[trigger] among(self.twice@, side) <==> is_twice(whole, side)
    }

    /// Whether what says the same as this is looked for more than once.
    pub(super) fn is_repeated(&self, side: &Expr) -> (r: bool)
        ensures
            forall|whole: Expr| #[trigger] self.is_of(whole) ==> r == is_twice(whole, *side),
    {
        is_one_of(self.twice.as_slice(), side)
    }

    /// Whether Elasticsearch may make an `or` in the condition.
    pub(super) fn is_ored(&self) -> (r: bool)
        ensures
            forall|whole: Expr| #[trigger] self.is_of(whole) ==> r == is_ored(whole),
    {
        self.ored
    }
}

proof fn lemma_not_merged(r: Merged, node: Expr)
    requires
        !ored_below(node, false),
        !r.ored,
        r.twice@.len() == 0,
    ensures
        r.is_of(node),
{
}

proof fn lemma_more_twice(said: Seq<Expr>, before: Seq<Expr>, after: Seq<Expr>, n: int)
    requires
        0 <= n < said.len(),
        if said_before(said, n) && !among(before, said[n]) {
            after.len() == before.len() + 1 && after.drop_last() == before && same_says(
                after.last(),
                said[n],
            )
        } else {
            after == before
        },
        forall|k: int| 0 <= k < before.len() ==> again(said, #[trigger] before[k], n),
        forall|j: int| 0 <= j < n && #[trigger] said_before(said, j) ==> among(before, said[j]),
    ensures
        forall|k: int| 0 <= k < after.len() ==> again(said, #[trigger] after[k], n + 1),
        forall|j: int| 0 <= j < n + 1 && #[trigger] said_before(said, j) ==> among(after, said[j]),
{
    assert forall|k: int| 0 <= k < after.len() implies again(said, #[trigger] after[k], n + 1) by {
        if k < before.len() {
            assert(after[k] == before[k]) by {
                if after != before {
                    assert(after.drop_last()[k] == after[k]);
                }
            }
            assert(again(said, before[k], n));
        }
    }
    assert forall|j: int| 0 <= j < n + 1 && #[trigger] said_before(said, j) implies among(
        after,
        said[j],
    ) by {
        if j < n || among(before, said[j]) {
            let k = choose|k: int|
                0 <= k < before.len() && same_says(#[trigger] before[k], said[j]);
            assert(after[k] == before[k]) by {
                if after != before {
                    assert(after.drop_last()[k] == after[k]);
                }
            }
        } else {
            assert(after[after.len() - 1] == after.last());
        }
    }
}

proof fn lemma_merged(r: Merged, node: Expr, said: Seq<Expr>)
    requires
        r.ored,
        ored_below(node, false),
        said == looked_for(node),
        forall|k: int|
            0 <= k < r.twice@.len() ==> again(said, #[trigger] r.twice@[k], said.len() as int),
        forall|j: int|
            0 <= j < said.len() && #[trigger] said_before(said, j) ==> among(r.twice@, said[j]),
    ensures
        r.is_of(node),
{
    assert forall|side: Expr| #[trigger] among(r.twice@, side) <==> is_twice(node, side) by {
        if among(r.twice@, side) {
            lemma_twice_said(r.twice@, node, side);
        }
        if is_twice(node, side) {
            lemma_said_twice(r.twice@, node, side);
        }
    }
}

proof fn lemma_twice_said(twice: Seq<Expr>, node: Expr, side: Expr)
    requires
        is_ored(node),
        forall|k: int|
            0 <= k < twice.len() ==> again(
                looked_for(node),
                #[trigger] twice[k],
                looked_for(node).len() as int,
            ),
        among(twice, side),
    ensures
        is_twice(node, side),
{
    let said = looked_for(node);
    let k = choose|k: int| 0 <= k < twice.len() && same_says(#[trigger] twice[k], side);
    assert(again(said, twice[k], said.len() as int));
    let j = choose|j: int|
        0 <= j < said.len() && #[trigger] said_before(said, j) && same_says(twice[k], said[j]);
    let i = choose|i: int| 0 <= i < j && same_says(#[trigger] said[i], said[j]);
    lemma_same_both_ways(twice[k], said[j]);
    lemma_same_further(said[j], twice[k], side);
    assert(same_says(looked_for(node)[i], looked_for(node)[j]));
}

proof fn lemma_said_twice(twice: Seq<Expr>, node: Expr, side: Expr)
    requires
        forall|j: int|
            0 <= j < looked_for(node).len() && #[trigger] said_before(looked_for(node), j)
                ==> among(twice, looked_for(node)[j]),
        is_twice(node, side),
    ensures
        among(twice, side),
{
    let said = looked_for(node);
    let (i, j) = choose|i: int, j: int|
        0 <= i < j < looked_for(node).len() && same_says(
            #[trigger] looked_for(node)[i],
            #[trigger] looked_for(node)[j],
        ) && same_says(looked_for(node)[j], side);
    assert(same_says(said[i], said[j]));
    assert(said_before(said, j));
    let k = choose|k: int| 0 <= k < twice.len() && same_says(#[trigger] twice[k], said[j]);
    lemma_same_further(twice[k], said[j], side);
}

} // verus!

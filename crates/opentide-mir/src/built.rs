//! How the parts of a regular expression are put together, each behind those it
//! is made of.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::Tree;
use opentide_semantics::pattern::{Chars, Part};
#[cfg(verus_keep_ghost)]
use opentide_semantics::perl as formal;
use opentide_semantics::words::Case;

use crate::tree::Node;
#[cfg(verus_keep_ghost)]
use crate::tree::{in_order, is_behind, lemma_prefix, part_of, tree_of};

verus! {

/// The tree of a part made of no other.
pub(crate) open(crate) spec fn leaf(of: Node) -> Tree {
    match of {
        Node::One(parts, negated) => Tree::One(parts@, negated),
        Node::At(place) => Tree::At(place),
        Node::Back(n, case) => Tree::Back(n as nat, case),
        _ => Tree::Empty,
    }
}

/// Whether it is made of no other.
pub(crate) open(crate) spec fn is_leaf(of: Node) -> bool {
    of is Empty || of is One || of is At || of is Back
}

/// The trees of some parts.
pub(crate) open(crate) spec fn trees(of: Seq<Node>, which: Seq<usize>) -> Seq<Tree> {
    which.map_values(|i: usize| tree_of(of, i as nat))
}

/// Whether these are places of parts.
pub(crate) open(crate) spec fn are_in(of: Seq<Node>, which: Seq<usize>) -> bool {
    forall|i: int| 0 <= i < which.len() ==> #[trigger] which[i] < of.len()
}

/// The trees stay what they were.
pub(crate) proof fn lemma_trees(a: Seq<Node>, b: Seq<Node>, which: Seq<usize>)
    requires
        a.is_prefix_of(b),
        are_in(a, which),
    ensures
        trees(a, which) == trees(b, which),
        are_in(b, which),
{
    assert forall|i: int| 0 <= i < which.len() implies trees(a, which)[i] == trees(b, which)[i] by {
        lemma_prefix(a, b, which[i] as nat);
    }
    assert(trees(a, which) =~= trees(b, which));
}

/// A row of some items and what ends it.
pub(crate) open(crate) spec fn row_of(items: Seq<Tree>, end: Tree) -> Tree
    decreases items.len(),
{
    if items.len() == 0 {
        end
    } else {
        row_of(items.drop_last(), Tree::Row(Box::new(items.last()), Box::new(end)))
    }
}

/// Some alternatives and the last.
pub(crate) open(crate) spec fn either_of(rows: Seq<Tree>, end: Tree) -> Tree
    decreases rows.len(),
{
    if rows.len() == 0 {
        end
    } else {
        either_of(rows.drop_last(), Tree::Either(Box::new(rows.last()), Box::new(end)))
    }
}

/// Some rows that match alike, and the last.
pub(crate) open(crate) spec fn both_of(rows: Seq<Tree>, end: Tree) -> Tree
    decreases rows.len(),
{
    if rows.len() == 0 {
        end
    } else {
        both_of(rows.drop_last(), Tree::Both(Box::new(rows.last()), Box::new(end)))
    }
}

/// One item more.
pub(crate) proof fn lemma_row(items: Seq<Tree>, t: Tree)
    ensures
        forall|end: Tree| #[trigger]
            row_of(items.push(t), end) == row_of(items, Tree::Row(Box::new(t), Box::new(end))),
{
    assert(items.push(t).drop_last() =~= items);
}

/// One alternative more.
pub(crate) proof fn lemma_either(items: Seq<Tree>, t: Tree)
    ensures
        forall|end: Tree| #[trigger]
            either_of(items.push(t), end) == either_of(
                items,
                Tree::Either(Box::new(t), Box::new(end)),
            ),
{
    assert(items.push(t).drop_last() =~= items);
}

/// One of these more.
pub(crate) proof fn lemma_both(items: Seq<Tree>, t: Tree)
    ensures
        forall|end: Tree| #[trigger]
            both_of(items.push(t), end) == both_of(items, Tree::Both(Box::new(t), Box::new(end))),
{
    assert(items.push(t).drop_last() =~= items);
}

/// Whether no part is one that only Lucene has.
pub(crate) open(crate) spec fn all_plain(of: Seq<Node>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> !(#[trigger] of[i] is Both || of[i] is Not)
}

} // verus!

/// Adds a part.
#[verus_spec(r =>
    requires
        in_order(old(of)@),
        is_behind(node, old(of)@.len()),
    ensures
        final(of)@ == old(of)@.push(node),
        old(of)@.is_prefix_of(final(of)@),
        in_order(final(of)@),
        all_plain(old(of)@) && !(node is Both || node is Not) ==> all_plain(final(of)@),
        r == old(of)@.len(),
        r < final(of)@.len(),
        is_leaf(node) ==> tree_of(final(of)@, r as nat) == leaf(node),
        forall|i: nat| i < r ==> #[trigger] tree_of(final(of)@, i) == tree_of(old(of)@, i),
)]
pub(crate) fn add(of: &mut Vec<Node>, node: Node) -> usize {
    let r = of.len();
    of.push(node);
    proof! {
        assert forall|i: nat| i < r implies #[trigger] tree_of(of@, i) == tree_of(old(of)@, i) by {
            lemma_prefix(old(of)@, of@, i);
        }
    }
    r
}

/// One character under a letter case.
#[verus_spec(r =>
    ensures
        is_leaf(r),
        leaf(r) == formal::one(c, case),
)]
pub(crate) fn one(c: char, case: Case) -> Node {
    alone(
        Part {
            of: Chars::Range(c, c),
            negated: false,
            case,
        },
        false,
    )
}

/// The characters of one part.
#[verus_spec(r =>
    ensures
        is_leaf(r),
        leaf(r) == Tree::One(seq![part], negated),
)]
pub(crate) fn alone(part: Part, negated: bool) -> Node {
    let parts: Vec<Part> = vec![part];
    proof! { assert(parts@ =~= seq![part]); }
    Node::One(parts, negated)
}

/// Puts items into a row before what ends it.
#[verus_spec(r =>
    requires
        in_order(old(nodes)@),
        are_in(old(nodes)@, items@),
        last < old(nodes)@.len(),
    ensures
        old(nodes)@.is_prefix_of(final(nodes)@),
        in_order(final(nodes)@),
        all_plain(old(nodes)@) ==> all_plain(final(nodes)@),
        r < final(nodes)@.len(),
        tree_of(final(nodes)@, r as nat) == row_of(
            trees(old(nodes)@, items@),
            tree_of(old(nodes)@, last as nat),
        ),
)]
pub(crate) fn as_row(nodes: &mut Vec<Node>, items: Vec<usize>, last: usize) -> usize {
    let mut left = items;
    let mut t = last;
    proof_decl! {
        let ghost all = trees(old(nodes)@, items@);
        let ghost end = tree_of(old(nodes)@, last as nat);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all == trees(old(nodes)@, items@),
            end == tree_of(old(nodes)@, last as nat),
            old(nodes)@.is_prefix_of(nodes@),
            in_order(nodes@),
            all_plain(old(nodes)@) ==> all_plain(nodes@),
            are_in(nodes@, left@),
            t < nodes@.len(),
            row_of(all, end) == row_of(trees(nodes@, left@), tree_of(nodes@, t as nat)),
        decreases left@.len(),
    ))]
    loop {
        proof_decl! {
            let ghost was = nodes@;
            let ghost had = left@;
        }
        let Some(a) = left.pop() else {
            return t;
        };
        proof! {
            assert(left@ == had.drop_last());
            assert(a == had[had.len() - 1]);
            assert(trees(was, had).drop_last() =~= trees(was, left@));
            assert(trees(was, had).last() == tree_of(was, a as nat));
        }
        proof_decl! { let ghost behind = t; }
        t = add(nodes, Node::Row(a, t));
        proof! {
            lemma_trees(was, nodes@, left@);
            assert(tree_of(nodes@, a as nat) == tree_of(was, a as nat));
            assert(tree_of(nodes@, behind as nat) == tree_of(was, behind as nat));
        }
    }
}

/// Puts alternatives before the last.
#[verus_spec(r =>
    requires
        in_order(old(nodes)@),
        are_in(old(nodes)@, rows@),
        last < old(nodes)@.len(),
    ensures
        old(nodes)@.is_prefix_of(final(nodes)@),
        in_order(final(nodes)@),
        all_plain(old(nodes)@) ==> all_plain(final(nodes)@),
        r < final(nodes)@.len(),
        tree_of(final(nodes)@, r as nat) == either_of(
            trees(old(nodes)@, rows@),
            tree_of(old(nodes)@, last as nat),
        ),
)]
pub(crate) fn as_either(nodes: &mut Vec<Node>, rows: Vec<usize>, last: usize) -> usize {
    let mut left = rows;
    let mut t = last;
    proof_decl! {
        let ghost all = trees(old(nodes)@, rows@);
        let ghost end = tree_of(old(nodes)@, last as nat);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all == trees(old(nodes)@, rows@),
            end == tree_of(old(nodes)@, last as nat),
            old(nodes)@.is_prefix_of(nodes@),
            in_order(nodes@),
            all_plain(old(nodes)@) ==> all_plain(nodes@),
            are_in(nodes@, left@),
            t < nodes@.len(),
            either_of(all, end) == either_of(trees(nodes@, left@), tree_of(nodes@, t as nat)),
        decreases left@.len(),
    ))]
    loop {
        proof_decl! {
            let ghost was = nodes@;
            let ghost had = left@;
        }
        let Some(a) = left.pop() else {
            return t;
        };
        proof! {
            assert(left@ == had.drop_last());
            assert(a == had[had.len() - 1]);
            assert(trees(was, had).drop_last() =~= trees(was, left@));
            assert(trees(was, had).last() == tree_of(was, a as nat));
        }
        proof_decl! { let ghost behind = t; }
        t = add(nodes, Node::Either(a, t));
        proof! {
            lemma_trees(was, nodes@, left@);
            assert(tree_of(nodes@, a as nat) == tree_of(was, a as nat));
            assert(tree_of(nodes@, behind as nat) == tree_of(was, behind as nat));
        }
    }
}

/// Puts rows that match alike before the last.
#[verus_spec(r =>
    requires
        in_order(old(nodes)@),
        are_in(old(nodes)@, rows@),
        last < old(nodes)@.len(),
    ensures
        old(nodes)@.is_prefix_of(final(nodes)@),
        in_order(final(nodes)@),
        r < final(nodes)@.len(),
        tree_of(final(nodes)@, r as nat) == both_of(
            trees(old(nodes)@, rows@),
            tree_of(old(nodes)@, last as nat),
        ),
)]
pub(crate) fn as_both(nodes: &mut Vec<Node>, rows: Vec<usize>, last: usize) -> usize {
    let mut left = rows;
    let mut t = last;
    proof_decl! {
        let ghost all = trees(old(nodes)@, rows@);
        let ghost end = tree_of(old(nodes)@, last as nat);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all == trees(old(nodes)@, rows@),
            end == tree_of(old(nodes)@, last as nat),
            old(nodes)@.is_prefix_of(nodes@),
            in_order(nodes@),
            are_in(nodes@, left@),
            t < nodes@.len(),
            both_of(all, end) == both_of(trees(nodes@, left@), tree_of(nodes@, t as nat)),
        decreases left@.len(),
    ))]
    loop {
        proof_decl! {
            let ghost was = nodes@;
            let ghost had = left@;
        }
        let Some(a) = left.pop() else {
            return t;
        };
        proof! {
            assert(left@ == had.drop_last());
            assert(a == had[had.len() - 1]);
            assert(trees(was, had).drop_last() =~= trees(was, left@));
            assert(trees(was, had).last() == tree_of(was, a as nat));
        }
        proof_decl! { let ghost behind = t; }
        t = add(nodes, Node::Both(a, t));
        proof! {
            lemma_trees(was, nodes@, left@);
            assert(tree_of(nodes@, a as nat) == tree_of(was, a as nat));
            assert(tree_of(nodes@, behind as nat) == tree_of(was, behind as nat));
        }
    }
}

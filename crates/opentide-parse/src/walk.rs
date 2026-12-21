//! One walk over a tree for every check of an analysis and its highlight
//! (ADR 0014 §5a). rowan allocates a cursor for each node and token a walk
//! visits; an analysis whose checks walk the tree and whose highlight walks
//! it again pays for every element twice. [`walk_once`] visits each element
//! once, in preorder (tokens in document order), from one stack, and hands
//! each to the caller with its depth, so the caller can run its checks on the
//! nodes and gather its highlight from the tokens in the same pass.
//!
//! Proved with Verus (#2637, `.agents/skills/verus/SKILL.md`) over an
//! abstract tree, each element's `Shape` and `path`: the elements
//! [`walk_once`] hands out, with their depths, are exactly `preorder` of
//! the root's shape (every element once, a node before its children, the
//! children in order, each at its depth), given rowan's child iterator as
//! trusted (`push_children`, docs/internal/proofs.md). A caller that keeps
//! an [`Ancestors`] as its documentation says gets, at each element, the
//! paths of exactly its ancestors, root first (`lemma_ancestors`).

use rowan::{Language, NodeOrToken, SyntaxElement, SyntaxNode};
#[cfg(verus_keep_ghost)]
use rowan::{SyntaxKind, SyntaxToken};
use vstd::prelude::*;

/// rowan's child iterator: the children of `node`, pushed on `stack` last
/// first at `depth`, so the first pops first. Trusted
/// (docs/internal/proofs.md): `children_with_tokens` yields each child once,
/// in order.
#[verus_verify(external_body)]
#[verus_spec(
    ensures
        ({
            let kids = shape(NodeOrToken::Node(*node)).kids;
            let n = old(stack)@.len();
            &&& final(stack)@.len() == n + kids.len()
            &&& final(stack)@.take(n as int) == old(stack)@
            &&& forall|i: int|
                0 <= i < kids.len() ==> {
                    let c = #[trigger] final(stack)@[n + kids.len() - 1 - i];
                    &&& c.1 == depth
                    &&& shape(c.0) == kids[i]
                    &&& path(c.0) == path(NodeOrToken::Node(*node)).push(i as nat)
                }
        }),
)]
fn push_children<L: Language>(
    node: &SyntaxNode<L>,
    depth: usize,
    stack: &mut Vec<(SyntaxElement<L>, usize)>,
) {
    // The children go on the stack in order and are reversed in place, so
    // the first pops first: no scratch vector to fill and drain (a second
    // copy of every element, #2507).
    let start = stack.len();
    stack.extend(node.children_with_tokens().map(|c| (c, depth)));
    if let Some(pushed) = stack.get_mut(start..) {
        pushed.reverse();
    }
}

/// A clone of `n`: the same cursor (rowan's clone shares it). Trusted:
/// docs/internal/proofs.md.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == *n)]
fn clone_node<L: Language>(n: &SyntaxNode<L>) -> SyntaxNode<L> {
    n.clone()
}

/// A walk of a subtree in preorder, one element at a time
/// ([`Walk::next`]), for a caller whose loop is proved: [`walk_once`] is the
/// same walk with a closure. Its stack holds each element and its depth, the
/// next to visit last; a ghost record holds what it has handed out
/// (`visited`), a prefix of the whole walk (`whole`).
#[verus_verify(reject_recursive_types(L))]
pub struct Walk<L: Language> {
    stack: Vec<(SyntaxElement<L>, usize)>,
    /// The entries handed out so far, in order.
    #[cfg(verus_keep_ghost_body)]
    seen: Ghost<Seq<Entry>>,
    /// Every entry of the walk: the root's subtree in preorder.
    #[cfg(verus_keep_ghost_body)]
    all: Ghost<Seq<Entry>>,
}

#[verus_verify]
impl<L: Language> Walk<L> {
    /// A walk of `root`'s subtree, `root` at depth 0.
    #[verus_spec(r =>
        ensures
            r.inv(),
            r.rest() == preorder(
                shape(NodeOrToken::Node(*root)),
                path(NodeOrToken::Node(*root)),
                0,
            ),
            r.whole() == preorder(
                shape(NodeOrToken::Node(*root)),
                path(NodeOrToken::Node(*root)),
                0,
            ),
            r.visited() == Seq::<Entry>::empty(),
    )]
    pub fn new(root: &SyntaxNode<L>) -> Self {
        let e = NodeOrToken::Node(clone_node(root));
        proof! {
            axiom_rowan_shape(e);
        }
        proof_with! { seen: Ghost(Seq::empty()), all: Ghost(preorder(shape(e), path(e), 0)) }
        let r = Self {
            stack: vec![(e, 0)],
        };
        proof! {
            assert(r.stack@.drop_last() =~= Seq::<(SyntaxElement<L>, usize)>::empty());
            assert(r.stack@.last() == (e, 0usize));
            let t = shape(e);
            assert(pending(r.stack@.drop_last()) == Seq::<Entry>::empty());
            assert(pending(r.stack@) == preorder(t, path(e), 0) + Seq::<Entry>::empty());
            assert(pending(r.stack@) =~= preorder(t, path(e), 0));
            assert(r.seen@ + pending(r.stack@) =~= pending(r.stack@));
        }
        r
    }

    /// The next element and its depth: the first of `Walk::rest`, which
    /// it leaves; `None` when nothing is left.
    #[expect(
        clippy::should_implement_trait,
        reason = "Verus proves `next`'s ensures on an inherent method; `walk_once` is the loop"
    )]
    #[verus_spec(r =>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).whole() == old(self).whole(),
            match r {
                None => {
                    &&& old(self).rest().len() == 0
                    &&& final(self).visited() == old(self).visited()
                    &&& final(self).visited() == final(self).whole()
                },
                Some((e, d)) => {
                    &&& old(self).rest().len() > 0
                    &&& old(self).rest()[0] == entry(e, d)
                    &&& final(self).rest() == old(self).rest().skip(1)
                    &&& final(self).visited() == old(self).visited().push(entry(e, d))
                },
            },
    )]
    pub fn next(&mut self) -> Option<(SyntaxElement<L>, usize)> {
        proof_decl! { let ghost before = self.stack@; }
        proof_decl! { let ghost seen0 = self.seen@; }
        match self.stack.pop() {
            None => {
                proof! {
                    assert(before.len() == 0);
                    assert(self.seen@ + pending(self.stack@) =~= self.seen@);
                }
                None
            }
            Some((element, depth)) => {
                proof_decl! { let ghost base = self.stack@; }
                proof_decl! { let ghost t = shape(element); }
                proof! {
                    assert(before.last() == (element, depth));
                    assert(base =~= before.drop_last());
                    assert(depth + height(t) < usize::MAX);
                    axiom_rowan_shape(element);
                }
                if let NodeOrToken::Node(node) = &element {
                    push_children(node, depth + 1, &mut self.stack);
                    proof! {
                        assert(NodeOrToken::Node(*node) == element);
                        lemma_push_children(
                            base,
                            self.stack@,
                            t.kids,
                            path(element),
                            (depth + 1) as usize,
                            0,
                        );
                        assert forall|i: int| 0 <= i < self.stack@.len() implies {
                            let (e, d) = #[trigger] self.stack@[i];
                            d + height(shape(e)) < usize::MAX
                        } by {
                            if i < base.len() {
                                assert(self.stack@[i] == self.stack@.take(base.len() as int)[i]);
                                assert(self.stack@[i] == before[i]);
                            } else {
                                let k = base.len() + t.kids.len() - 1 - i;
                                assert(i == base.len() + t.kids.len() - 1 - k);
                                lemma_kid_height(t, k);
                            }
                        }
                    };
                } else {
                    proof! {
                        assert(t.kids.len() == 0);
                        assert(self.stack@ =~= base);
                        assert(forall|i: int| 0 <= i < base.len() ==> base[i] == before[i]);
                    };
                }
                proof! {
                    assert(pending(before) == preorder(t, path(element), depth as nat) + pending(
                        base,
                    ));
                    assert(forest(t.kids, path(element), depth as nat + 1, 0) + pending(base)
                        =~= pending(before).skip(1));
                    if t.kids.len() == 0 {
                        assert(forest(t.kids, path(element), depth as nat + 1, 0) =~= Seq::<
                            Entry,
                        >::empty());
                        assert(pending(self.stack@) =~= pending(before).skip(1));
                    }
                }
                proof! { self.seen = Ghost(seen0.push(entry(element, depth))); }
                proof! {
                    let x = pending(before);
                    assert(x[0] == entry(element, depth));
                    assert(seen0.push(x[0]) + x.skip(1) =~= seen0 + x);
                }
                Some((element, depth))
            }
        }
    }
}

/// The nodes above the element a [`walk_once`] visits, in a caller's own
/// type: [`Ancestors::at`] cuts the stack to the element's depth and gives
/// it, root first; [`Ancestors::push`] adds a node the walk enters. The
/// caller pushes every node it meets, after reading its ancestors: a node
/// left out would shift the depths, and an element below it would get too
/// few ancestors.
#[verus_verify]
#[derive(Debug)]
pub struct Ancestors<T>(Vec<T>);

#[verus_verify]
impl<T> Ancestors<T> {
    /// Cuts the stack to its first `depth` nodes, when it has more.
    #[verus_spec(
        ensures
            depth <= old(self)@.len() ==> final(self)@ == old(self)@.take(depth as int),
            depth > old(self)@.len() ==> final(self)@ == old(self)@,
    )]
    fn cut(&mut self, depth: usize) {
        self.0.truncate(depth);
    }

    /// Enters a node: the elements below it have it as their last ancestor.
    #[verus_spec(ensures final(self)@ == old(self)@.push(node))]
    pub fn push(&mut self, node: T) {
        self.0.push(node);
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// rowan's `Language` and its cursors, opaque: what a proof knows of an
// element is its `shape` and `path`. Trusted: docs/internal/proofs.md.
#[cfg(verus_keep_ghost)]
#[verifier::external_trait_specification]
/// rowan's `Language`, as Verus sees it.
pub trait ExLanguage: Sized + Copy + core::fmt::Debug + Eq + Ord + core::hash::Hash {
    /// The trait this specifies.
    type ExternalTraitSpecificationFor: Language;

    /// The language's syntax kinds.
    type Kind: Sized + Copy + core::fmt::Debug + Eq + Ord + core::hash::Hash;

    /// A kind from rowan's raw kind.
    fn kind_from_raw(raw: SyntaxKind) -> Self::Kind;

    /// A kind as rowan's raw kind.
    fn kind_to_raw(kind: Self::Kind) -> SyntaxKind;
}

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(L)]
/// rowan's node cursor, opaque.
pub struct ExSyntaxNode<L: Language>(SyntaxNode<L>);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(L)]
/// rowan's token cursor, opaque.
pub struct ExSyntaxToken<L: Language>(SyntaxToken<L>);

/// The shape of an element's subtree: whether it is a node, and its
/// children's shapes in order (a token has none).
pub ghost struct Shape {
    /// Whether the element is a node.
    pub node: bool,
    /// The children, in order.
    pub kids: Seq<Shape>,
}

/// The shape of `e`'s subtree in rowan's tree. Trusted, with [`path`] and
/// `push_children` (docs/internal/proofs.md).
pub uninterp spec fn shape<L: Language>(e: SyntaxElement<L>) -> Shape;

/// Where `e` is in its tree: the child indices from the root. Two elements
/// of a tree are at different paths.
pub uninterp spec fn path<L: Language>(e: SyntaxElement<L>) -> Seq<nat>;

/// How many levels a shape has below its top.
pub open spec fn height(t: Shape) -> nat
    decreases t, 0int,
{
    forest_height(t.kids, 0)
}

/// The tallest of `ts[i..]`, one level up.
pub open spec fn forest_height(ts: Seq<Shape>, i: nat) -> nat
    decreases ts, ts.len() - i,
{
    if i >= ts.len() {
        0
    } else {
        let h = height(ts[i as int]) + 1;
        let rest = forest_height(ts, i + 1);
        if h >= rest {
            h
        } else {
            rest
        }
    }
}

/// A token has no children, and the same holds all the way down.
pub open spec fn shape_wf(t: Shape) -> bool
    decreases t, 0int,
{
    (!t.node ==> t.kids.len() == 0) && forest_wf(t.kids, 0)
}

/// Every shape of `ts[i..]` is well formed.
pub open spec fn forest_wf(ts: Seq<Shape>, i: nat) -> bool
    decreases ts, ts.len() - i,
{
    i >= ts.len() || (shape_wf(ts[i as int]) && forest_wf(ts, i + 1))
}

/// What a walk visits of an element: its path, its depth and whether it is
/// a node.
pub type Entry = (Seq<nat>, nat, bool);

/// The elements of the subtree of shape `t` at path `p` and depth `d`, in
/// preorder: the element, then each child's subtree in order, one level
/// deeper.
pub open spec fn preorder(t: Shape, p: Seq<nat>, d: nat) -> Seq<Entry>
    decreases t, 0int,
{
    seq![(p, d, t.node)] + forest(t.kids, p, d + 1, 0)
}

/// The subtrees of the children `ts[i..]` of the element at path `p`, at
/// depth `d`, in preorder.
pub open spec fn forest(ts: Seq<Shape>, p: Seq<nat>, d: nat, i: nat) -> Seq<Entry>
    decreases ts, ts.len() - i,
{
    if i >= ts.len() {
        Seq::empty()
    } else {
        preorder(ts[i as int], p.push(i), d) + forest(ts, p, d, i + 1)
    }
}

/// What rowan's elements are known to be. Trusted (docs/internal/proofs.md):
/// an element is a node exactly when its shape says so, a token has no
/// children, and no tree in memory has `usize::MAX` levels.
#[verifier::external_body]
pub proof fn axiom_rowan_shape<L: Language>(e: SyntaxElement<L>)
    ensures
        shape(e).node == (e is Node),
        shape_wf(shape(e)),
        height(shape(e)) < usize::MAX,
{
}

/// What is left to visit of a walk's stack, top first: the subtree of each
/// element in preorder, from its depth.
pub open spec fn pending<L: Language>(stack: Seq<(SyntaxElement<L>, usize)>) -> Seq<Entry>
    decreases stack.len(),
{
    if stack.len() == 0 {
        Seq::empty()
    } else {
        let (e, d) = stack.last();
        preorder(shape(e), path(e), d as nat) + pending(stack.drop_last())
    }
}

/// The entry of an element a walk hands out at depth `d`.
pub open spec fn entry<L: Language>(e: SyntaxElement<L>, d: usize) -> Entry {
    (path(e), d as nat, shape(e).node)
}

/// A child is at least one level shorter than its parent.
proof fn lemma_kid_height(t: Shape, i: int)
    requires
        0 <= i < t.kids.len(),
    ensures
        height(t.kids[i]) + 1 <= height(t),
{
    lemma_forest_height(t.kids, 0, i);
}

/// The tallest of `ts[j..]` is at least each of them, one level up.
proof fn lemma_forest_height(ts: Seq<Shape>, j: nat, i: int)
    requires
        j <= i < ts.len(),
    ensures
        height(ts[i]) + 1 <= forest_height(ts, j),
    decreases ts.len() - j,
{
    if j < i {
        lemma_forest_height(ts, j + 1, i);
    }
}

/// Pushing a node's children last first, at one level deeper, leaves its
/// children's subtrees to visit, in order, before the rest.
proof fn lemma_push_children<L: Language>(
    base: Seq<(SyntaxElement<L>, usize)>,
    stack: Seq<(SyntaxElement<L>, usize)>,
    kids: Seq<Shape>,
    p: Seq<nat>,
    d: usize,
    j: nat,
)
    requires
        j <= kids.len(),
        stack.len() == base.len() + kids.len() - j,
        stack.take(base.len() as int) == base,
        forall|i: int|
            j <= i < kids.len() ==> {
                let c = #[trigger] stack[base.len() + kids.len() - 1 - i];
                &&& c.1 == d
                &&& shape(c.0) == kids[i]
                &&& path(c.0) == p.push(i as nat)
            },
    ensures
        pending(stack) == forest(kids, p, d as nat, j) + pending(base),
    decreases kids.len() - j,
{
    if j == kids.len() {
        assert(stack =~= base);
        assert(forest(kids, p, d as nat, j) =~= Seq::<Entry>::empty());
        assert(Seq::<Entry>::empty() + pending(base) =~= pending(base));
    } else {
        let shorter = stack.drop_last();
        assert(shorter.take(base.len() as int) =~= base);
        assert forall|i: int| j + 1 <= i < kids.len() implies {
            let c = #[trigger] shorter[base.len() + kids.len() - 1 - i];
            &&& c.1 == d
            &&& shape(c.0) == kids[i]
            &&& path(c.0) == p.push(i as nat)
        } by {
            assert(shorter[base.len() + kids.len() - 1 - i] == stack[base.len() + kids.len() - 1
                - i]);
        }
        lemma_push_children(base, shorter, kids, p, d, j + 1);
        let top = stack[base.len() + kids.len() - 1 - j];
        assert(stack.last() == top);
        assert(pending(stack) == preorder(kids[j as int], p.push(j), d as nat) + pending(shorter));
        assert(pending(stack) =~= forest(kids, p, d as nat, j) + pending(base));
    }
}

impl<L: Language> Walk<L> {
    /// What is left to visit, in order.
    pub closed spec fn rest(&self) -> Seq<Entry> {
        pending(self.stack@)
    }

    /// The entries handed out so far, in order.
    pub closed spec fn visited(&self) -> Seq<Entry> {
        self.seen@
    }

    /// The whole walk: `preorder(shape(root), path(root), 0)`.
    pub closed spec fn whole(&self) -> Seq<Entry> {
        self.all@
    }

    /// No element on the stack can push a depth past `usize::MAX`, and what
    /// was handed out and what is left make the whole walk.
    pub closed spec fn inv(&self) -> bool {
        &&& forall|i: int|
            0 <= i < self.stack@.len() ==> {
                let (e, d) = #[trigger] self.stack@[i];
                d + height(shape(e)) < usize::MAX
            }
        &&& self.seen@ + pending(self.stack@) == self.all@
    }

    /// What was handed out is a prefix of the whole walk.
    pub proof fn lemma_visited_prefix(&self)
        requires
            self.inv(),
        ensures
            self.visited().len() + self.rest().len() == self.whole().len(),
            self.visited() == self.whole().take(self.visited().len() as int),
            self.rest() == self.whole().skip(self.visited().len() as int),
    {
        assert(self.seen@ =~= (self.seen@ + pending(self.stack@)).take(self.seen@.len() as int));
        assert(pending(self.stack@) =~= (self.seen@ + pending(self.stack@)).skip(
            self.seen@.len() as int,
        ));
    }
}

/// The paths of the `d` ancestors of the element at path `p` at depth `d`,
/// root first: the prefixes of `p` one to `d` levels shorter.
pub open spec fn ancestors(p: Seq<nat>, d: nat) -> Seq<Seq<nat>> {
    Seq::new(d, |i: int| p.take(p.len() - d + i))
}

/// What an [`Ancestors`] holds after a caller cut it to each entry's depth
/// and pushed each node, from `s`: what its documentation asks.
pub open spec fn kept(s: Seq<Seq<nat>>, entries: Seq<Entry>) -> Seq<Seq<nat>>
    decreases entries.len(),
{
    if entries.len() == 0 {
        s
    } else {
        let before = kept(s, entries.drop_last());
        let (p, d, node) = entries.last();
        let cut = before.take(d as int);
        if node {
            cut.push(p)
        } else {
            cut
        }
    }
}

/// Every element of the subtree has its ancestors kept when the walk
/// reaches it: an [`Ancestors`] cut to the depth gives exactly them.
pub open spec fn keeps_ancestors(s: Seq<Seq<nat>>, entries: Seq<Entry>) -> bool {
    forall|k: int|
        0 <= k < entries.len() ==> {
            let (p, d, _) = #[trigger] entries[k];
            let held = kept(s, entries.take(k));
            held.len() >= d && held.take(d as int) == ancestors(p, d)
        }
}

proof fn lemma_kept_concat(s: Seq<Seq<nat>>, a: Seq<Entry>, b: Seq<Entry>)
    ensures
        kept(s, a + b) == kept(kept(s, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_kept_concat(s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// The ancestors of a child are the parent's and the parent.
proof fn lemma_ancestors_push(p: Seq<nat>, d: nat, i: nat)
    requires
        d <= p.len(),
    ensures
        ancestors(p.push(i), d + 1) == ancestors(p, d).push(p),
{
    let q = p.push(i);
    assert forall|k: int| 0 <= k < d + 1 implies #[trigger] ancestors(q, d + 1)[k] == ancestors(
        p,
        d,
    ).push(p)[k] by {
        assert(q.take(q.len() - (d + 1) + k) =~= p.take(p.len() - d + k));
    }
    assert(ancestors(q, d + 1) =~= ancestors(p, d).push(p));
}

/// Keeping ancestors over `a` then over `b` keeps them over `a + b`.
proof fn lemma_keeps_concat(s: Seq<Seq<nat>>, a: Seq<Entry>, b: Seq<Entry>)
    requires
        keeps_ancestors(s, a),
        keeps_ancestors(kept(s, a), b),
    ensures
        keeps_ancestors(s, a + b),
{
    let all = a + b;
    assert forall|k: int| 0 <= k < all.len() implies {
        let (q, e, _) = #[trigger] all[k];
        let held = kept(s, all.take(k));
        held.len() >= e && held.take(e as int) == ancestors(q, e)
    } by {
        if k < a.len() {
            assert(all[k] == a[k]);
            assert(all.take(k) =~= a.take(k));
        } else {
            let j = k - a.len();
            assert(all[k] == b[j]);
            assert(all.take(k) =~= a + b.take(j));
            lemma_kept_concat(s, a, b.take(j));
        }
    }
}

/// The walk of a subtree keeps the ancestors of each of its elements, from
/// a state that holds the subtree root's, and leaves those.
proof fn lemma_keeps_preorder(t: Shape, p: Seq<nat>, d: nat, s: Seq<Seq<nat>>)
    requires
        shape_wf(t),
        d <= p.len(),
        s.len() >= d,
        s.take(d as int) == ancestors(p, d),
    ensures
        keeps_ancestors(s, preorder(t, p, d)),
        kept(s, preorder(t, p, d)).len() >= d,
        kept(s, preorder(t, p, d)).take(d as int) == ancestors(p, d),
    decreases t, 0int,
{
    let head = seq![(p, d, t.node)];
    assert(head.drop_last() =~= Seq::<Entry>::empty());
    assert(kept(s, head.drop_last()) == s);
    assert(head.last() == (p, d, t.node));
    let s1 = kept(s, head);
    assert(s1 == if t.node {
        s.take(d as int).push(p)
    } else {
        s.take(d as int)
    });
    assert(keeps_ancestors(s, head)) by {
        assert(head.take(0) =~= Seq::<Entry>::empty());
    }
    let rest = forest(t.kids, p, d + 1, 0);
    assert(preorder(t, p, d) == head + rest);
    let s2 = kept(s1, rest);
    if t.node {
        lemma_ancestors_push(p, d, 0);
        assert(s1.take(d as int + 1) =~= ancestors(p, d).push(p));
        lemma_keeps_forest(t.kids, p, d + 1, 0, s1);
        assert(s2.take(d as int + 1).take(d as int) =~= s2.take(d as int));
        assert(ancestors(p, d).push(p).take(d as int) =~= ancestors(p, d));
    } else {
        assert(rest =~= Seq::<Entry>::empty());
        assert(s2 == s1);
        assert(s1.take(d as int) =~= s1);
    }
    lemma_kept_concat(s, head, rest);
    lemma_keeps_concat(s, head, rest);
}

/// [`lemma_keeps_preorder`] for the children `ts[i..]` of the node at path
/// `p`, at depth `d` (one below the node), from a state that holds their
/// ancestors.
proof fn lemma_keeps_forest(ts: Seq<Shape>, p: Seq<nat>, d: nat, i: nat, s: Seq<Seq<nat>>)
    requires
        forest_wf(ts, i),
        d >= 1,
        d - 1 <= p.len(),
        s.len() >= d,
        s.take(d as int) == ancestors(p, (d - 1) as nat).push(p),
    ensures
        keeps_ancestors(s, forest(ts, p, d, i)),
        kept(s, forest(ts, p, d, i)).len() >= d,
        kept(s, forest(ts, p, d, i)).take(d as int) == s.take(d as int),
    decreases ts, ts.len() - i,
{
    if i >= ts.len() {
        assert(forest(ts, p, d, i) =~= Seq::<Entry>::empty());
    } else {
        let q = p.push(i);
        lemma_ancestors_push(p, (d - 1) as nat, i);
        let first = preorder(ts[i as int], q, d);
        lemma_keeps_preorder(ts[i as int], q, d, s);
        let s1 = kept(s, first);
        lemma_keeps_forest(ts, p, d, i + 1, s1);
        let rest = forest(ts, p, d, i + 1);
        let all = forest(ts, p, d, i);
        assert(all == first + rest);
        lemma_kept_concat(s, first, rest);
        lemma_keeps_concat(s, first, rest);
    }
}

/// A caller that keeps an [`Ancestors`] as its documentation says, over the
/// elements a walk hands out ([`Walk::rest`] at the start), finds at each
/// element exactly the paths of its ancestors, root first, when it cuts to
/// the element's depth: never fewer pushed than the depth (the debug
/// assertion of [`Ancestors::at`] never fires).
pub proof fn lemma_ancestors(t: Shape, p: Seq<nat>)
    requires
        shape_wf(t),
    ensures
        keeps_ancestors(Seq::empty(), preorder(t, p, 0)),
{
    assert(Seq::<Seq<nat>>::empty().take(0) =~= ancestors(p, 0));
    lemma_keeps_preorder(t, p, 0, Seq::empty());
}

/// The depths of the nodes among `es` (the entries whose `.2` holds), in
/// order: tokens dropped.
pub open spec fn node_depths(es: Seq<Entry>) -> Seq<nat>
    decreases es.len(),
{
    if es.len() == 0 {
        Seq::empty()
    } else {
        let rest = node_depths(es.drop_last());
        if es.last().2 {
            rest.push(es.last().1)
        } else {
            rest
        }
    }
}

/// Depths that start at `d` (when there are any), never go above it, and
/// rise by at most one from each to the next.
pub open spec fn steps_from(nd: Seq<nat>, d: nat) -> bool {
    &&& nd.len() > 0 ==> nd[0] == d
    &&& forall|j: int| 0 <= j < nd.len() ==> #[trigger] nd[j] >= d
    &&& forall|j: int| 1 <= j < nd.len() ==> #[trigger] nd[j] <= nd[j - 1] + 1
}

/// The node depths of two runs of entries, one after the other.
proof fn lemma_node_depths_concat(a: Seq<Entry>, b: Seq<Entry>)
    ensures
        node_depths(a + b) == node_depths(a) + node_depths(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(node_depths(b) =~= Seq::<nat>::empty());
        assert(node_depths(a) + node_depths(b) =~= node_depths(a));
    } else {
        lemma_node_depths_concat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        if b.last().2 {
            assert(node_depths(a) + node_depths(b.drop_last()).push(b.last().1) =~= (node_depths(a)
                + node_depths(b.drop_last())).push(b.last().1));
        }
    }
}

/// Two runs that start at `d` and stay at or above it, one after the
/// other: so does the whole.
proof fn lemma_steps_concat(a: Seq<nat>, b: Seq<nat>, d: nat)
    requires
        steps_from(a, d),
        steps_from(b, d),
    ensures
        steps_from(a + b, d),
{
    let c = a + b;
    assert forall|j: int| 0 <= j < c.len() implies #[trigger] c[j] >= d by {
        if j < a.len() {
            assert(c[j] == a[j]);
        } else {
            assert(c[j] == b[j - a.len()]);
        }
    }
    assert forall|j: int| 1 <= j < c.len() implies #[trigger] c[j] <= c[j - 1] + 1 by {
        if j < a.len() {
            assert(c[j] == a[j] && c[j - 1] == a[j - 1]);
        } else if j == a.len() {
            assert(c[j] == b[0] && c[j - 1] == a[j - 1]);
            assert(a[j - 1] >= d);
        } else {
            assert(c[j] == b[j - a.len()] && c[j - 1] == b[j - 1 - a.len()]);
        }
    }
    if c.len() > 0 {
        if a.len() > 0 {
            assert(c[0] == a[0]);
        } else {
            assert(c[0] == b[0]);
        }
    }
}

/// The node depths of a subtree at depth `d` start at `d` (a node's own
/// first), never go above it, and rise by at most one at a time.
proof fn lemma_node_depths_tree(t: Shape, p: Seq<nat>, d: nat)
    requires
        shape_wf(t),
    ensures
        steps_from(node_depths(preorder(t, p, d)), d),
        t.node ==> node_depths(preorder(t, p, d)).len() > 0,
    decreases t, 0int,
{
    let head = seq![(p, d, t.node)];
    let rest = forest(t.kids, p, d + 1, 0);
    assert(preorder(t, p, d) == head + rest);
    lemma_node_depths_concat(head, rest);
    assert(head.drop_last() =~= Seq::<Entry>::empty());
    let hd = node_depths(head);
    assert(hd == if t.node {
        seq![d]
    } else {
        Seq::<nat>::empty()
    }) by {
        assert(node_depths(head.drop_last()) =~= Seq::<nat>::empty());
        if t.node {
            assert(Seq::<nat>::empty().push(d) =~= seq![d]);
        }
    }
    let rd = node_depths(rest);
    if t.node {
        lemma_node_depths_forest(t.kids, p, d + 1, 0);
        let c = hd + rd;
        assert(c[0] == d);
        assert forall|j: int| 0 <= j < c.len() implies #[trigger] c[j] >= d by {
            if j > 0 {
                assert(c[j] == rd[j - 1]);
            }
        }
        assert forall|j: int| 1 <= j < c.len() implies #[trigger] c[j] <= c[j - 1] + 1 by {
            assert(c[j] == rd[j - 1]);
            if j > 1 {
                assert(c[j - 1] == rd[j - 2]);
            }
        }
    } else {
        assert(rest =~= Seq::<Entry>::empty());
        assert(rd =~= Seq::<nat>::empty());
        assert(hd + rd =~= Seq::<nat>::empty());
    }
}

/// [`lemma_node_depths_tree`] for the subtrees of the children `ts[i..]`, at
/// depth `d`.
proof fn lemma_node_depths_forest(ts: Seq<Shape>, p: Seq<nat>, d: nat, i: nat)
    requires
        forest_wf(ts, i),
    ensures
        steps_from(node_depths(forest(ts, p, d, i)), d),
    decreases ts, ts.len() - i,
{
    if i >= ts.len() {
        assert(forest(ts, p, d, i) =~= Seq::<Entry>::empty());
        assert(node_depths(forest(ts, p, d, i)) =~= Seq::<nat>::empty());
    } else {
        let first = preorder(ts[i as int], p.push(i), d);
        let rest = forest(ts, p, d, i + 1);
        lemma_node_depths_tree(ts[i as int], p.push(i), d);
        lemma_node_depths_forest(ts, p, d, i + 1);
        lemma_node_depths_concat(first, rest);
        lemma_steps_concat(node_depths(first), node_depths(rest), d);
    }
}

/// A walk of a node hands out its nodes' depths starting at 0, rising by at
/// most one from each node to the next: the tokens in between are leaves,
/// so dropping them keeps it.
pub proof fn lemma_node_depths_preorder(t: Shape, p: Seq<nat>)
    requires
        shape_wf(t),
        t.node,
    ensures
        node_depths(preorder(t, p, 0)).len() > 0,
        node_depths(preorder(t, p, 0))[0] == 0,
        forall|i: int|
            1 <= i < node_depths(preorder(t, p, 0)).len() ==> #[trigger] node_depths(
                preorder(t, p, 0),
            )[i] <= node_depths(preorder(t, p, 0))[i - 1] + 1,
{
    lemma_node_depths_tree(t, p, 0);
}

impl<T> Ancestors<T> {
    /// The nodes it holds, root first.
    pub closed spec fn view(&self) -> Seq<T> {
        self.0@
    }
}

} // verus!

/// Visits every element of `root`, `root` first, in preorder: a node before
/// its children, the children in order, so the tokens come in document
/// order. `root` can be any node of a tree, not only its root: the walk
/// stays below it. `visit` gets each element and its depth, the number of
/// nodes above it (`root` is at 0). A caller that needs the ancestors keeps them
/// in an [`Ancestors`], cut to the depth at each element.
///
/// The order is proved (`Walk::next`, `preorder`): each element once, a
/// node before its children, each at its depth.
pub fn walk_once<L: Language>(
    root: &SyntaxNode<L>,
    mut visit: impl FnMut(SyntaxElement<L>, usize),
) {
    let mut walk = Walk::new(root);
    while let Some((element, depth)) = walk.next() {
        visit(element, depth);
    }
}

impl<T> Default for Ancestors<T> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<T> Ancestors<T> {
    /// The ancestors of an element at `depth`, root first.
    ///
    /// Debug builds panic when fewer than `depth` nodes were pushed: the
    /// caller skipped a node the walk entered.
    pub fn at(&mut self, depth: usize) -> &[T] {
        debug_assert!(
            depth <= self.0.len(),
            "Ancestors::at({depth}) with {} pushed: push every node the walk enters",
            self.0.len()
        );
        self.cut(depth);
        &self.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rowan::{GreenNodeBuilder, SyntaxKind};

    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    enum Lang {}

    impl Language for Lang {
        type Kind = SyntaxKind;
        fn kind_from_raw(raw: SyntaxKind) -> SyntaxKind {
            raw
        }
        fn kind_to_raw(kind: SyntaxKind) -> SyntaxKind {
            kind
        }
    }

    /// A tree with empty nodes, a node of tokens only, nesting and a token
    /// at every level.
    fn tree() -> SyntaxNode<Lang> {
        let mut b = GreenNodeBuilder::new();
        b.start_node(SyntaxKind(1));
        b.token(SyntaxKind(10), "a");
        b.start_node(SyntaxKind(2));
        b.start_node(SyntaxKind(3));
        b.finish_node();
        b.token(SyntaxKind(11), " ");
        b.start_node(SyntaxKind(4));
        b.token(SyntaxKind(12), "b");
        b.token(SyntaxKind(13), "c");
        b.finish_node();
        b.finish_node();
        b.token(SyntaxKind(14), "d");
        b.finish_node();
        SyntaxNode::new_root(b.finish())
    }

    /// The walk meets the elements as rowan's preorder enters them, each at
    /// its depth, with its ancestors.
    #[test]
    fn the_walk_is_rowans_preorder() {
        let root = tree();
        let mut walked = Vec::new();
        let mut ancestors = Ancestors::default();
        walk_once(&root, |element, depth| {
            let above: Vec<SyntaxNode<Lang>> = ancestors.at(depth).to_vec();
            if let NodeOrToken::Node(node) = &element {
                ancestors.push(node.clone());
            }
            walked.push((element, depth, above));
        });
        let mut entered = Vec::new();
        let mut open: Vec<SyntaxNode<Lang>> = Vec::new();
        for event in root.preorder_with_tokens() {
            match event {
                rowan::WalkEvent::Enter(element) => {
                    entered.push((element.clone(), open.len(), open.clone()));
                    if let NodeOrToken::Node(node) = element {
                        open.push(node);
                    }
                }
                rowan::WalkEvent::Leave(NodeOrToken::Node(_)) => {
                    open.pop();
                }
                rowan::WalkEvent::Leave(NodeOrToken::Token(_)) => {}
            }
        }
        assert_eq!(walked, entered);
        assert_eq!(walked.len(), root.descendants_with_tokens().count());
    }

    /// A caller that skips a node it enters is caught in debug builds.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "push every node the walk enters")]
    fn skipping_a_node_is_caught() {
        let mut ancestors: Ancestors<SyntaxNode<Lang>> = Ancestors::default();
        walk_once(&tree(), |_, depth| {
            ancestors.at(depth);
        });
    }
}

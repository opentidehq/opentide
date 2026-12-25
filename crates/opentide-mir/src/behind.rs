//! The events behind a row (specs/mir.md, "Provenance"), shared between the
//! rows that have them.
//!
//! A row of a running `scan` has the events of every row before it behind it,
//! so a list for each would hold half the square of their number. Here the
//! identities stand once, as the leaves of trees that rows share. No tree is
//! higher than [`HIGHEST`], as only trees of the same height are joined: to walk
//! one, or to drop it, takes a stack no deeper than that.

use std::rc::Rc;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

#[cfg(verus_keep_ghost)]
use crate::table::ids_of;

/// The height from which trees are no longer joined: 2^60 identities.
#[verus_verify]
const HIGHEST: u8 = 60;

/// Some identities.
#[verus_verify]
enum Tree {
    /// This one.
    One(String),
    /// Those of both.
    Two(Rc<Tree>, Rc<Tree>),
}

/// The identities of the events behind a row.
#[verus_verify]
pub struct Behind {
    /// Trees and their heights.
    trees: Vec<(u8, Rc<Tree>)>,
    /// How many leaves they have, an identity as often as it was added.
    many: u64,
}

verus! {

/// The identities of a tree.
closed spec fn leaves(of: Tree) -> Set<Text>
    decreases of,
{
    match of {
        Tree::One(id) => Set::empty().insert(id@),
        Tree::Two(a, b) => leaves(*a).union(leaves(*b)),
    }
}

/// Those of one that is shared.
closed spec fn held(of: Rc<Tree>) -> Set<Text> {
    leaves(*of)
}

/// Those of all of some trees.
closed spec fn all_leaves(of: Seq<(u8, Rc<Tree>)>) -> Set<Text>
    decreases of.len(),
{
    if of.len() == 0 {
        Set::empty()
    } else {
        all_leaves(of.drop_last()).union(leaves(*of.last().1))
    }
}

impl Behind {
    /// The identities, to the definition.
    pub closed spec fn ids(self) -> Set<Text> {
        all_leaves(self.trees@)
    }
}

/// An identity is one of theirs where it is one of some tree's.
proof fn lemma_all(of: Seq<(u8, Rc<Tree>)>, x: Text)
    ensures
        all_leaves(of).contains(x) <==> exists|i: int|
            0 <= i < of.len() && leaves(*(#[trigger] of[i]).1).contains(x),
    decreases of.len(),
{
    if of.len() > 0 {
        let front = of.drop_last();
        lemma_all(front, x);
        if all_leaves(front).contains(x) {
            let i = choose|i: int|
                0 <= i < front.len() && leaves(*(#[trigger] front[i]).1).contains(x);
            assert(of[i] == front[i]);
        }
        if exists|i: int| 0 <= i < of.len() && leaves(*(#[trigger] of[i]).1).contains(x) {
            let i = choose|i: int| 0 <= i < of.len() && leaves(*(#[trigger] of[i]).1).contains(x);
            if i < front.len() {
                assert(front[i] == of[i]);
            }
        }
        assert(of[of.len() - 1] == of.last());
    }
}

/// One tree more.
proof fn lemma_pushed(of: Seq<(u8, Rc<Tree>)>, one: (u8, Rc<Tree>))
    ensures
        all_leaves(of.push(one)) == all_leaves(of).union(leaves(*one.1)),
{
    assert(of.push(one).drop_last() =~= of);
}

/// A tree taken out, the last one put in its place.
proof fn lemma_taken(of: Seq<(u8, Rc<Tree>)>, at: int)
    requires
        0 <= at < of.len(),
    ensures
        all_leaves(of) == all_leaves(of.update(at, of.last()).drop_last()).union(
            leaves(*of[at].1),
        ),
{
    let rest = of.update(at, of.last()).drop_last();
    assert forall|x: Text| all_leaves(of).contains(x) == all_leaves(rest).union(
        leaves(*of[at].1),
    ).contains(x) by {
        lemma_all(of, x);
        lemma_all(rest, x);
        if all_leaves(of).contains(x) {
            let i = choose|i: int| 0 <= i < of.len() && leaves(*(#[trigger] of[i]).1).contains(x);
            if i != at {
                let j = if i == of.len() - 1 {
                    at
                } else {
                    i
                };
                assert(rest[j] == of[i]);
            }
        }
        if all_leaves(rest).contains(x) {
            let j = choose|j: int|
                0 <= j < rest.len() && leaves(*(#[trigger] rest[j]).1).contains(x);
            let i = if j == at {
                of.len() - 1
            } else {
                j
            };
            assert(of[i] == rest[j]);
        }
    }
    assert(all_leaves(of) =~= all_leaves(rest).union(leaves(*of[at].1)));
}

/// A tree has an identity.
proof fn lemma_some(of: &Tree) -> (x: Text)
    ensures
        leaves(*of).contains(x),
    decreases *of,
{
    match of {
        Tree::One(id) => id@,
        Tree::Two(a, _) => lemma_some(a),
    }
}

/// Two lists of identities, one after the other.
proof fn lemma_ids_pushed(of: Seq<String>, id: String)
    ensures
        ids_of(of.push(id)) == ids_of(of).insert(id@),
{
    assert(of.push(id).drop_last() =~= of);
}

} // verus!

/// Writes the identities of a tree after others.
#[verus_spec(
    ensures
        ids_of(final(out)@) == ids_of(old(out)@).union(leaves(*of)),
    decreases *of,
)]
fn write(of: &Tree, out: &mut Vec<String>) {
    match of {
        Tree::One(id) => {
            proof! { lemma_ids_pushed(out@, *id); }
            out.push(id.clone());
            proof! {
                assert(ids_of(out@) =~= ids_of(old(out)@).union(leaves(*of)));
            }
        }
        Tree::Two(a, b) => {
            write(a, out);
            write(b, out);
            proof! {
                assert(ids_of(out@) =~= ids_of(old(out)@).union(leaves(*of)));
            }
        }
    }
}

/// Whether a tree has this identity.
#[verus_spec(r =>
    ensures
        r == leaves(*of).contains(id@),
    decreases *of,
)]
fn is_leaf(of: &Tree, id: &str) -> bool {
    match of {
        Tree::One(one) => one.as_str() == id,
        Tree::Two(a, b) => is_leaf(a, id) || is_leaf(b, id),
    }
}

/// Whether all identities of a tree are among others.
#[verus_spec(r =>
    ensures
        r == leaves(*of).subset_of(all.ids()),
    decreases *of,
)]
fn are_leaves(of: &Tree, all: &Behind) -> bool {
    match of {
        Tree::One(one) => all.has(one.as_str()),
        Tree::Two(a, b) => are_leaves(a, all) && are_leaves(b, all),
    }
}

#[verus_verify]
impl Behind {
    /// No event.
    #[verus_spec(r =>
        ensures
            r.ids() == Set::<Text>::empty(),
    )]
    pub(crate) fn none() -> Self {
        Self {
            trees: Vec::new(),
            many: 0,
        }
    }

    /// The event with this identity.
    #[verus_spec(r =>
        ensures
            r.ids() == Set::<Text>::empty().insert(id@),
    )]
    #[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
    pub(crate) fn one(id: &String) -> Self {
        let mut trees = Vec::new();
        proof_decl! { let ghost was = trees@; }
        trees.push((0, Rc::new(Tree::One(id.clone()))));
        proof! {
            lemma_pushed(was, trees@[0]);
            assert(all_leaves(trees@) =~= Set::<Text>::empty().insert(id@));
        }
        Self { trees, many: 1 }
    }

    /// The same events.
    #[verus_spec(r =>
        ensures
            r.ids() == self.ids(),
    )]
    pub(crate) fn again(&self) -> Self {
        let mut trees: Vec<(u8, Rc<Tree>)> = Vec::with_capacity(self.trees.len());
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.trees@.len(),
                trees@ == self.trees@.take(i as int),
            decreases self.trees@.len() - i,
        ))]
        while i < self.trees.len() {
            let (height, tree) = &self.trees[i];
            trees.push((*height, Rc::clone(tree)));
            proof! { assert(trees@ =~= self.trees@.take(i + 1)); }
            i += 1;
        }
        proof! { assert(self.trees@.take(i as int) =~= self.trees@); }
        Self {
            trees,
            many: self.many,
        }
    }

    /// One tree more, joined with one of its height while there is one.
    #[verus_spec(
        ensures
            final(self).ids() == old(self).ids().union(leaves(*tree)),
    )]
    fn put(&mut self, height: u8, tree: Rc<Tree>) {
        let mut height = height;
        let mut tree = tree;
        let mut i: usize = 0;
        proof_decl! { let ghost all = self.ids().union(held(tree)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.trees@.len(),
                all == self.ids().union(leaves(*tree)),
            decreases self.trees@.len(), self.trees@.len() - i,
        ))]
        while i < self.trees.len() {
            if height < HIGHEST && self.trees[i].0 == height {
                proof! { lemma_taken(self.trees@, i as int); }
                proof_decl! {
                    let ghost was = self.ids();
                    let ghost mine = held(tree);
                }
                let (_, other) = self.trees.swap_remove(i);
                proof_decl! { let ghost theirs = held(other); }
                tree = Rc::new(Tree::Two(other, tree));
                proof! {
                    assert(was == self.ids().union(theirs));
                    assert(leaves(*tree) == theirs.union(mine));
                    assert(all =~= self.ids().union(leaves(*tree)));
                }
                height += 1;
                i = 0;
            } else {
                i += 1;
            }
        }
        proof! { lemma_pushed(self.trees@, (height, tree)); }
        self.trees.push((height, tree));
    }

    /// Adds the events of another.
    #[verus_spec(
        ensures
            final(self).ids() == old(self).ids().union(more.ids()),
    )]
    pub(crate) fn add(&mut self, more: &Self) {
        let mut i: usize = 0;
        proof! {
            assert(more.trees@.take(0) =~= Seq::empty());
            assert(self.ids() =~= self.ids().union(all_leaves(more.trees@.take(0))));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= more.trees@.len(),
                self.ids() == old(self).ids().union(all_leaves(more.trees@.take(i as int))),
            decreases more.trees@.len() - i,
        ))]
        while i < more.trees.len() {
            let (height, tree) = &more.trees[i];
            self.put(*height, Rc::clone(tree));
            proof! {
                lemma_pushed(more.trees@.take(i as int), more.trees@[i as int]);
                assert(more.trees@.take(i as int).push(more.trees@[i as int])
                    =~= more.trees@.take(i + 1));
                assert(self.ids() =~= old(self).ids().union(
                    all_leaves(more.trees@.take(i + 1)),
                ));
            }
            i += 1;
        }
        proof! { assert(more.trees@.take(i as int) =~= more.trees@); }
        self.many = self.many.saturating_add(more.many);
    }

    /// Whether there is none.
    #[verus_spec(r =>
        ensures
            r == (self.ids() == Set::<Text>::empty()),
    )]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        proof! {
            if self.trees@.len() > 0 {
                let x = lemma_some(&self.trees@[0].1);
                lemma_all(self.trees@, x);
            }
        }
        self.trees.is_empty()
    }

    /// How many identities [`Behind::names`] writes at most.
    #[verus_spec]
    pub(crate) fn many(&self) -> u64 {
        self.many
    }

    /// How many trees hold them, which is what a copy of this takes.
    #[verus_spec]
    pub(crate) fn trees(&self) -> usize {
        self.trees.len()
    }

    /// Whether the event with this identity is one of them.
    #[verus_spec(r =>
        ensures
            r == self.ids().contains(id@),
    )]
    #[must_use]
    pub fn has(&self, id: &str) -> bool {
        let mut i: usize = 0;
        proof! { lemma_all(self.trees@, id@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.trees@.len(),
                forall|k: int| 0 <= k < i ==> !leaves(*(#[trigger] self.trees@[k]).1).contains(id@),
            decreases self.trees@.len() - i,
        ))]
        while i < self.trees.len() {
            if is_leaf(&self.trees[i].1, id) {
                proof! { lemma_all(self.trees@, id@); }
                return true;
            }
            i += 1;
        }
        proof! { lemma_all(self.trees@, id@); }
        false
    }

    /// Whether all are among those of another.
    #[verus_spec(r =>
        ensures
            r == self.ids().subset_of(all.ids()),
    )]
    fn among(&self, all: &Self) -> bool {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.trees@.len(),
                forall|k: int| 0 <= k < i ==> leaves(*(#[trigger] self.trees@[k]).1).subset_of(
                    all.ids()),
            decreases self.trees@.len() - i,
        ))]
        while i < self.trees.len() {
            if !are_leaves(&self.trees[i].1, all) {
                proof! {
                    let one = held(self.trees@[i as int].1);
                    let x = choose|x: Text| one.contains(x) && !all.ids().contains(x);
                    lemma_all(self.trees@, x);
                }
                return false;
            }
            i += 1;
        }
        proof! {
            assert forall|x: Text| self.ids().contains(x) implies all.ids().contains(x) by {
                lemma_all(self.trees@, x);
            }
        }
        true
    }

    /// Whether both are the same events.
    #[verus_spec(r =>
        ensures
            r == (self.ids() == other.ids()),
    )]
    pub(crate) fn is_same(&self, other: &Self) -> bool {
        let r = self.among(other) && other.among(self);
        proof! {
            if r {
                assert(self.ids() =~= other.ids());
            }
        }
        r
    }

    /// The identities in a list, in no order, some perhaps more than once.
    #[verus_spec(r =>
        ensures
            ids_of(r@) == self.ids(),
    )]
    #[must_use]
    pub fn names(&self) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        let mut i: usize = 0;
        proof! { assert(self.trees@.take(0) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.trees@.len(),
                ids_of(out@) == all_leaves(self.trees@.take(i as int)),
            decreases self.trees@.len() - i,
        ))]
        while i < self.trees.len() {
            write(&self.trees[i].1, &mut out);
            proof! {
                lemma_pushed(self.trees@.take(i as int), self.trees@[i as int]);
                assert(self.trees@.take(i as int).push(self.trees@[i as int])
                    =~= self.trees@.take(i + 1));
            }
            i += 1;
        }
        proof! { assert(self.trees@.take(i as int) =~= self.trees@); }
        out
    }
}

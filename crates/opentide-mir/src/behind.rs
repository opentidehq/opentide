//! The events behind a row (specs/mir.md, "Provenance"), shared between the
//! rows that have them.
//!
//! A row of a running `scan` has the events of every row before it behind it,
//! so a list for each would hold half the square of their number. Here a set of
//! identities is a tree that rows share parts of. Each fork parts them by one
//! bit of their digests, which gives three things: an identity stands in a tree
//! once, however often it was added; it is found by going down one way; and two
//! sets are compared by going down both at once.
//!
//! A tree is as high as the longest beginning that two digests share, so some 20
//! forks for a million events. Past 64 bits no fork parts anything, which takes
//! two identities of the same 64 bits.

use std::sync::Arc;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

use crate::budget::Budget;
use crate::digest::place;
#[cfg(verus_keep_ghost)]
use crate::digest::place_of;
use crate::given::Ended;
#[cfg(verus_keep_ghost)]
use crate::given::Lacks;
#[cfg(verus_keep_ghost)]
use crate::table::ids_of;

/// How many bits part identities.
#[verus_verify]
const BITS: u32 = 64;

/// The bytes a fork takes.
#[verus_verify]
const FORK: u64 = 64;

/// An identity.
#[verus_verify]
struct Leaf {
    /// Its place.
    at: u64,
    /// Itself.
    id: String,
}

/// Two sets.
#[verus_verify]
struct Fork {
    /// How many identities both have.
    many: u64,
    /// Those whose bit is not set.
    low: Tree,
    /// Those whose bit is.
    high: Tree,
}

/// Some identities.
#[verus_verify]
enum Tree {
    /// None.
    None,
    /// This one.
    One(Arc<Leaf>),
    /// Those of both.
    Two(Arc<Fork>),
}

/// The identities of the events behind a row.
#[verus_verify]
pub struct Behind {
    /// They.
    tree: Tree,
}

verus! {

/// The identities of a tree.
closed spec fn leaves(of: Tree) -> Set<Text>
    decreases of,
{
    match of {
        Tree::None => Set::empty(),
        Tree::One(one) => Set::empty().insert(one.id@),
        Tree::Two(both) => leaves(both.low).union(leaves(both.high)),
    }
}

/// Whether the bit of an identity's digest is set.
closed spec fn is_high(id: Text, bit: u32) -> bool {
    (place_of(id) >> (bit as u64)) & 1 == 1
}

/// The bit of the next fork.
closed spec fn next(bit: u32) -> u32 {
    if bit < BITS {
        (bit + 1) as u32
    } else {
        BITS
    }
}

/// Whether two sets are parted by a bit.
closed spec fn parted(low: Set<Text>, high: Set<Text>, bit: u32) -> bool {
    &&& forall|x: Text| #[trigger] low.contains(x) ==> !is_high(x, bit)
    &&& forall|x: Text| #[trigger] high.contains(x) ==> is_high(x, bit)
}

/// Whether each fork from this bit on parts its identities.
closed spec fn sound(of: Tree, bit: u32) -> bool
    decreases of,
{
    match of {
        Tree::None => true,
        Tree::One(one) => one.at == place_of(one.id@),
        Tree::Two(both) => {
            &&& sound(both.low, next(bit))
            &&& sound(both.high, next(bit))
            &&& bit < BITS ==> parted(leaves(both.low), leaves(both.high), bit)
        },
    }
}

impl Behind {
    /// Its forks part what they say.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        sound(self.tree, 0)
    }

    /// The identities, to the definition.
    pub closed spec fn ids(self) -> Set<Text> {
        leaves(self.tree)
    }
}

/// A set is inside another where each part of it is.
proof fn lemma_inside(low: &Tree, high: &Tree, all_low: &Tree, all_high: &Tree, bit: u32)
    requires
        parted(leaves(*low), leaves(*high), bit),
        parted(leaves(*all_low), leaves(*all_high), bit),
    ensures
        leaves(*low).union(leaves(*high)).subset_of(leaves(*all_low).union(leaves(*all_high))) == (
        leaves(*low).subset_of(leaves(*all_low)) && leaves(*high).subset_of(leaves(*all_high))),
{
    let (low, high) = (leaves(*low), leaves(*high));
    let (all_low, all_high) = (leaves(*all_low), leaves(*all_high));
    let (a, b) = (low.union(high), all_low.union(all_high));
    if a.subset_of(b) {
        assert forall|x: Text| low.contains(x) implies all_low.contains(x) by {
            assert(a.contains(x));
            assert(b.contains(x));
        }
        assert forall|x: Text| high.contains(x) implies all_high.contains(x) by {
            assert(a.contains(x));
            assert(b.contains(x));
        }
    }
}

/// The same, where the other is not parted.
proof fn lemma_both_inside(low: &Tree, high: &Tree, all: &Tree)
    ensures
        leaves(*low).union(leaves(*high)).subset_of(leaves(*all)) == (leaves(*low).subset_of(
            leaves(*all),
        ) && leaves(*high).subset_of(leaves(*all))),
{
    let (low, high, all) = (leaves(*low), leaves(*high), leaves(*all));
    let a = low.union(high);
    if a.subset_of(all) {
        assert forall|x: Text| low.contains(x) implies all.contains(x) by {
            assert(a.contains(x));
        }
        assert forall|x: Text| high.contains(x) implies all.contains(x) by {
            assert(a.contains(x));
        }
    }
}

/// The identities of some trees.
closed spec fn all_leaves(of: Seq<Tree>) -> Set<Text>
    decreases of.len(),
{
    if of.len() == 0 {
        Set::empty()
    } else {
        all_leaves(of.drop_last()).union(leaves(of.last()))
    }
}

/// Whether each of them is sound.
closed spec fn all_sound(of: Seq<Tree>, bit: u32) -> bool {
    forall|i: int| 0 <= i < of.len() ==> sound(#[trigger] of[i], bit)
}

/// One tree more.
proof fn lemma_leaves_pushed(of: Seq<Tree>, one: &Tree)
    ensures
        all_leaves(of.push(*one)) == all_leaves(of).union(leaves(*one)),
{
    assert(of.push(*one).drop_last() =~= of);
}

impl Union {
    /// Each tree parts what it says.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        all_sound(self.trees@, 0)
    }

    /// The identities, to the definition.
    pub(crate) closed spec fn ids(self) -> Set<Text> {
        all_leaves(self.trees@)
    }
}

/// One identity more in a list.
proof fn lemma_ids_pushed(of: Seq<String>, id: Text)
    ensures
        forall|one: String| one@ == id ==> ids_of(#[trigger] of.push(one)) == ids_of(of).insert(id),
{
    assert forall|one: String| one@ == id implies ids_of(#[trigger] of.push(one)) == ids_of(
        of,
    ).insert(id) by {
        assert(of.push(one).drop_last() =~= of);
    }
}

} // verus!

/// The events of many rows, before they are brought together.
#[verus_verify]
pub(crate) struct Union {
    /// Those of each.
    trees: Vec<Tree>,
}

/// The same tree.
#[verus_spec(r =>
    ensures
        r == *of,
)]
fn same(of: &Tree) -> Tree {
    match of {
        Tree::None => Tree::None,
        Tree::One(one) => Tree::One(Arc::clone(one)),
        Tree::Two(both) => Tree::Two(Arc::clone(both)),
    }
}

/// How many identities a tree has.
#[verus_spec]
fn count(of: &Tree) -> u64 {
    match of {
        Tree::None => 0,
        Tree::One(_) => 1,
        Tree::Two(both) => both.many,
    }
}

/// A fork with these behind it. `made` counts it.
#[verus_spec(r =>
    ensures
        r matches Tree::Two(both) && both.low == low && both.high == high,
)]
fn fork(low: Tree, high: Tree, made: &mut u64) -> Tree {
    *made = made.saturating_add(1);
    Tree::Two(Arc::new(Fork {
        many: count(&low).saturating_add(count(&high)),
        low,
        high,
    }))
}

/// Holds the forks that were made, and takes the steps of making them. Each is
/// shared by all that is made of it, so they are counted here and once.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget),
)]
fn hold_forks(budget: &Budget, made: u64) -> Result<(), Ended> {
    budget.spend(made / 4)?;
    budget.hold_to_the_end(made.saturating_mul(FORK))
}

/// How many identities those of the trees have that have more than one.
#[verus_spec]
fn several(of: &Vec<Tree>) -> u64 {
    let mut sum: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if let Tree::Two(both) = &of[i] {
            sum = sum.saturating_add(both.many);
        }
        i += 1;
    }
    sum
}

/// Whether a bit is set.
#[verus_spec(r =>
    requires
        bit < BITS,
    ensures
        r == ((at >> (bit as u64)) & 1 == 1),
)]
fn is_set(at: u64, bit: u32) -> bool {
    (at >> u64::from(bit)) & 1 == 1
}

/// Whether a tree has an identity.
#[verus_spec(r =>
    requires
        sound(*of, bit),
        bit <= BITS,
        at == place_of(id@),
    ensures
        r == leaves(*of).contains(id@),
    decreases *of,
)]
fn holds(of: &Tree, at: u64, id: &str, bit: u32) -> bool {
    match of {
        Tree::None => false,
        Tree::One(one) => one.at == at && one.id.as_str() == id,
        Tree::Two(both) => {
            if bit >= BITS {
                holds(&both.low, at, id, bit) || holds(&both.high, at, id, bit)
            } else if is_set(at, bit) {
                holds(&both.high, at, id, bit + 1)
            } else {
                holds(&both.low, at, id, bit + 1)
            }
        }
    }
}

/// Whether a tree's identities are all another's.
#[verus_spec(r =>
    requires
        sound(*of, bit),
        sound(*all, bit),
        bit <= BITS,
    ensures
        r == leaves(*of).subset_of(leaves(*all)),
    decreases *of,
)]
fn inside(of: &Tree, all: &Tree, bit: u32) -> bool {
    match of {
        Tree::None => true,
        Tree::One(one) => {
            proof! {
                let x = one.id@;
                assert(leaves(*of).contains(x));
                assert(leaves(*all).contains(x) ==> leaves(*of).subset_of(leaves(*all)));
            }
            holds(all, one.at, one.id.as_str(), bit)
        }
        Tree::Two(both) => {
            proof! {
                lemma_both_inside(&both.low, &both.high, all);
            }
            if bit >= BITS {
                return inside(&both.low, all, bit) && inside(&both.high, all, bit);
            }
            if let Tree::Two(other) = all {
                proof! {
                    lemma_inside(&both.low, &both.high, &other.low, &other.high, bit);
                }
                return inside(&both.low, &other.low, bit + 1)
                    && inside(&both.high, &other.high, bit + 1);
            }
            inside(&both.low, all, bit + 1) && inside(&both.high, all, bit + 1)
        }
    }
}

/// A tree parted by a bit.
#[verus_spec(r =>
    requires
        sound(*of, bit),
        bit < BITS,
    ensures
        sound(r.0, (bit + 1) as u32),
        sound(r.1, (bit + 1) as u32),
        parted(leaves(r.0), leaves(r.1), bit),
        leaves(*of) == leaves(r.0).union(leaves(r.1)),
)]
fn halves(of: &Tree, bit: u32) -> (Tree, Tree) {
    match of {
        Tree::None => {
            proof! { assert(leaves(*of) =~= leaves(Tree::None).union(leaves(Tree::None))); }
            (Tree::None, Tree::None)
        }
        Tree::One(one) => {
            proof! {
                assert(leaves(*of) =~= leaves(*of).union(leaves(Tree::None)));
                assert(leaves(*of) =~= leaves(Tree::None).union(leaves(*of)));
            }
            if is_set(one.at, bit) {
                (Tree::None, same(of))
            } else {
                (same(of), Tree::None)
            }
        }
        Tree::Two(both) => (same(&both.low), same(&both.high)),
    }
}

/// The identities of both trees. `made` counts the forks that takes.
#[verus_spec(r =>
    requires
        sound(*a, bit),
        sound(*b, bit),
        bit <= BITS,
    ensures
        sound(r, bit),
        leaves(r) == leaves(*a).union(leaves(*b)),
    decreases BITS - bit,
)]
fn joined(a: &Tree, b: &Tree, bit: u32, made: &mut u64) -> Tree {
    proof! {
        assert(Set::<Text>::empty().union(leaves(*b)) =~= leaves(*b));
        assert(leaves(*a).union(Set::<Text>::empty()) =~= leaves(*a));
    }
    if let Tree::None = a {
        return same(b);
    }
    if let Tree::None = b {
        return same(a);
    }
    if let (Tree::One(one), Tree::One(other)) = (a, b) {
        if one.at == other.at && one.id.as_str() == other.id.as_str() {
            proof! { assert(leaves(*a).union(leaves(*b)) =~= leaves(*a)); }
            return same(a);
        }
    }
    let (low, high) = if bit >= BITS {
        if inside(b, a, bit) {
            proof! { assert(leaves(*a).union(leaves(*b)) =~= leaves(*a)); }
            return same(a);
        }
        (same(a), same(b))
    } else {
        let (a_low, a_high) = halves(a, bit);
        let (b_low, b_high) = halves(b, bit);
        let low = joined(&a_low, &b_low, bit + 1, made);
        let high = joined(&a_high, &b_high, bit + 1, made);
        proof! {
            assert(leaves(*a).union(leaves(*b)) =~= leaves(low).union(leaves(high)));
        }
        (low, high)
    };
    fork(low, high, made)
}

/// The identities of all these trees. Each fork is made once, which adding one
/// tree after the other does not do.
#[verus_spec(r =>
    requires
        all_sound(of@, bit),
        bit <= BITS,
    ensures
        sound(r, bit),
        leaves(r) == all_leaves(of@),
    decreases BITS - bit,
)]
fn gathered(of: Vec<Tree>, bit: u32, made: &mut u64) -> Tree {
    if of.is_empty() {
        return Tree::None;
    }
    if bit >= BITS || of.len() <= 4 {
        return in_turn(&of, bit, made);
    }
    if are_one(&of) {
        return same(&of[0]);
    }
    let mut lows: Vec<Tree> = Vec::with_capacity(of.len());
    let mut highs: Vec<Tree> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    proof! { assert(all_leaves(of@.take(0)) =~= Set::<Text>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            bit < BITS,
            all_sound(of@, bit),
            all_sound(lows@, (bit + 1) as u32),
            all_sound(highs@, (bit + 1) as u32),
            parted(all_leaves(lows@), all_leaves(highs@), bit),
            all_leaves(of@.take(i as int)) == all_leaves(lows@).union(all_leaves(highs@)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof_decl! {
            let ghost (was_low, was_high) = (lows@, highs@);
        }
        let (low, high) = halves(&of[i], bit);
        proof! {
            assert(of@.take(i + 1).drop_last() =~= of@.take(i as int));
            lemma_leaves_pushed(lows@, &low);
            lemma_leaves_pushed(highs@, &high);
        }
        if !matches!(low, Tree::None) {
            lows.push(low);
        }
        if !matches!(high, Tree::None) {
            highs.push(high);
        }
        proof! {
            assert(all_leaves(of@.take(i + 1)) =~= all_leaves(lows@).union(all_leaves(highs@)));
        }
        i += 1;
    }
    proof! { assert(of@.take(i as int) =~= of@); }
    let low = gathered(lows, bit + 1, made);
    let high = gathered(highs, bit + 1, made);
    fork(low, high, made)
}

/// The same, one after the other.
#[verus_spec(r =>
    requires
        all_sound(of@, bit),
        bit <= BITS,
    ensures
        sound(r, bit),
        leaves(r) == all_leaves(of@),
)]
fn in_turn(of: &Vec<Tree>, bit: u32, made: &mut u64) -> Tree {
    let mut out = Tree::None;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            bit <= BITS,
            all_sound(of@, bit),
            sound(out, bit),
            leaves(out) == all_leaves(of@.take(i as int)),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { assert(of@.take(i + 1).drop_last() =~= of@.take(i as int)); }
        out = joined(&out, &of[i], bit, made);
        i += 1;
    }
    proof! { assert(of@.take(i as int) =~= of@); }
    out
}

/// Whether all of these are one identity.
#[verus_spec(r =>
    requires
        of@.len() > 0,
    ensures
        r ==> all_leaves(of@) == leaves(of@[0]),
)]
fn are_one(of: &Vec<Tree>) -> bool {
    let Tree::One(first) = &of[0] else {
        return false;
    };
    let mut i: usize = 1;
    proof! {
        assert(of@.take(1).drop_last() =~= Seq::empty());
        assert(all_leaves(of@.take(1)) =~= leaves(of@[0])) by {
            reveal_with_fuel(all_leaves, 2);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= of@.len(),
            of@[0] == Tree::One(*first),
            all_leaves(of@.take(i as int)) == leaves(of@[0]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        match &of[i] {
            Tree::One(one) if one.at == first.at && one.id.as_str() == first.id.as_str() => {}
            _ => return false,
        }
        proof! {
            assert(of@.take(i + 1).drop_last() =~= of@.take(i as int));
            assert(all_leaves(of@.take(i + 1)) =~= leaves(of@[0]));
        }
        i += 1;
    }
    proof! { assert(of@.take(i as int) =~= of@); }
    true
}

/// Writes the identities of a tree after others.
#[verus_spec(
    ensures
        ids_of(final(out)@) == ids_of(old(out)@).union(leaves(*of)),
    decreases *of,
)]
fn write(of: &Tree, out: &mut Vec<String>) {
    match of {
        Tree::None => {}
        Tree::One(one) => {
            proof! { lemma_ids_pushed(out@, one.id@); }
            out.push(one.id.clone());
        }
        Tree::Two(both) => {
            write(&both.low, out);
            write(&both.high, out);
        }
    }
    proof! { assert(ids_of(out@) =~= ids_of(old(out)@).union(leaves(*of))); }
}

/// Whether a tree has no identity.
#[verus_spec(r =>
    ensures
        r == (leaves(*of) == Set::<Text>::empty()),
    decreases *of,
)]
fn is_none(of: &Tree) -> bool {
    match of {
        Tree::None => true,
        Tree::One(_) => {
            proof! { assert(*of matches Tree::One(one) && leaves(*of).contains(one.id@)); }
            false
        }
        Tree::Two(both) => {
            let r = is_none(&both.low) && is_none(&both.high);
            proof! {
                let none = Set::<Text>::empty();
                if r {
                    assert(leaves(*of) =~= none);
                } else if leaves(*of) == none {
                    assert forall|x: Text| !leaves(both.low).contains(x) && !leaves(both.high).contains(x) by {
                        assert(!leaves(*of).contains(x));
                    }
                    assert(leaves(both.low) =~= none);
                    assert(leaves(both.high) =~= none);
                }
            }
            r
        }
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
        Self { tree: Tree::None }
    }

    /// The event with this identity.
    #[verus_spec(r =>
        ensures
            r.ids() == Set::<Text>::empty().insert(id@),
    )]
    pub(crate) fn one(id: &String) -> Self {
        let tree = Tree::One(Arc::new(Leaf {
            at: place(id.as_str()),
            id: id.clone(),
        }));
        Self { tree }
    }

    /// The same events.
    #[verus_spec(r =>
        ensures
            r.ids() == self.ids(),
    )]
    pub(crate) fn again(&self) -> Self {
        proof! { use_type_invariant(self); }
        Self {
            tree: same(&self.tree),
        }
    }

    /// The events of both. The larger set is shared, so it takes the steps of
    /// going through the smaller, and the bytes of the forks it makes.
    #[verus_spec(r =>
        ensures
            match r {
                Ok(r) => r.ids() == self.ids().union(more.ids()),
                Err(why) => why == Ended::Lacks(Lacks::Budget),
            },
    )]
    pub(crate) fn with(&self, more: &Self, budget: &Budget) -> Result<Self, Ended> {
        proof! {
            use_type_invariant(self);
            use_type_invariant(more);
        }
        let (own, others) = (self.many(), more.many());
        budget.spend(if own < others { own } else { others } / 8)?;
        let mut made: u64 = 0;
        let tree = match (&self.tree, &more.tree) {
            (Tree::One(one), all) if holds(all, one.at, one.id.as_str(), 0) => {
                proof! { assert(self.ids().union(more.ids()) =~= more.ids()); }
                same(all)
            }
            (all, Tree::One(one)) if holds(all, one.at, one.id.as_str(), 0) => {
                proof! { assert(self.ids().union(more.ids()) =~= self.ids()); }
                same(all)
            }
            (a, b) => joined(a, b, 0, &mut made),
        };
        hold_forks(budget, made)?;
        Ok(Self { tree })
    }

    /// The identity, where there is one alone and the tree holds it as one.
    #[verus_spec(r =>
        ensures
            r matches Some(id) ==> self.ids() == Set::<Text>::empty().insert(id@),
    )]
    pub(crate) fn only(&self) -> Option<&String> {
        match &self.tree {
            Tree::One(one) => Some(&one.id),
            _ => None,
        }
    }

    /// Whether there is none.
    #[verus_spec(r =>
        ensures
            r == (self.ids() == Set::<Text>::empty()),
    )]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        is_none(&self.tree)
    }

    /// How many there are.
    #[verus_spec]
    #[must_use]
    pub fn many(&self) -> u64 {
        count(&self.tree)
    }

    /// Whether the event with this identity is one of them.
    #[verus_spec(r =>
        ensures
            r == self.ids().contains(id@),
    )]
    #[must_use]
    pub fn has(&self, id: &str) -> bool {
        proof! { use_type_invariant(self); }
        if let Tree::One(one) = &self.tree {
            return one.id.as_str() == id;
        }
        holds(&self.tree, place(id), id, 0)
    }

    /// Whether the events of another are all among them.
    #[verus_spec(r =>
        ensures
            r == more.ids().subset_of(self.ids()),
    )]
    pub(crate) fn has_all(&self, more: &Self) -> bool {
        proof! {
            use_type_invariant(self);
            use_type_invariant(more);
        }
        inside(&more.tree, &self.tree, 0)
    }

    /// Whether both are the same events.
    #[verus_spec(r =>
        ensures
            r == (self.ids() == other.ids()),
    )]
    pub(crate) fn is_same(&self, other: &Self) -> bool {
        proof! {
            use_type_invariant(self);
            use_type_invariant(other);
        }
        let r = inside(&self.tree, &other.tree, 0) && inside(&other.tree, &self.tree, 0);
        proof! {
            if r {
                assert(self.ids() =~= other.ids());
            }
        }
        r
    }

    /// The identities in a list, each once, in no order.
    #[verus_spec(r =>
        ensures
            ids_of(r@) == self.ids(),
    )]
    #[must_use]
    pub fn names(&self) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        write(&self.tree, &mut out);
        proof! { assert(ids_of(out@) =~= self.ids()); }
        out
    }
}

#[verus_verify]
impl Union {
    /// No events.
    #[verus_spec(r =>
        ensures
            r.ids() == Set::<Text>::empty(),
    )]
    pub(crate) fn none() -> Self {
        Self { trees: Vec::new() }
    }

    /// These events and some more.
    #[verus_spec(r =>
        ensures
            r.ids() == self.ids().union(more.ids()),
    )]
    pub(crate) fn and(self, more: &Behind) -> Self {
        proof! {
            use_type_invariant(&self);
            use_type_invariant(more);
            lemma_leaves_pushed(self.trees@, &more.tree);
        }
        let Self { mut trees } = self;
        trees.push(same(&more.tree));
        Self { trees }
    }

    /// All of them. It takes the steps of going through each set, and the bytes
    /// of the forks it makes.
    #[verus_spec(r =>
        ensures
            match r {
                Ok(r) => r.ids() == self.ids(),
                Err(why) => why == Ended::Lacks(Lacks::Budget),
            },
    )]
    pub(crate) fn all(self, budget: &Budget) -> Result<Behind, Ended> {
        proof! { use_type_invariant(&self); }
        let Self { trees } = self;
        if trees.len() > 1 {
            budget.spend((trees.len() as u64 / 2).saturating_add(several(&trees) / 8))?;
        }
        let mut made: u64 = 0;
        let tree = gathered(trees, 0, &mut made);
        hold_forks(budget, made)?;
        Ok(Behind { tree })
    }
}

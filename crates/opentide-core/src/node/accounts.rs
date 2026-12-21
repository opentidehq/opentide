//! The loader's accounting of saphyr's events (#2611): how deeply collections
//! nest, which anchors an alias may name, and how many nodes the document
//! expands to, with every alias counted in full. Verified over any sequence
//! of events; the one thing taken from saphyr is that it gives each anchor it
//! defines a new id, a `requires` of `open` and `scalar`.

use std::collections::HashMap;

use vstd::prelude::*;

use super::{EXPANSION_FACTOR, MAX_DEPTH, MAX_EXPANDED_NODES, Mark};

/// `a + b`, or `u64::MAX` past it.
#[verus_spec(r => ensures r == saturated(a, b))]
fn add(a: u64, b: u64) -> u64 {
    if a > u64::MAX - b { u64::MAX } else { a + b }
}

/// The finished anchored nodes, by saphyr's anchor id: the node and its
/// expanded size. Trusted adapter: `HashMap` (std) behaves as a map.
#[verus_verify(external_body)]
pub(crate) struct Anchors(HashMap<usize, (u32, u64)>);

#[verus_verify]
impl Anchors {
    /// No anchor. Trusted adapter: `HashMap::new`.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r@ == Map::<usize, (u32, u64)>::empty())]
    fn new() -> Self {
        Self(HashMap::new())
    }

    /// The entry of `id`. Trusted adapter: `HashMap::get`.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r == (if self@.contains_key(id) {
                Some(self@[id])
            } else {
                None
            }),
    )]
    fn get(&self, id: usize) -> Option<(u32, u64)> {
        self.0.get(&id).copied()
    }

    /// `id`'s entry becomes `entry`. Trusted adapter: `HashMap::insert`.
    #[verus_verify(external_body)]
    #[verus_spec(ensures final(self)@ == old(self)@.insert(id, entry))]
    fn insert(&mut self, id: usize, entry: (u32, u64)) {
        self.0.insert(id, entry);
    }
}

/// A collection open: its anchor (0 for none) and the caller's frame.
#[verus_verify]
struct Open<F> {
    anchor: usize,
    frame: F,
}

/// A collection closed and not yet finished: its anchor and its expanded
/// size. Only `Accounts::close` makes one, and `Accounts::finish` takes it.
#[verus_verify]
pub(crate) struct Closing {
    anchor: usize,
    size: u64,
}

/// The accounting of a document's events.
#[verus_verify]
pub(crate) struct Accounts<F> {
    /// The collections open, outermost first.
    frames: Vec<Open<F>>,
    /// The expanded size of each open collection's children so far.
    sizes: Vec<u64>,
    anchors: Anchors,
    /// The expanded size of the root.
    root_size: u64,
    /// The nodes the text writes, an alias counted once.
    written: u64,
    /// The first alias of the largest expanded size, and where it is.
    heaviest: Option<(u64, Mark)>,
    /// Every anchor id the events defined.
    #[cfg(verus_keep_ghost_body)]
    used: Ghost<Set<usize>>,
    /// How many collections were opened.
    #[cfg(verus_keep_ghost_body)]
    opened: Ghost<nat>,
    /// The serial of each open collection (its rank among those opened).
    #[cfg(verus_keep_ghost_body)]
    serials: Ghost<Seq<nat>>,
    /// The serials of the collections closed.
    #[cfg(verus_keep_ghost_body)]
    closed: Ghost<Set<nat>>,
    /// The expanded size of each open collection's children, one by one.
    #[cfg(verus_keep_ghost_body)]
    kids: Ghost<Seq<Seq<u64>>>,
    /// Each alias's expanded size and position, in order.
    #[cfg(verus_keep_ghost_body)]
    aliases: Ghost<Seq<(u64, Mark)>>,
}

#[verus_verify]
impl<F> Accounts<F> {
    /// No event yet.
    #[verus_spec(r =>
        ensures
            r.wf(),
            r.depth() == 0,
            r.opened() == 0,
            r.used() == Set::<usize>::empty(),
            r.anchors() == Map::<usize, (u32, u64)>::empty(),
            r.aliases().len() == 0,
            r.root_size() == 0,
            r.written() == 0,
    )]
    pub(crate) fn new() -> Self {
        proof_with! { used: Ghost(Set::empty()), opened: Ghost(0), serials: Ghost(Seq::empty()), closed: Ghost(Set::empty()), kids: Ghost(Seq::empty()), aliases: Ghost(Seq::empty()) }
        Accounts {
            frames: Vec::new(),
            sizes: Vec::new(),
            anchors: Anchors::new(),
            root_size: 0,
            written: 0,
            heaviest: None,
        }
    }

    /// The innermost collection's frame.
    #[verus_spec(r => ensures r is Some == (self.depth() > 0))]
    pub(crate) fn top(&self) -> Option<&F> {
        match self.frames.last() {
            Some(open) => Some(&open.frame),
            None => None,
        }
    }

    /// The innermost collection's frame becomes `frame`, and the one it
    /// held is returned; `None` when no collection is open (`frame` is
    /// dropped). Nothing the proof reads changes.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r is Some == (old(self).depth() > 0),
            final(self).depth() == old(self).depth(),
            final(self).opened() == old(self).opened(),
            final(self).serials() == old(self).serials(),
            final(self).closed() == old(self).closed(),
            final(self).used() == old(self).used(),
            final(self).anchors() == old(self).anchors(),
            final(self).aliases() == old(self).aliases(),
            final(self).heaviest() == old(self).heaviest(),
            final(self).root_size() == old(self).root_size(),
            final(self).written() == old(self).written(),
            forall|i: int|
                0 <= i < old(self).depth() ==> final(self).anchor_at(i) == old(self).anchor_at(i)
                    && final(self).size_at(i) == old(self).size_at(i) && final(self).kids_at(i)
                    == old(self).kids_at(i),
    )]
    pub(crate) fn replace_top(&mut self, frame: F) -> Option<F> {
        let open = self.frames.pop()?;
        let anchor = open.anchor;
        self.frames.push(Open { anchor, frame });
        proof! {
            assert(self.frames@ =~= old(self).frames@.update(
                old(self).frames@.len() - 1,
                self.frames@.last(),
            ));
            assert forall|i: int| 0 <= i < self.frames@.len() implies #[trigger] self.frames@[i].anchor
                == old(self).frames@[i].anchor by {}
        }
        Some(open.frame)
    }

    /// A collection opens with `anchor` (0 for none) and the caller's
    /// `frame`, unless `MAX_DEPTH` are open already: then nothing changes.
    ///
    /// saphyr gives each anchor it defines a new id (`requires`).
    #[verus_spec(r =>
        requires
            old(self).wf(),
            anchor == 0 || !old(self).used().contains(anchor),
        ensures
            final(self).wf(),
            r == (old(self).depth() < MAX_DEPTH),
            final(self).depth() <= MAX_DEPTH,
            r ==> final(self).depth() == old(self).depth() + 1 && final(self).opened()
                == old(self).opened() + 1 && final(self).serials() == old(self).serials().push(
                old(self).opened(),
            ) && final(self).closed() == old(self).closed() && final(self).anchor_at(
                old(self).depth() as int,
            ) == anchor && final(self).kids_at(old(self).depth() as int) == Seq::<u64>::empty(),
            !r ==> final(self).depth() == old(self).depth() && final(self).opened() == old(self).opened() && final(self).serials() == old(self).serials() && final(self).closed()
                == old(self).closed(),
            final(self).anchors() == old(self).anchors(),
            final(self).aliases() == old(self).aliases(),
    )]
    pub(crate) fn open(&mut self, anchor: usize, frame: F) -> bool {
        if self.frames.len() >= MAX_DEPTH {
            return false;
        }
        self.frames.push(Open { anchor, frame });
        self.sizes.push(0);
        proof! {
            let serial = self.opened@;
            self.serials = Ghost(self.serials@.push(serial));
            self.opened = Ghost(serial + 1);
            self.kids = Ghost(self.kids@.push(Seq::empty()));
            if anchor != 0 {
                self.used = Ghost(self.used@.insert(anchor));
            }
            assert(self.serials@.contains(serial)) by {
                assert(self.serials@[self.serials@.len() - 1] == serial);
            }
            assert forall|s: nat| s < self.opened@ implies #[trigger] self.closed@.contains(s)
                || self.serials@.contains(s) by {
                if s < serial && !self.closed@.contains(s) {
                    let k = choose|k: int| 0 <= k < old(self).serials@.len() && old(self).serials@[k] == s;
                    assert(self.serials@[k] == s);
                }
            }
            assert forall|s: nat| #[trigger] self.closed@.contains(s) implies s < self.opened@
                && !self.serials@.contains(s) by {
                if self.serials@.contains(s) {
                    let k = choose|k: int| 0 <= k < self.serials@.len() && self.serials@[k] == s;
                    if k < old(self).serials@.len() {
                        assert(old(self).serials@.contains(s));
                    }
                }
            }
            assert(total(Seq::<u64>::empty()) == 0);
        }
        true
    }

    /// Attaches a node of expanded size `size` to the innermost collection,
    /// or as the root.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).frames@.len() == old(self).frames@.len(),
            forall|i: int|
                0 <= i < old(self).depth() ==> final(self).anchor_at(i) == old(self).anchor_at(i),
            old(self).depth() == 0 ==> final(self).root_size() == size,
            old(self).depth() > 0 ==> final(self).root_size() == old(self).root_size(),
            old(self).depth() > 0 ==> final(self).kids_at(old(self).depth() - 1) == old(self).kids_at(old(self).depth() - 1).push(size),
            forall|i: int|
                0 <= i < old(self).depth() - 1 ==> final(self).kids_at(i) == old(self).kids_at(i),
            final(self).opened() == old(self).opened(),
            final(self).serials() == old(self).serials(),
            final(self).closed() == old(self).closed(),
            final(self).used() == old(self).used(),
            final(self).anchors() == old(self).anchors(),
            final(self).aliases() == old(self).aliases(),
            final(self).heaviest() == old(self).heaviest(),
            final(self).written() == old(self).written(),
    )]
    fn attach(&mut self, size: u64) {
        let depth = self.frames.len();
        if depth == 0 {
            self.root_size = size;
            return;
        }
        let top = depth - 1;
        let sum = add(self.sizes[top], size);
        self.sizes.set(top, sum);
        proof! {
            let kids = self.kids@[top as int].push(size);
            assert(kids.drop_last() =~= self.kids@[top as int]);
            self.kids = Ghost(self.kids@.update(top as int, kids));
            assert forall|i: int| 0 <= i < self.frames@.len() && #[trigger] self.frames@[i].anchor
                != 0 implies self.used@.contains(self.frames@[i].anchor)
                && !self.anchors@.contains_key(self.frames@[i].anchor) by {
                assert(self.frames@[i].anchor == old(self).frames@[i].anchor);
            }
        };
    }

    /// A scalar node `id` is finished, anchored as `anchor` (0 for none),
    /// and attached: its expanded size is 1.
    ///
    /// saphyr gives each anchor it defines a new id (`requires`).
    #[verus_spec(
        requires
            old(self).wf(),
            anchor == 0 || !old(self).used().contains(anchor),
        ensures
            final(self).wf(),
            final(self).depth() == old(self).depth(),
            final(self).anchors() == if anchor == 0 {
                old(self).anchors()
            } else {
                old(self).anchors().insert(anchor, (id, 1))
            },
            final(self).written() == saturated(old(self).written(), 1),
            final(self).opened() == old(self).opened(),
            final(self).serials() == old(self).serials(),
            final(self).closed() == old(self).closed(),
            final(self).aliases() == old(self).aliases(),
    )]
    pub(crate) fn scalar(&mut self, id: u32, anchor: usize) {
        self.written = add(self.written, 1);
        if anchor != 0 {
            self.anchors.insert(anchor, (id, 1));
            proof! {
                self.used = Ghost(self.used@.insert(anchor));
                assert forall|i: int| 0 <= i < self.frames@.len() && #[trigger] self.frames@[i].anchor
                    != 0 implies self.used@.contains(self.frames@[i].anchor)
                    && !self.anchors@.contains_key(self.frames@[i].anchor) by {
                    assert(old(self).used@.contains(self.frames@[i].anchor));
                }
            };
        }
        self.attach(1);
    }

    /// The innermost collection closes: its frame, and what `finish` needs.
    /// Nothing changes when none is open.
    ///
    /// Proved: the collection closed is the innermost open one, closed for
    /// the first time, and its expanded size is 1 and the sum of its
    /// children's.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            old(self).depth() == 0 ==> r is None && final(self).depth() == 0 && final(self).closed() == old(self).closed(),
            old(self).depth() > 0 ==> r is Some && final(self).depth() == old(self).depth() - 1
                && final(self).serials() == old(self).serials().drop_last() && !old(self).closed().contains(old(self).serials().last()) && final(self).closed() == old(self).closed().insert(old(self).serials().last()),
            r matches Some((_, closing)) ==> closing.anchor() == old(self).anchor_at(
                old(self).depth() - 1,
            ) && closing.size() == saturated(total(old(self).kids_at(old(self).depth() - 1)), 1)
                && final(self).fits(closing),
            final(self).opened() == old(self).opened(),
            final(self).used() == old(self).used(),
            final(self).anchors() == old(self).anchors(),
            final(self).aliases() == old(self).aliases(),
            final(self).written() == old(self).written(),
    )]
    pub(crate) fn close(&mut self) -> Option<(F, Closing)> {
        let open = self.frames.pop()?;
        let size = self.sizes.pop().unwrap_or(0);
        proof_decl! { let ghost last = old(self).serials@.last(); }
        proof! {
            self.serials = Ghost(old(self).serials@.drop_last());
            self.kids = Ghost(old(self).kids@.drop_last());
            self.closed = Ghost(old(self).closed@.insert(last));
            assert(old(self).serials@.contains(last)) by {
                assert(old(self).serials@[old(self).serials@.len() - 1] == last);
            }
            assert forall|s: nat| #[trigger] self.closed@.contains(s) implies s < self.opened@
                && !self.serials@.contains(s) by {
                if self.serials@.contains(s) {
                    let k = choose|k: int| 0 <= k < self.serials@.len() && self.serials@[k] == s;
                    assert(old(self).serials@[k] == s);
                    assert(old(self).serials@[k] < last);
                }
            }
            assert forall|s: nat| s < self.opened@ implies #[trigger] self.closed@.contains(s)
                || self.serials@.contains(s) by {
                if s != last && !old(self).closed@.contains(s) {
                    let k = choose|k: int| 0 <= k < old(self).serials@.len() && old(self).serials@[k] == s;
                    assert(k < self.serials@.len());
                    assert(self.serials@[k] == s);
                }
            }
            assert(open.anchor == old(self).frames@[old(self).frames@.len() - 1].anchor);
            assert(size == total(old(self).kids@[old(self).kids@.len() - 1]));
        }
        Some((
            open.frame,
            Closing {
                anchor: open.anchor,
                size: add(size, 1),
            },
        ))
    }

    /// The collection `closing` is finished as the node `id`, registered
    /// under its anchor at its expanded size, and attached.
    #[verus_spec(
        requires
            old(self).wf(),
            old(self).fits(closing),
        ensures
            final(self).wf(),
            final(self).depth() == old(self).depth(),
            final(self).anchors() == if closing.anchor() == 0 {
                old(self).anchors()
            } else {
                old(self).anchors().insert(closing.anchor(), (id, closing.size()))
            },
            final(self).written() == saturated(old(self).written(), 1),
            final(self).opened() == old(self).opened(),
            final(self).serials() == old(self).serials(),
            final(self).closed() == old(self).closed(),
            final(self).aliases() == old(self).aliases(),
    )]
    pub(crate) fn finish(&mut self, id: u32, closing: Closing) {
        self.written = add(self.written, 1);
        if closing.anchor != 0 {
            self.anchors.insert(closing.anchor, (id, closing.size));
            proof! {
                assert forall|i: int| 0 <= i < self.frames@.len() && #[trigger] self.frames@[i].anchor
                    != 0 implies self.used@.contains(self.frames@[i].anchor)
                    && !self.anchors@.contains_key(self.frames@[i].anchor) by {
                    if self.frames@[i].anchor == closing.anchor {
                        assert(old(self).anchor_at(i) == closing.anchor);
                        assert(old(self).is_open(closing.anchor));
                    }
                }
            };
        }
        self.attach(closing.size);
    }

    /// An alias to `id` at `start`: the anchored node, shared, attached at
    /// its anchor's expanded size; or `None`, refused, when `id` names no
    /// finished node.
    ///
    /// Proved: an alias to a collection still open is refused, an alias
    /// counts at the expanded size its anchor was finished with, and the
    /// heaviest alias is the first of the largest size.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            old(self).is_open(id) ==> r is None,
            r is None == !old(self).anchors().contains_key(id),
            r is None ==> *final(self) == *old(self),
            r matches Some(node) ==> node == old(self).anchors()[id].0 && final(self).aliases()
                == old(self).aliases().push((old(self).anchors()[id].1, start)),
            r is Some && old(self).depth() == 0 ==> final(self).root_size() == old(self).anchors()[id].1,
            r is Some && old(self).depth() > 0 ==> final(self).kids_at(old(self).depth() - 1)
                == old(self).kids_at(old(self).depth() - 1).push(old(self).anchors()[id].1),
            r is Some ==> final(self).written() == saturated(old(self).written(), 1),
            final(self).depth() == old(self).depth(),
            final(self).anchors() == old(self).anchors(),
            final(self).opened() == old(self).opened(),
            final(self).serials() == old(self).serials(),
            final(self).closed() == old(self).closed(),
    )]
    #[expect(clippy::question_mark, reason = "the `else` arm carries a proof")]
    pub(crate) fn alias(&mut self, id: usize, start: Mark) -> Option<u32> {
        let Some((node, size)) = self.anchors.get(id) else {
            proof! {
                if old(self).is_open(id) {
                    let i = choose|i: int| 0 <= i < self.depth() && #[trigger] self.anchor_at(i) == id;
                    assert(self.frames@[i].anchor != 0);
                }
            };
            return None;
        };
        let heavier = match self.heaviest {
            Some((heaviest, _)) => size > heaviest,
            None => true,
        };
        if heavier {
            self.heaviest = Some((size, start));
        }
        proof! {
            let entry = (size, start);
            self.aliases = Ghost(old(self).aliases@.push(entry));
            let n = old(self).aliases@.len() as int;
            assert(self.aliases@[n] == entry);
            if heavier {
                assert forall|i: int| 0 <= i < n implies (#[trigger] self.aliases@[i]).0 < size by {
                    assert(self.aliases@[i] == old(self).aliases@[i]);
                    if let Some(h) = old(self).heaviest {
                        let k = choose|k: int|
                            0 <= k < old(self).aliases@.len() && old(self).aliases@[k] == h && (forall|
                                j: int,
                            | 0 <= j < k ==> (#[trigger] old(self).aliases@[j]).0 < h.0) && (forall|
                                j: int,
                            | 0 <= j < old(self).aliases@.len() ==> (#[trigger] old(self).aliases@[j]).0
                                <= h.0);
                        assert(old(self).aliases@[i].0 <= h.0);
                    }
                }
            } else {
                let h = old(self).heaviest->Some_0;
                let k = choose|k: int|
                    0 <= k < old(self).aliases@.len() && old(self).aliases@[k] == h && (forall|j: int|
                        0 <= j < k ==> (#[trigger] old(self).aliases@[j]).0 < h.0) && (forall|j: int|
                        0 <= j < old(self).aliases@.len() ==> (#[trigger] old(self).aliases@[j]).0
                            <= h.0);
                assert(self.aliases@[k] == h);
                assert forall|j: int| 0 <= j < k implies (#[trigger] self.aliases@[j]).0 < h.0 by {
                    assert(self.aliases@[j] == old(self).aliases@[j]);
                }
                assert forall|j: int| 0 <= j < self.aliases@.len() implies (
                #[trigger] self.aliases@[j]).0 <= h.0 by {
                    if j < n {
                        assert(self.aliases@[j] == old(self).aliases@[j]);
                    }
                }
            }
        }
        self.written = add(self.written, 1);
        self.attach(size);
        Some(node)
    }

    /// The most nodes the document may expand to: `MAX_EXPANDED_NODES`, or
    /// `EXPANSION_FACTOR` times the nodes written where that is more. A
    /// document within it expands to at most this from any node, the bound a
    /// walk over it spends.
    #[verus_spec(r => ensures r == limit_of(self.written()))]
    pub(crate) fn limit(&self) -> u64 {
        let scaled = if self.written > u64::MAX / EXPANSION_FACTOR {
            u64::MAX
        } else {
            self.written * EXPANSION_FACTOR
        };
        if scaled > MAX_EXPANDED_NODES {
            scaled
        } else {
            MAX_EXPANDED_NODES
        }
    }

    /// The expanded size of the document, when it passes the limit
    /// ([`Accounts::limit`]): the limit and the heaviest alias, the first of
    /// the largest expanded size, with its position.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r is Some == (self.root_size() > limit_of(self.written())),
            r matches Some((limit, heaviest)) ==> limit == limit_of(self.written()) && heaviest
                == self.heaviest(),
    )]
    pub(crate) fn expanded_past(&self) -> Option<(u64, Option<(u64, Mark)>)> {
        let limit = self.limit();
        if self.root_size <= limit {
            return None;
        }
        Some((limit, self.heaviest))
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// `a + b`, or `u64::MAX` past it.
pub(crate) open spec fn saturated(a: u64, b: u64) -> u64 {
    if a + b > u64::MAX {
        u64::MAX
    } else {
        (a + b) as u64
    }
}

/// The saturated sum of `sizes`, in order.
pub(crate) open spec fn total(sizes: Seq<u64>) -> u64
    decreases sizes.len(),
{
    if sizes.len() == 0 {
        0
    } else {
        saturated(total(sizes.drop_last()), sizes.last())
    }
}

/// The most nodes a document whose text writes `written` may expand to:
/// `MAX_EXPANDED_NODES`, or `EXPANSION_FACTOR` times `written` where that is
/// more (saturated).
pub(crate) open spec fn limit_of(written: u64) -> u64 {
    let scaled = if written * EXPANSION_FACTOR > u64::MAX {
        u64::MAX
    } else {
        (written * EXPANSION_FACTOR) as u64
    };
    if scaled > MAX_EXPANDED_NODES {
        scaled
    } else {
        MAX_EXPANDED_NODES
    }
}

impl Anchors {
    /// The map the adapter holds.
    pub(crate) uninterp spec fn view(&self) -> Map<usize, (u32, u64)>;
}

impl Closing {
    /// The anchor.
    pub(crate) closed spec fn anchor(&self) -> usize {
        self.anchor
    }

    /// The expanded size.
    pub(crate) closed spec fn size(&self) -> u64 {
        self.size
    }
}

impl<F> Accounts<F> {
    /// How many collections are open.
    pub(crate) closed spec fn depth(&self) -> nat {
        self.frames@.len()
    }

    /// The anchor of the `i`th collection open (0 for none).
    pub(crate) closed spec fn anchor_at(&self, i: int) -> usize {
        self.frames@[i].anchor
    }

    /// The expanded size of the `i`th open collection's children so far.
    pub(crate) closed spec fn size_at(&self, i: int) -> u64 {
        self.sizes@[i]
    }

    /// The expanded sizes of the `i`th open collection's children.
    pub(crate) closed spec fn kids_at(&self, i: int) -> Seq<u64> {
        self.kids@[i]
    }

    /// The finished anchored nodes: node and expanded size, by anchor id.
    pub(crate) closed spec fn anchors(&self) -> Map<usize, (u32, u64)> {
        self.anchors@
    }

    /// Every anchor id defined so far.
    pub(crate) closed spec fn used(&self) -> Set<usize> {
        self.used@
    }

    /// How many collections were opened.
    pub(crate) closed spec fn opened(&self) -> nat {
        self.opened@
    }

    /// The serials of the open collections, outermost first.
    pub(crate) closed spec fn serials(&self) -> Seq<nat> {
        self.serials@
    }

    /// The serials of the collections closed.
    pub(crate) closed spec fn closed(&self) -> Set<nat> {
        self.closed@
    }

    /// Each alias's expanded size and position, in order.
    pub(crate) closed spec fn aliases(&self) -> Seq<(u64, Mark)> {
        self.aliases@
    }

    /// The expanded size of the root.
    pub(crate) closed spec fn root_size(&self) -> u64 {
        self.root_size
    }

    /// The nodes written.
    pub(crate) closed spec fn written(&self) -> u64 {
        self.written
    }

    /// The first alias of the largest expanded size.
    pub(crate) closed spec fn heaviest(&self) -> Option<(u64, Mark)> {
        self.heaviest
    }

    /// Whether `id` names a collection still open.
    pub(crate) open spec fn is_open(&self, id: usize) -> bool {
        id != 0 && exists|i: int| 0 <= i < self.depth() && self.anchor_at(i) == id
    }

    /// The invariant.
    pub(crate) closed spec fn wf(&self) -> bool {
        // Nesting.
        &&& self.frames@.len()
            <= MAX_DEPTH
        // Every collection opened is open or closed, not both, and the open
        // ones are a stack in the order they were opened.
        &&& self.serials@.len() == self.frames@.len()
        &&& forall|i: int, j: int|
            0 <= i < j < self.serials@.len() ==> self.serials@[i] < self.serials@[j]
        &&& forall|i: int| 0 <= i < self.serials@.len() ==> self.serials@[i] < self.opened@
        &&& forall|s: nat| #[trigger]
            self.closed@.contains(s) ==> s < self.opened@ && !self.serials@.contains(s)
        &&& forall|s: nat|
            s < self.opened@ ==> #[trigger] self.closed@.contains(s) || self.serials@.contains(
                s,
            )
        // Sizes: each open collection's is the sum of its children's.
        &&& self.kids@.len() == self.frames@.len()
        &&& self.sizes@.len() == self.frames@.len()
        &&& forall|i: int|
            0 <= i < self.frames@.len() ==> #[trigger] self.sizes@[i] == total(
                self.kids@[i],
            )
        // Anchors: an open collection's is defined, unique among those
        // open, and not finished.
        &&& forall|i: int|
            0 <= i < self.frames@.len() && #[trigger] self.frames@[i].anchor != 0
                ==> self.used@.contains(self.frames@[i].anchor) && !self.anchors@.contains_key(
                self.frames@[i].anchor,
            )
        &&& forall|i: int, j: int|
            #![trigger self.frames@[i].anchor, self.frames@[j].anchor]
            0 <= i < j < self.frames@.len() && self.frames@[i].anchor != 0
                ==> self.frames@[i].anchor != self.frames@[j].anchor
        &&& forall|id: usize| #[trigger]
            self.anchors@.contains_key(id) ==> id != 0 && self.used@.contains(
                id,
            )
        // The heaviest alias: the first of the largest size.
        &&& (self.heaviest is None) == (self.aliases@.len() == 0)
        &&& self.heaviest matches Some(h) ==> exists|k: int|
            0 <= k < self.aliases@.len() && self.aliases@[k] == h && (forall|i: int|
                0 <= i < k ==> (#[trigger] self.aliases@[i]).0 < h.0) && (forall|i: int|
                0 <= i < self.aliases@.len() ==> (#[trigger] self.aliases@[i]).0 <= h.0)
    }

    /// Once no collection is open, every collection opened was closed.
    pub(crate) proof fn lemma_all_closed(&self)
        requires
            self.wf(),
            self.depth() == 0,
        ensures
            forall|s: nat| s < self.opened() ==> #[trigger] self.closed().contains(s),
    {
        assert forall|s: nat| s < self.opened() implies #[trigger] self.closed().contains(s) by {
            if !self.closed@.contains(s) {
                assert(self.serials@.contains(s));
            }
        }
    }

    /// Whether `closing` may be finished: its anchor is defined, not
    /// finished, and not the anchor of a collection still open.
    pub(crate) closed spec fn fits(&self, closing: Closing) -> bool {
        closing.anchor == 0 || (self.used@.contains(closing.anchor) && !self.anchors@.contains_key(
            closing.anchor,
        ) && !self.is_open(closing.anchor))
    }
}

} // verus!

impl<F> Default for Accounts<F> {
    fn default() -> Self {
        Self::new()
    }
}

impl<F> Accounts<F> {
    /// The frames of the collections open, innermost first.
    pub(crate) fn innermost_first(&self) -> impl Iterator<Item = &F> {
        self.frames.iter().rev().map(|open| &open.frame)
    }
}

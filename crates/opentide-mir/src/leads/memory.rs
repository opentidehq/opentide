//! What a search has found to lead nowhere, so that it is not tried again
//! (#5371).
//!
//! What is left to do and the place say whether there is a wanted outcome: what
//! the groups hold does not, in a pattern without back references (`alike`). So
//! a list of things to do is remembered by its **shape**, which leaves out where
//! a group or a pass started.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::pattern::{State, Want, first_of, outcomes};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

#[cfg(verus_keep_ghost)]
use super::alike::{
    alike, are_free, lemma_add_alike, lemma_first_alike, lemma_free, lemma_numbers_alike,
    lemma_outcomes_alike, lemma_passes_alike, lemma_sooner,
};
use super::{Passes, Todo};
#[cfg(verus_keep_ghost)]
use super::{does, list_of, over, over_all, state_of};
use crate::tree::Node;
#[cfg(verus_keep_ghost)]
use crate::tree::{count_of, tree_of};

/// How many steps are taken before anything is remembered: most searches end
/// sooner, and are faster without.
#[verus_verify]
const FIRST_STEPS: u32 = 4096;

/// How many failures and how many shapes are kept, which is about 150 MB at the
/// most. Behind that no more is remembered, and the search goes on without.
#[verus_verify]
const MOST_KEPT: usize = 1 << 20;

/// Something to do, without where it started.
#[verus_verify]
#[derive(Clone, Copy)]
enum Shape {
    /// A part of the pattern.
    Node(usize),
    /// To note what a group holds.
    Close(usize),
    /// The passes of a repetition.
    Pass(Passes),
    /// To go on behind one.
    After(Passes),
    /// To see that this part leads here from that place.
    Meets(usize, usize),
    /// A number.
    Numbers(u64, u64, usize, usize),
}

/// The shape of a list of things to do, and the place it must be past: that
/// where the last of its passes started, and one more.
#[verus_verify]
#[derive(Clone, Copy)]
pub(super) struct Tag {
    shape: usize,
    past: usize,
}

/// Where the entries with one hash stand: each names the one before it.
#[verus_verify]
struct Index {
    heads: Vec<usize>,
    /// The entry before this one, and the hash.
    links: Vec<(usize, u64)>,
}

/// What a search remembers, for all places of one text and one wanted outcome.
#[verus_verify]
pub(crate) struct Memory {
    /// Whether the pattern has no back reference.
    free: bool,
    /// Whether anything is remembered yet.
    on: bool,
    steps: u32,
    /// The shapes: the first thing to do, and the shape of the rest.
    shapes: Vec<(Shape, Option<usize>)>,
    shapes_by: Index,
    /// The shapes, and the places from which they lead nowhere.
    failed: Vec<(usize, usize)>,
    failed_by: Index,
}

verus! {

/// The shape of one thing to do.
spec fn shape_of(t: Todo) -> Option<Shape> {
    match t {
        Todo::Node(i) => Some(Shape::Node(i)),
        Todo::Close(n, _) => Some(Shape::Close(n)),
        Todo::Pass(p) => Some(Shape::Pass(p)),
        Todo::After(p, _) => Some(Shape::After(p)),
        Todo::Meets(i, from) => Some(Shape::Meets(i, from.at)),
        Todo::Elsewhere(_, _) => None,
        Todo::Numbers(low, high, wide, many) => Some(Shape::Numbers(low, high, wide, many)),
    }
}

/// Whether these are the shapes of a list.
spec fn are_shapes(list: Seq<Todo>, of: Seq<Shape>) -> bool {
    &&& list.len() == of.len()
    &&& forall|i: int| 0 <= i < list.len() ==> shape_of(#[trigger] list[i]) == Some(of[i])
}

/// Whether each pass in a list started before this place.
spec fn is_past(list: Seq<Todo>, at: nat) -> bool {
    forall|i: int|
        0 <= i < list.len() ==> (#[trigger] list[i] matches Todo::After(_, from) ==> from < at)
}

/// The shapes of the list that starts at one.
pub(super) closed spec fn shapes_from(of: Seq<(Shape, Option<usize>)>, at: Option<usize>) -> Seq<
    Shape,
>
    decreases
            (match at {
                Some(i) => i + 1,
                None => 0,
            }),
{
    match at {
        Some(i) if i < of.len() => seq![of[i as int].0] + match of[i as int].1 {
            Some(j) if j < i => shapes_from(of, Some(j)),
            _ => Seq::empty(),
        },
        _ => Seq::empty(),
    }
}

/// More shapes change none that was there.
proof fn lemma_shapes_from(
    a: Seq<(Shape, Option<usize>)>,
    b: Seq<(Shape, Option<usize>)>,
    at: Option<usize>,
)
    requires
        a.is_prefix_of(b),
        at matches Some(i) ==> i < a.len(),
    ensures
        shapes_from(a, at) == shapes_from(b, at),
    decreases
            (match at {
                Some(i) => i + 1,
                None => 0,
            }),
{
    if let Some(i) = at {
        assert(a[i as int] == b[i as int]);
        if let Some(j) = a[i as int].1 {
            if j < i {
                lemma_shapes_from(a, b, Some(j));
            }
        }
    }
}

/// Whether no list of this shape has a wanted outcome from this place.
spec fn fails(of: Seq<Node>, s: Text, shape: Seq<Shape>, at: nat, w: Want) -> bool {
    forall|list: Seq<Todo>, x: State|
        x.at == at && are_shapes(list, shape) && is_past(list, at) ==> first_of(
            #[trigger] over(of, s, list, x),
            w,
        ) is None
}

/// Things of one shape lead to the same places from the same place.
proof fn lemma_does_alike(of: Seq<Node>, s: Text, t: Todo, u: Todo, x: State, y: State)
    requires
        are_free(of),
        shape_of(t) is Some,
        shape_of(t) == shape_of(u),
        t matches Todo::After(_, from) ==> from < x.at,
        u matches Todo::After(_, from) ==> from < x.at,
        x.at == y.at,
    ensures
        alike(does(of, s, t, x), does(of, s, u, y), x.at),
{
    match t {
        Todo::Node(i) => {
            lemma_free(of, i as nat);
            lemma_outcomes_alike(tree_of(of, i as nat), s, x, y);
        },
        Todo::Pass(p) | Todo::After(p, _) => {
            lemma_free(of, p.of as nat);
            let a = tree_of(of, p.of as nat);
            let (least, most) = (p.least as nat, count_of(p.most));
            lemma_passes_alike(a, s, least, most, p.lazy, p.once, p.later, x, y);
            let (l, m) = (
                opentide_semantics::pattern::less(Some(least))->0,
                opentide_semantics::pattern::less(most),
            );
            lemma_passes_alike(a, s, l, m, p.lazy, p.once, true, x, y);
        },
        Todo::Meets(i, from) => {
            if let Todo::Meets(_, to) = u {
                lemma_free(of, i as nat);
                let a = tree_of(of, i as nat);
                lemma_outcomes_alike(a, s, state_of(from), state_of(to));
                lemma_first_alike(
                    outcomes(a, s, state_of(from)),
                    outcomes(a, s, state_of(to)),
                    from.at as nat,
                    Want::EndsAt(x.at),
                );
            }
        },
        Todo::Numbers(low, high, wide, many) => {
            lemma_numbers_alike(s, x, y, low as nat, high as nat, wide as nat, many as nat);
        },
        _ => {},
    }
}

/// And so do lists of them.
proof fn lemma_over_alike(
    of: Seq<Node>,
    s: Text,
    a: Seq<Todo>,
    b: Seq<Todo>,
    shape: Seq<Shape>,
    x: State,
    y: State,
)
    requires
        are_free(of),
        are_shapes(a, shape),
        are_shapes(b, shape),
        is_past(a, x.at),
        is_past(b, x.at),
        x.at == y.at,
    ensures
        alike(over(of, s, a, x), over(of, s, b, y), x.at),
    decreases a.len(), 0nat,
{
    if a.len() > 0 {
        assert(shape_of(a[0]) == Some(shape[0]));
        assert(shape_of(b[0]) == Some(shape[0]));
        lemma_does_alike(of, s, a[0], b[0], x, y);
        let (c, d, rest) = (a.skip(1), b.skip(1), shape.skip(1));
        assert forall|i: int| 0 <= i < c.len() implies shape_of(#[trigger] c[i]) == Some(
            rest[i],
        ) by {
            assert(c[i] == a[i + 1]);
        }
        assert forall|i: int| 0 <= i < d.len() implies shape_of(#[trigger] d[i]) == Some(
            rest[i],
        ) by {
            assert(d[i] == b[i + 1]);
        }
        assert forall|i: int| 0 <= i < c.len() implies (#[trigger] c[i] matches Todo::After(_, from)
            ==> from < x.at) by {
            assert(c[i] == a[i + 1]);
        }
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i] matches Todo::After(_, from)
            ==> from < x.at) by {
            assert(d[i] == b[i + 1]);
        }
        lemma_all_alike(of, s, c, d, rest, does(of, s, a[0], x), does(of, s, b[0], y), x.at);
    }
}

/// From each of some states.
proof fn lemma_all_alike(
    of: Seq<Node>,
    s: Text,
    a: Seq<Todo>,
    b: Seq<Todo>,
    shape: Seq<Shape>,
    x: Seq<State>,
    y: Seq<State>,
    from: nat,
)
    requires
        are_free(of),
        are_shapes(a, shape),
        are_shapes(b, shape),
        is_past(a, from),
        is_past(b, from),
        alike(x, y, from),
    ensures
        alike(over_all(of, s, a, x), over_all(of, s, b, y), from),
    decreases a.len(), x.len() + 1,
{
    if x.len() > 0 {
        assert(x[0].at == y[0].at && from <= x[0].at);
        lemma_over_alike(of, s, a, b, shape, x[0], y[0]);
        lemma_sooner(over(of, s, a, x[0]), over(of, s, b, y[0]), x[0].at, from);
        assert forall|i: int| 0 <= i < x.skip(1).len() implies from <= (#[trigger] x.skip(1)[i]).at
            && x.skip(1)[i].at == y.skip(1)[i].at by {
            assert(x.skip(1)[i] == x[i + 1]);
        }
        lemma_all_alike(of, s, a, b, shape, x.skip(1), y.skip(1), from);
        lemma_add_alike(
            over(of, s, a, x[0]),
            over(of, s, b, y[0]),
            over_all(of, s, a, x.skip(1)),
            over_all(of, s, b, y.skip(1)),
            from,
        );
    }
}

/// What fails for one list fails for each of its shape.
proof fn lemma_fails(of: Seq<Node>, s: Text, list: Seq<Todo>, shape: Seq<Shape>, x: State, w: Want)
    requires
        are_free(of),
        are_shapes(list, shape),
        is_past(list, x.at),
        first_of(over(of, s, list, x), w) is None,
    ensures
        fails(of, s, shape, x.at, w),
{
    assert forall|b: Seq<Todo>, y: State|
        y.at == x.at && are_shapes(b, shape) && is_past(b, x.at) implies first_of(
        #[trigger] over(of, s, b, y),
        w,
    ) is None by {
        lemma_over_alike(of, s, list, b, shape, x, y);
        lemma_first_alike(over(of, s, list, x), over(of, s, b, y), x.at, w);
    }
}

/// Whether a tag is that of the list that starts at a cell.
pub(super) closed spec fn is_tag(
    of: Option<Tag>,
    m: Memory,
    cells: Seq<(Todo, Option<usize>)>,
    at: Option<usize>,
) -> bool {
    of matches Some(tag) ==> {
        &&& tag.shape < m.shapes@.len()
        &&& are_shapes(list_of(cells, at), shapes_from(m.shapes@, Some(tag.shape)))
        &&& is_past(list_of(cells, at), tag.past as nat)
    }
}

/// Whether it is known that the list with this tag has no wanted outcome from
/// this place.
pub(super) closed spec fn is_lost(
    m: Memory,
    of: Seq<Node>,
    s: Text,
    tag: Tag,
    at: usize,
    w: Want,
) -> bool {
    tag.shape < m.shapes@.len() && tag.past <= at && fails(
        of,
        s,
        shapes_from(m.shapes@, Some(tag.shape)),
        at as nat,
        w,
    )
}

/// Whether one that remembers more holds all that this one did.
pub(super) closed spec fn is_more(a: Memory, b: Memory) -> bool {
    a.shapes@.is_prefix_of(b.shapes@) && a.free == b.free
}

impl Memory {
    /// Whether what it remembers is so.
    pub(crate) closed spec fn is_right(self, of: Seq<Node>, s: Text, w: Want) -> bool {
        &&& self.free ==> are_free(of)
        &&& self.on ==> self.free
        &&& forall|i: int|
            0 <= i < self.failed@.len() ==> (#[trigger] self.failed@[i]).0 < self.shapes@.len()
                && fails(
                of,
                s,
                shapes_from(self.shapes@, Some(self.failed@[i].0)),
                self.failed@[i].1 as nat,
                w,
            )
    }

    /// Whether the pattern is known to have no back reference.
    pub(super) closed spec fn knows_free(self) -> bool {
        self.free
    }

    /// Whether it remembers.
    pub(super) closed spec fn remembers(self) -> bool {
        self.on
    }
}

/// What is known stays so.
pub(super) proof fn lemma_more(a: Memory, b: Memory, c: Memory)
    ensures
        is_more(a, a),
        is_more(a, b) && is_more(b, c) ==> is_more(a, c),
{
}

/// A list with no tag is known by none.
pub(super) proof fn lemma_no_tag(m: Memory, cells: Seq<(Todo, Option<usize>)>, at: Option<usize>)
    ensures
        is_tag(None, m, cells, at),
{
}

/// What is known of the pattern is so.
pub(super) proof fn lemma_knows_free(m: Memory, of: Seq<Node>, s: Text, w: Want)
    requires
        m.is_right(of, s, w),
        m.knows_free() || m.remembers(),
    ensures
        are_free(of),
        m.knows_free(),
{
}

/// What is lost stays so.
pub(super) proof fn lemma_still_lost(
    a: Memory,
    b: Memory,
    of: Seq<Node>,
    s: Text,
    tag: Tag,
    at: usize,
    w: Want,
)
    requires
        is_more(a, b),
        is_lost(a, of, s, tag, at, w),
    ensures
        is_lost(b, of, s, tag, at, w),
{
    lemma_shapes_from(a.shapes@, b.shapes@, Some(tag.shape));
}

/// And so do tags, also when there are more cells.
pub(super) proof fn lemma_tag(
    of: Option<Tag>,
    a: Memory,
    b: Memory,
    cells: Seq<(Todo, Option<usize>)>,
    more: Seq<(Todo, Option<usize>)>,
    at: Option<usize>,
)
    requires
        is_more(a, b),
        list_of(cells, at) == list_of(more, at),
        is_tag(of, a, cells, at),
    ensures
        is_tag(of, b, more, at),
{
    if let Some(tag) = of {
        lemma_shapes_from(a.shapes@, b.shapes@, Some(tag.shape));
    }
}

/// A failure that is remembered is one of the list.
pub(super) proof fn lemma_lost(
    m: Memory,
    of: Seq<Node>,
    s: Text,
    cells: Seq<(Todo, Option<usize>)>,
    at: Option<usize>,
    tag: Tag,
    x: State,
    w: Want,
)
    requires
        is_tag(Some(tag), m, cells, at),
        is_lost(m, of, s, tag, x.at as usize, w),
        x.at <= usize::MAX,
    ensures
        first_of(over(of, s, list_of(cells, at), x), w) is None,
{
    let list = list_of(cells, at);
    assert(is_past(list, x.at)) by {
        assert forall|i: int| 0 <= i < list.len() implies (#[trigger] list[i] matches Todo::After(
            _,
            from,
        ) ==> from < x.at) by {}
    }
}

/// One that failed is lost, whatever is remembered besides.
pub(super) proof fn lemma_to_lost(
    a: Memory,
    b: Memory,
    of: Seq<Node>,
    s: Text,
    cells: Seq<(Todo, Option<usize>)>,
    at: Option<usize>,
    tag: Tag,
    x: State,
    w: Want,
)
    requires
        a.is_right(of, s, w),
        a.knows_free(),
        is_more(a, b),
        is_tag(Some(tag), a, cells, at),
        is_past_place(tag, x.at),
        x.at <= usize::MAX,
        first_of(over(of, s, list_of(cells, at), x), w) is None,
    ensures
        is_lost(b, of, s, tag, x.at as usize, w),
{
    let list = list_of(cells, at);
    assert forall|i: int| 0 <= i < list.len() implies (#[trigger] list[i] matches Todo::After(
        _,
        from,
    ) ==> from < x.at) by {}
    lemma_shapes_from(a.shapes@, b.shapes@, Some(tag.shape));
    lemma_fails(of, s, list, shapes_from(a.shapes@, Some(tag.shape)), x, w);
}

/// Whether a place is past all where a pass of the list started.
pub(super) closed spec fn is_past_place(tag: Tag, at: nat) -> bool {
    tag.past <= at
}

} // verus!

/// One more number in a hash.
#[verus_spec]
fn mixed(hash: u64, with: u64) -> u64 {
    let h = (hash ^ with).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    h ^ (h >> 32)
}

#[verus_verify]
impl Index {
    #[verus_spec]
    fn new() -> Index {
        Index {
            heads: Vec::new(),
            links: Vec::new(),
        }
    }

    /// The last entry with this hash, or one that is not there.
    #[verus_spec]
    fn last(&self, hash: u64) -> usize {
        if self.heads.is_empty() {
            return usize::MAX;
        }
        self.heads[among(hash, self.heads.len())]
    }

    /// The one before an entry, or one that is not there.
    #[verus_spec(r =>
        ensures
            r < at || r == usize::MAX,
    )]
    fn before(&self, at: usize) -> usize {
        if at < self.links.len() {
            let r = self.links[at].0;
            if r < at {
                return r;
            }
        }
        usize::MAX
    }

    /// Links an entry to the one before it.
    #[verus_spec]
    fn link(&mut self, at: usize, hash: u64) {
        if self.heads.is_empty() {
            return;
        }
        let k = among(hash, self.heads.len());
        let was = self.heads[k];
        if at < self.links.len() {
            self.links.set(at, (was, hash));
            self.heads.set(k, at);
        }
    }

    /// One more entry, with this hash.
    #[verus_spec]
    fn push(&mut self, hash: u64) {
        let at = self.links.len();
        self.links.push((usize::MAX, hash));
        if at < self.heads.len() {
            self.link(at, hash);
            return;
        }
        // Twice as many lists, so that each stays short.
        let size = at.saturating_mul(2).saturating_add(64);
        let mut heads: Vec<usize> = Vec::with_capacity(size);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                heads@.len() <= size,
            decreases size - heads@.len(),
        ))]
        while heads.len() < size {
            heads.push(usize::MAX);
        }
        self.heads = heads;
        let mut i: usize = 0;
        let all = self.links.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            decreases all - i,
        ))]
        while i < all {
            if i < self.links.len() {
                let hash = self.links[i].1;
                self.link(i, hash);
            }
            i += 1;
        }
    }
}

/// Which of that many lists a hash belongs to.
#[verus_spec(r =>
    requires
        many > 0,
    ensures
        r < many,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::cast_possible_truncation, reason = "it is less than a `usize`")
)]
fn among(hash: u64, many: usize) -> usize {
    (hash % many as u64) as usize
}

/// Whether two passes are one.
#[verus_spec(r =>
    ensures
        r ==> a == b,
)]
fn same_passes(a: Passes, b: Passes) -> bool {
    let most = match (a.most, b.most) {
        (Some(m), Some(n)) => m == n,
        (None, None) => true,
        _ => false,
    };
    most && a.of == b.of
        && a.least == b.least
        && a.lazy == b.lazy
        && a.once == b.once
        && a.later == b.later
}

/// Whether two shapes are one.
#[verus_spec(r =>
    ensures
        r ==> a == b,
)]
fn same(a: Shape, b: Shape) -> bool {
    match (a, b) {
        (Shape::Node(one), Shape::Node(two)) | (Shape::Close(one), Shape::Close(two)) => one == two,
        (Shape::Pass(one), Shape::Pass(two)) | (Shape::After(one), Shape::After(two)) => {
            same_passes(one, two)
        }
        (Shape::Meets(one, from), Shape::Meets(two, start)) => one == two && from == start,
        (Shape::Numbers(low, high, wide, many), Shape::Numbers(least, most, digits, left)) => {
            low == least && high == most && wide == digits && many == left
        }
        _ => false,
    }
}

/// The hash of a shape before the shape of the rest.
#[verus_spec]
fn hash_of(shape: Shape, rest: Option<usize>) -> u64 {
    let on = mixed(
        1,
        match rest {
            Some(i) => i as u64,
            None => u64::MAX,
        },
    );
    match shape {
        Shape::Node(i) => mixed(mixed(on, 2), i as u64),
        Shape::Close(n) => mixed(mixed(on, 3), n as u64),
        Shape::Pass(p) => of_passes(mixed(on, 4), p),
        Shape::After(p) => of_passes(mixed(on, 5), p),
        Shape::Meets(i, at) => mixed(mixed(mixed(on, 6), i as u64), at as u64),
        Shape::Numbers(_, _, _, many) => mixed(mixed(on, 7), many as u64),
    }
}

/// The hash with that of some passes.
#[verus_spec]
fn of_passes(on: u64, p: Passes) -> u64 {
    let most = match p.most {
        Some(n) => u64::from(n),
        None => u64::MAX,
    };
    let on = mixed(mixed(on, p.of as u64), u64::from(p.least));
    mixed(mixed(on, most), if p.later { 1 } else { 0 })
}

/// Whether a pattern has no back reference.
#[verus_spec(r =>
    ensures
        r == are_free(of@),
)]
fn has_no_back(of: &Vec<Node>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|j: int| 0 <= j < i ==> !((#[trigger] of@[j]) is Back),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if let Node::Back(..) = &of[i] {
            return false;
        }
        i += 1;
    }
    true
}

#[verus_verify]
impl Memory {
    /// Nothing is remembered yet.
    #[verus_spec(r =>
        ensures
            forall|s: Text, w: Want| #[trigger] r.is_right(of@, s, w),
    )]
    pub(crate) fn new(of: &Vec<Node>) -> Memory {
        Memory::of(has_no_back(of))
    }

    /// The same, where it is known whether there is a back reference.
    #[verus_spec(r =>
        ensures
            forall|of: Seq<Node>, s: Text, w: Want|
                (free ==> are_free(of)) ==> #[trigger] r.is_right(of, s, w),
            r.knows_free() == free,
    )]
    pub(super) fn of(free: bool) -> Memory {
        Memory {
            free,
            on: false,
            steps: 0,
            shapes: Vec::new(),
            shapes_by: Index::new(),
            failed: Vec::new(),
            failed_by: Index::new(),
        }
    }

    /// Whether the pattern has no back reference.
    #[verus_spec(r =>
        ensures
            r == self.knows_free(),
    )]
    pub(super) fn is_free(&self) -> bool {
        self.free
    }

    /// Whether it remembers.
    #[verus_spec(r =>
        ensures
            r == self.remembers(),
    )]
    pub(super) fn is_on(&self) -> bool {
        self.on
    }

    /// Counts a step, and says whether the search has to start again because it
    /// remembers from now on.
    #[verus_spec(r =>
        ensures
            r ==> final(self).remembers(),
            !r ==> final(self).remembers() == old(self).remembers(),
            old(self).remembers() ==> !r,
            is_more(*old(self), *final(self)),
            forall|of: Seq<Node>, s: Text, w: Want|
                old(self).is_right(of, s, w) ==> #[trigger] final(self).is_right(of, s, w),
    )]
    pub(super) fn starts(&mut self) -> bool {
        if self.on || !self.free {
            return false;
        }
        if self.steps < FIRST_STEPS {
            self.steps += 1;
            return false;
        }
        self.on = true;
        true
    }

    /// The number of a shape before another, which it gets when it has none.
    #[verus_spec(r =>
        requires
            rest matches Some(j) ==> j < old(self).shapes@.len(),
        ensures
            is_more(*old(self), *final(self)),
            final(self).on == old(self).on,
            final(self).failed@ == old(self).failed@,
            r matches Some(i) ==> i < final(self).shapes@.len() && shapes_from(final(self).shapes@, r)
                == seq![shape] + shapes_from(final(self).shapes@, rest),
    )]
    fn number(&mut self, shape: Shape, rest: Option<usize>) -> Option<usize> {
        let hash = hash_of(shape, rest);
        let mut at = self.shapes_by.last(hash);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self == old(self),
                rest matches Some(j) ==> j < self.shapes@.len(),
            decreases at,
        ))]
        while at < self.shapes.len() {
            let (one, behind) = self.shapes[at];
            let is_rest = match (behind, rest) {
                (Some(i), Some(j)) => i == j && i < at,
                (None, None) => true,
                _ => false,
            };
            if is_rest && same(one, shape) {
                return Some(at);
            }
            let next = self.shapes_by.before(at);
            if next >= at {
                break;
            }
            at = next;
        }
        let at = self.shapes.len();
        if at >= MOST_KEPT {
            return None;
        }
        self.shapes.push((shape, rest));
        self.shapes_by.push(hash);
        proof! {
            lemma_shapes_from(old(self).shapes@, self.shapes@, rest);
            assert(self.shapes@[at as int] == (shape, rest));
        }
        Some(at)
    }

    /// The tag of the list that starts at a cell, by that of the rest.
    #[verus_spec(r =>
        requires
            k < cells@.len(),
            cells@[k as int].1 matches Some(j) ==> j < k && is_tag(rest, *old(self), cells@, Some(j)),
        ensures
            is_more(*old(self), *final(self)),
            final(self).remembers() == old(self).remembers(),
            is_tag(r, *final(self), cells@, Some(k)),
            forall|of: Seq<Node>, s: Text, w: Want|
                old(self).is_right(of, s, w) ==> #[trigger] final(self).is_right(of, s, w),
    )]
    pub(super) fn tag(
        &mut self,
        cells: &Vec<(Todo, Option<usize>)>,
        k: usize,
        rest: Option<Tag>,
    ) -> Option<Tag> {
        let (behind, mut past) = match (cells[k].1, rest) {
            (None, _) => (None, 0),
            (Some(_), Some(tag)) => (Some(tag.shape), tag.past),
            (Some(_), None) => return None,
        };
        let shape = match &cells[k].0 {
            Todo::Node(i) => Shape::Node(*i),
            Todo::Close(n, _) => Shape::Close(*n),
            Todo::Pass(p) => Shape::Pass(*p),
            Todo::After(p, from) => {
                if *from == usize::MAX {
                    return None;
                }
                if past <= *from {
                    past = *from + 1;
                }
                Shape::After(*p)
            }
            Todo::Meets(i, from) => Shape::Meets(*i, from.at),
            Todo::Elsewhere(..) => return None,
            Todo::Numbers(low, high, wide, many) => Shape::Numbers(*low, *high, *wide, *many),
        };
        proof_decl! {
            let ghost list = list_of(cells@, cells@[k as int].1);
            let ghost before = shapes_from(self.shapes@, behind);
        }
        let number = self.number(shape, behind);
        proof! {
            assert forall|of: Seq<Node>, s: Text, w: Want| old(self).is_right(of, s, w)
                implies #[trigger] self.is_right(of, s, w) by {
                assert forall|i: int| 0 <= i < self.failed@.len() implies (#[trigger] self.failed@[i]).0
                    < self.shapes@.len() && fails(
                    of,
                    s,
                    shapes_from(self.shapes@, Some(self.failed@[i].0)),
                    self.failed@[i].1 as nat,
                    w,
                ) by {
                    lemma_shapes_from(old(self).shapes@, self.shapes@, Some(self.failed@[i].0));
                }
            }
        }
        let shape = number?;
        proof! {
            lemma_shapes_from(old(self).shapes@, self.shapes@, behind);
            let all = list_of(cells@, Some(k));
            let now = shapes_from(self.shapes@, Some(shape));
            assert(all =~= seq![cells@[k as int].0] + list);
            assert(are_shapes(list, before));
            assert forall|i: int| 0 <= i < all.len() implies shape_of(#[trigger] all[i]) == Some(now[i]) by {
                if i > 0 {
                    assert(all[i] == list[i - 1]);
                    assert(now[i] == before[i - 1]);
                }
            }
            assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i] matches Todo::After(_, from)
                ==> from < past) by {
                if i > 0 {
                    assert(all[i] == list[i - 1]);
                }
            }
        }
        Some(Tag { shape, past })
    }

    /// Whether a place is past those where the passes of a list started, so that
    /// its tag says all there is to know.
    #[verus_spec(r =>
        ensures
            r == is_past_place(tag, at as nat),
    )]
    pub(super) fn says(tag: Tag, at: usize) -> bool {
        tag.past <= at
    }

    /// Whether the list with this tag is known to lead nowhere from this place.
    #[verus_spec(r =>
        ensures
            r ==> forall|of: Seq<Node>, s: Text, w: Want|
                #[trigger] self.is_right(of, s, w) ==> is_lost(*self, of, s, tag, at, w),
    )]
    pub(super) fn knows(&self, tag: Tag, at: usize) -> bool {
        if tag.past > at {
            return false;
        }
        let hash = mixed(mixed(0, tag.shape as u64), at as u64);
        let mut i = self.failed_by.last(hash);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                tag.past <= at,
            decreases i,
        ))]
        while i < self.failed.len() {
            let one = self.failed[i];
            if one.0 == tag.shape && one.1 == at {
                proof! { assert(self.failed@[i as int] == one); }
                return true;
            }
            let next = self.failed_by.before(i);
            if next >= i {
                break;
            }
            i = next;
        }
        false
    }

    /// Remembers that the list with this tag leads nowhere from this place.
    #[verus_spec(
        ensures
            is_more(*old(self), *final(self)),
            final(self).remembers() == old(self).remembers(),
            forall|of: Seq<Node>, s: Text, w: Want|
                old(self).is_right(of, s, w) && is_lost(*old(self), of, s, tag, at, w)
                    ==> #[trigger] final(self).is_right(of, s, w),
    )]
    pub(super) fn keep(&mut self, tag: Tag, at: usize) {
        if self.failed.len() < MOST_KEPT {
            self.failed.push((tag.shape, at));
            self.failed_by
                .push(mixed(mixed(0, tag.shape as u64), at as u64));
        }
    }
}

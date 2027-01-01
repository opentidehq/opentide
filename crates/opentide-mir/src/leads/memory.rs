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
use crate::budget::Budget;
use crate::tree::Node;
#[cfg(verus_keep_ghost)]
use crate::tree::{count_of, tree_of};

/// How many states are tried at least before anything is remembered.
#[verus_verify]
pub(super) const FIRST_STEPS: u64 = 4096;

/// How many states more for each character of the text, at least and at most.
#[verus_verify]
const LEAST_EACH: u64 = 8;
#[verus_verify]
const MOST_EACH: u64 = 64;

/// How many failures one memory keeps. With that many it is given up, and the
/// search goes on without: it could learn no more, and to look in it at each
/// state would take longer than to try.
#[verus_verify]
const MOST_KEPT: usize = 1 << 21;

/// And how many shapes. A pattern that makes more, as repetitions of numbers of
/// passes inside each other do, seldom comes back to one, and to look for each
/// in a longer list takes longer than to try it.
#[verus_verify]
const MOST_SHAPES: usize = 1 << 16;

/// In how many searches a memory may save nothing before it is given up. Some
/// patterns never come to the same place with the same left to do from two
/// places of a text, as `[a-z]{40}` does not: to remember then only costs.
#[verus_verify]
const MOST_IDLE: u32 = 64;

/// The bytes of one shape and of one failure, with their places in the lists
/// that find them.
#[verus_verify]
const SHAPE_BYTES: u64 = 128;
#[verus_verify]
const FAILURE_BYTES: u64 = 64;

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

/// What remembering has been worth so far.
#[verus_verify]
#[derive(Clone, Copy)]
enum Worth {
    /// No step saved yet, in this many searches begun with it.
    Nothing(u32),
    /// It saved one.
    Saving,
    /// It is given up: it saved none in many, it is full, or there was no room.
    GivenUp,
}

/// What a search remembers, for all places of one text and one wanted outcome.
#[verus_verify]
pub(crate) struct Memory {
    /// Whether it may remember: the pattern has no back reference, and it has
    /// a choice to remember.
    free: bool,
    /// Whether anything is remembered yet.
    on: bool,
    /// The states tried so far, and how many are before it remembers.
    steps: u64,
    after: u64,
    worth: Worth,
    /// The shapes: the first thing to do, and the shape of the rest.
    shapes: Vec<(Shape, Option<usize>)>,
    shapes_by: Index,
    /// The shapes, and the places from which they lead nowhere.
    failed: Vec<(usize, usize)>,
    failed_by: Index,
    /// The bytes it has of the room that a budget leaves for memories.
    room: u64,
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
spec fn shapes_from(of: Seq<(Shape, Option<usize>)>, at: Option<usize>) -> Seq<Shape>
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

    /// Whether it may remember: the pattern then has no back reference.
    pub(super) closed spec fn knows_free(self) -> bool {
        self.free
    }

    /// How many shapes and failures it keeps.
    pub(super) closed spec fn shapes_kept(self) -> nat {
        self.shapes@.len() + self.failed@.len()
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

/// Whether a part leaves two ways open, or more.
pub(super) closed spec fn leaves_two(of: Node) -> bool {
    of is Either || of is Repeat || of is Number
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
        Shape::Numbers(low, high, wide, many) => {
            let on = mixed(mixed(mixed(on, 7), low), high);
            mixed(mixed(on, wide as u64), many as u64)
        }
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
    let ways =
        (if p.later { 1 } else { 0 }) + (if p.lazy { 2 } else { 0 }) + (if p.once { 4 } else { 0 });
    mixed(mixed(on, most), ways)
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

/// Whether a pattern has a part that leaves two ways open. Without one there is
/// nothing to remember.
#[verus_spec(r =>
    ensures
        r == exists|j: int| 0 <= j < of@.len() && leaves_two(#[trigger] of@[j]),
)]
fn has_choice(of: &Vec<Node>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|j: int| 0 <= j < i ==> !leaves_two(#[trigger] of@[j]),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if matches!(
            &of[i],
            Node::Either(..) | Node::Repeat(..) | Node::Number(..)
        ) {
            proof! { assert(leaves_two(of@[i as int])); }
            return true;
        }
        i += 1;
    }
    false
}

/// After how many states a search remembers: in proportion to the text, so
/// that one that reads each character a few times, as most do, never does, and
/// one that goes over the same places again and again soon does. No answer
/// depends on it.
#[verus_spec(r =>
    ensures
        r >= FIRST_STEPS,
)]
pub(super) fn after_of(parts: usize, length: usize) -> u64 {
    #[cfg(test)]
    if let Some(after) = tests::after() {
        return after;
    }
    // A search that tries nothing twice tries about as many states at a place
    // as the pattern has parts, at the most.
    let parts = parts as u64;
    let each = if parts < LEAST_EACH {
        LEAST_EACH
    } else if parts < MOST_EACH {
        parts
    } else {
        MOST_EACH
    };
    FIRST_STEPS.saturating_add(each.saturating_mul(length as u64))
}

/// [`MOST_IDLE`], which a test may say otherwise.
#[verus_spec(r =>
    ensures
        r == MOST_IDLE,
)]
fn most_idle() -> u32 {
    #[cfg(test)]
    if let Some(idle) = tests::idle() {
        return idle;
    }
    MOST_IDLE
}

#[verus_verify]
impl Memory {
    /// Nothing is remembered yet of a text of this many characters.
    #[verus_spec(r =>
        ensures
            forall|s: Text, w: Want| #[trigger] r.is_right(of@, s, w),
    )]
    pub(crate) fn new(of: &Vec<Node>, length: usize) -> Memory {
        let free = has_no_back(of) && has_choice(of);
        Memory::of(free, after_of(of.len(), length))
    }

    /// The same, where it is known whether it may remember, and after how many
    /// states it does.
    #[verus_spec(r =>
        ensures
            forall|of: Seq<Node>, s: Text, w: Want|
                (free ==> are_free(of)) ==> #[trigger] r.is_right(of, s, w),
            r.knows_free() == free,
    )]
    pub(super) fn of(free: bool, after: u64) -> Memory {
        Memory {
            free,
            on: false,
            steps: 0,
            after,
            worth: Worth::Nothing(0),
            shapes: Vec::new(),
            shapes_by: Index::new(),
            failed: Vec::new(),
            failed_by: Index::new(),
            room: 0,
        }
    }

    /// Whether it may remember.
    #[verus_spec(r =>
        ensures
            r == self.knows_free(),
    )]
    pub(super) fn is_free(&self) -> bool {
        self.free
    }

    /// The bytes of what it keeps: one at least for each shape and failure.
    #[verus_spec(r =>
        ensures
            self.shapes_kept() <= u64::MAX ==> r >= self.shapes_kept(),
    )]
    pub(super) fn bytes(&self) -> u64 {
        let shapes = (self.shapes.len() as u64).saturating_mul(SHAPE_BYTES);
        shapes.saturating_add((self.failed.len() as u64).saturating_mul(FAILURE_BYTES))
    }

    /// Whether it remembers.
    #[verus_spec(r =>
        ensures
            r == self.remembers(),
    )]
    pub(super) fn is_on(&self) -> bool {
        self.on
    }

    /// How many states are still to be tried before it remembers: more than
    /// there are when it never does, or does already.
    #[verus_spec(r =>
        ensures
            self.remembers() || !self.knows_free() ==> r == u64::MAX,
    )]
    pub(super) fn ahead(&self) -> u64 {
        if self.on || !self.free || matches!(self.worth, Worth::GivenUp) {
            return u64::MAX;
        }
        self.after.saturating_sub(self.steps)
    }

    /// Counts the states that a search tried.
    #[verus_spec(
        ensures
            is_more(*old(self), *final(self)),
            final(self).remembers() == old(self).remembers(),
            forall|of: Seq<Node>, s: Text, w: Want|
                old(self).is_right(of, s, w) ==> #[trigger] final(self).is_right(of, s, w),
    )]
    pub(super) fn tried(&mut self, states: u64) {
        self.steps = self.steps.saturating_add(states);
    }

    /// Remembers from now on, where the pattern allows it, and says whether it
    /// does. What it then keeps is right whatever was tried before: each thing
    /// is kept for itself.
    #[inline(never)]
    #[cold]
    #[verus_spec(r =>
        ensures
            r == final(self).remembers(),
            is_more(*old(self), *final(self)),
            forall|of: Seq<Node>, s: Text, w: Want|
                old(self).is_right(of, s, w) ==> #[trigger] final(self).is_right(of, s, w),
    )]
    pub(super) fn start(&mut self) -> bool {
        #[cfg(test)]
        tests::started(self.free);
        if self.free && !matches!(self.worth, Worth::GivenUp) {
            self.on = true;
        }
        self.on
    }

    /// Notes that it saved a step.
    #[verus_spec(
        ensures
            is_more(*old(self), *final(self)),
            final(self).remembers() == old(self).remembers(),
            forall|of: Seq<Node>, s: Text, w: Want|
                old(self).is_right(of, s, w) ==> #[trigger] final(self).is_right(of, s, w),
    )]
    pub(super) fn saved(&mut self) {
        self.worth = Worth::Saving;
    }

    /// Another search begins, with no tag and no mark of one before. A memory
    /// that has saved nothing in many is given up: it keeps nothing and does
    /// not remember again. No answer depends on it.
    #[verus_spec(
        ensures
            final(self).knows_free() == old(self).knows_free(),
            forall|of: Seq<Node>, s: Text, w: Want|
                old(self).is_right(of, s, w) ==> #[trigger] final(self).is_right(of, s, w),
    )]
    pub(super) fn begins(&mut self) {
        if !self.on {
            return;
        }
        let Worth::Nothing(idle) = self.worth else {
            return;
        };
        if idle < most_idle() {
            self.worth = Worth::Nothing(idle + 1);
            return;
        }
        self.give_up();
    }

    /// Keeps nothing, and does not remember again.
    #[verus_spec(
        ensures
            !final(self).remembers(),
            final(self).knows_free() == old(self).knows_free(),
            forall|of: Seq<Node>, s: Text, w: Want|
                old(self).is_right(of, s, w) ==> #[trigger] final(self).is_right(of, s, w),
    )]
    fn give_up(&mut self) {
        self.on = false;
        self.worth = Worth::GivenUp;
        self.shapes = Vec::new();
        self.shapes_by = Index::new();
        self.failed = Vec::new();
        self.failed_by = Index::new();
    }

    /// Takes room for this many bytes in all, 1 KB at least at a time. Where
    /// there is none, or it is full, it is given up: the search then goes on
    /// without it, as one that never remembered, and has the same answer.
    #[verus_spec(
        ensures
            final(self).remembers() ==> old(self).remembers() && is_more(*old(self), *final(self)),
            final(self).knows_free() == old(self).knows_free(),
            forall|of: Seq<Node>, s: Text, w: Want|
                old(self).is_right(of, s, w) ==> #[trigger] final(self).is_right(of, s, w),
    )]
    pub(super) fn takes(&mut self, bytes: u64, budget: &Budget) {
        if self.failed.len() < MOST_KEPT {
            let more = bytes.saturating_sub(self.room);
            if more < 1024 {
                return;
            }
            if budget.remember(more) {
                self.room = bytes;
                return;
            }
        }
        self.rests(budget);
        self.give_up();
    }

    /// Gives its room back, as a search does when it ends: another place of the
    /// text takes it again.
    #[verus_spec(
        ensures
            is_more(*old(self), *final(self)),
            final(self).remembers() == old(self).remembers(),
            forall|of: Seq<Node>, s: Text, w: Want|
                old(self).is_right(of, s, w) ==> #[trigger] final(self).is_right(of, s, w),
    )]
    pub(super) fn rests(&mut self, budget: &Budget) {
        budget.forget(self.room);
        self.room = 0;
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
        if at >= MOST_SHAPES {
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
    #[inline(never)]
    #[cold]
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
    #[inline(never)]
    #[cold]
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

/// A memory that starts at once says of every pattern what none says: the
/// matches are the same.
#[cfg(test)]
mod tests {
    use std::cell::Cell;

    use opentide_semantics::text::Asks;
    use opentide_semantics::words::{Case, Dialect};
    use serde_json::Value as Json;

    use super::{FAILURE_BYTES, MOST_KEPT, MOST_SHAPES, Memory, SHAPE_BYTES, Tag};
    use crate::budget::{Budget, MOST_REMEMBERED};
    use crate::leads::{Stand, Todo, Wants, search_with};
    use crate::pattern::needed;
    use crate::{Ended, Lacks, Sought, Spans, find_matches};

    thread_local! {
        /// What a test says a search remembers after, and how often one did.
        static AFTER: Cell<Option<u64>> = const { Cell::new(None) };
        static IDLE: Cell<Option<u32>> = const { Cell::new(None) };
        static STARTED: Cell<usize> = const { Cell::new(0) };
    }

    pub(super) fn after() -> Option<u64> {
        AFTER.get()
    }

    pub(super) fn idle() -> Option<u32> {
        IDLE.get()
    }

    pub(super) fn started(may: bool) {
        if may {
            STARTED.set(STARTED.get() + 1);
        }
    }

    /// What is found when a search remembers after so many states.
    fn found(after: u64, of: Sought<'_>, asks: Asks, text: &[char]) -> Result<Vec<Spans>, u8> {
        AFTER.set(Some(after));
        let r = find_matches(of, asks, text).map_err(|why| match why {
            Ended::Lacks(Lacks::Pattern(_)) => 0,
            Ended::Lacks(Lacks::Budget) => 1,
            _ => 2,
        });
        AFTER.set(None);
        r
    }

    /// Fails unless a memory changes nothing of what is found.
    fn same(of: Sought<'_>, text: &str) {
        let text: Vec<char> = text.chars().collect();
        for asks in [Asks::Whole, Asks::Part, Asks::First, Asks::Groups] {
            let without = found(u64::MAX, of, asks, &text);
            // With too few steps without one there is nothing to compare with.
            if without == Err(1) {
                continue;
            }
            // Also one that is given up as soon as it may be.
            for (after, idle) in [(0, None), (1, None), (3, None), (0, Some(0)), (1, Some(1))] {
                IDLE.set(idle);
                let with = found(after, of, asks, &text);
                IDLE.set(None);
                assert!(
                    with == without,
                    "{} {:?} on {text:?} after {after}, idle {idle:?}: {with:?}, without {without:?}",
                    of.pattern,
                    of.flags,
                );
            }
        }
    }

    fn sought(dialect: Dialect, pattern: &str) -> Sought<'_> {
        Sought {
            dialect,
            pattern,
            flags: "",
            case: Case::Exact,
        }
    }

    #[test]
    fn the_specifications_cases_are_the_same_with_a_memory_from_the_start() {
        let cases: Json = serde_json::from_str(include_str!(
            "../../../testdata/conformance/specifications-mir/regular-expressions.json"
        ))
        .unwrap();
        let cases = cases["matches"].as_array().unwrap();
        for case in cases {
            let of = Sought {
                dialect: match case["dialect"].as_str().unwrap() {
                    "re2" => Dialect::Re2,
                    "pcre" => Dialect::Pcre,
                    "java" => Dialect::Java,
                    "rust" => Dialect::Rust,
                    "oniguruma" => Dialect::Oniguruma,
                    "kusto" => Dialect::Kusto,
                    "lucene" => Dialect::Lucene,
                    other => panic!("no dialect {other}"),
                },
                pattern: case["pattern"].as_str().unwrap(),
                flags: case["flags"].as_str().unwrap_or(""),
                case: match case["case"].as_str().unwrap_or("exact") {
                    "exact" => Case::Exact,
                    "ascii" => Case::Ascii,
                    "simple" => Case::Simple,
                    other => panic!("no case {other}"),
                },
            };
            same(of, case["text"].as_str().unwrap());
        }
        // The memory was there to be asked.
        assert!(STARTED.get() > 1_000, "{}", STARTED.get());
    }

    #[test]
    fn every_short_text_is_the_same_with_a_memory_from_the_start() {
        let perl = [
            "(a|a)*b",
            "(a*)*b",
            "(a+)+$",
            "(?:a|ab)(?:b|1)*?1",
            "(a)|(?:a(b)?)+",
            "((a)|b){2,3}?(a|b)",
            "(?:a{1,2}){2,}!",
            "(?:(a)|b)*?(?:1|!)",
            "(?=(a|ab)*1)a+",
            "(?!(?:a|b)*!)(a|b)+",
            "(?<=a|ab)(b|1)+",
            "(?<!aa|b)(a|b)+",
            "(?>(a|ab)*)b",
            "(?:a|b)*+1",
            "(a*?)(a*)b",
            "(?:|a)*?b",
            "(?:a*|b)+?1",
            "a*?(?:a|b)*?",
        ];
        let lucene = [
            "(a|ab)*&.*b",
            "~(a*b)(a|b)*",
            "(a|b)*<0-11>(a|1)*",
            "(<1-20>|a)*b",
            "(a*&(a|b)*)1?",
        ];
        let mut texts = vec![String::new()];
        let mut from = 0;
        for _ in 0..4 {
            let to = texts.len();
            for i in from..to {
                for c in ['a', 'b', '1', '!'] {
                    let mut text = texts[i].clone();
                    text.push(c);
                    texts.push(text);
                }
            }
            from = to;
        }
        let patterns = perl
            .iter()
            .map(|p| sought(Dialect::Pcre, p))
            .chain(lucene.iter().map(|p| sought(Dialect::Lucene, p)));
        for of in patterns {
            let read = found(u64::MAX, of, Asks::Groups, &['a']);
            assert!(read != Err(0), "{} is not read", of.pattern);
            for text in &texts {
                same(of, text);
            }
        }
    }

    /// Whether `(?:a|a)*b` is found in so many `a`, with this budget: without a
    /// memory, the search tries each way to pass over them.
    fn tried(memory: &mut Memory, budget: &Budget, length: usize) -> Result<bool, ()> {
        let read = Budget::new(1_000);
        let of = needed(
            Dialect::Pcre,
            "(?:a|a)*b",
            "",
            Case::Exact,
            Asks::Part,
            &read,
        )
        .map_err(|_| ())?;
        let st = Stand {
            at: 0,
            groups: Vec::new(),
        };
        search_with(
            &of.nodes,
            &vec!['a'; length],
            Todo::Node(of.root),
            st,
            Wants::Any,
            of.root,
            9,
            budget,
            memory,
        )
        .map(|found| found.is_some())
        .map_err(|_| ())
    }

    #[test]
    fn a_search_with_no_room_to_remember_goes_on_without() {
        // Without a memory no number of steps is enough for forty `a`.
        let budget = Budget::new(100_000);
        let mut memory = Memory::of(true, 0);
        assert_eq!(tried(&mut memory, &budget, 1_000), Ok(false));
        assert!(memory.is_on());
        // It gives its room back, all but nothing: the whole of it is free.
        assert!(memory.bytes() > 1_024);
        assert!(budget.remember(MOST_REMEMBERED));

        // With no room it is given up, and a short text has its answer yet.
        let mut memory = Memory::of(true, 0);
        assert_eq!(tried(&mut memory, &budget, 12), Ok(false));
        assert!(!memory.is_on(), "it is given up");
        assert_eq!(memory.bytes(), 0);
        assert_eq!(tried(&mut memory, &budget, 1_000), Err(()));
    }

    #[test]
    fn the_tags_and_marks_of_a_search_take_room_too() {
        // What is left to do behind a thousand `a` has a tag for each cell and a
        // mark for each way that is open: they take more than the shapes and
        // failures do, which are few until the search turns back.
        let budget = Budget::new(100_000);
        let mut memory = Memory::of(true, 0);
        assert_eq!(tried(&mut memory, &budget, 1_000), Ok(false));
        let alone = memory.bytes();
        // Room for the shapes and failures, and for no more.
        assert!(budget.remember(MOST_REMEMBERED - alone - 1_024));
        let mut memory = Memory::of(true, 0);
        assert_eq!(tried(&mut memory, &budget, 1_000), Err(()));
        assert!(!memory.is_on(), "it is given up");
    }

    #[test]
    fn one_that_is_given_up_leaves_its_room_to_others() {
        let budget = Budget::new(0);
        let mut memory = Memory::of(true, 0);
        assert!(memory.start());
        memory.takes(5_000, &budget);
        assert!(memory.is_on());
        assert!(!budget.remember(MOST_REMEMBERED - 4_999));
        assert!(budget.remember(MOST_REMEMBERED - 5_000));
        // Less than 1 KB more is not counted yet.
        memory.takes(6_023, &budget);
        assert!(memory.is_on());
        memory.takes(6_024, &budget);
        assert!(!memory.is_on());
        assert!(budget.remember(5_000));
        assert!(!budget.remember(1));
    }

    #[test]
    fn what_is_known_from_another_place_takes_its_room_again() {
        let budget = Budget::new(100_000);
        let mut memory = Memory::of(true, 0);
        assert_eq!(tried(&mut memory, &budget, 1_000), Ok(false));
        // Another has the room by now, but for less than this one keeps.
        assert!(budget.remember(MOST_REMEMBERED - memory.bytes() + 1));
        assert_eq!(tried(&mut memory, &budget, 0), Ok(false));
        assert!(!memory.is_on(), "it is given up");
    }

    #[test]
    fn a_memory_that_saves_nothing_is_given_up() {
        let tag = Tag { shape: 0, past: 0 };
        for (saves, stays) in [(false, false), (true, true)] {
            let mut memory = Memory::of(true, 0);
            assert!(memory.start());
            memory.keep(tag, 7);
            assert!(memory.knows(tag, 7));
            if saves {
                memory.saved();
            }
            for _ in 0..super::MOST_IDLE {
                memory.begins();
                assert!(memory.is_on());
            }
            memory.begins();
            assert_eq!(memory.is_on(), stays);
            assert_eq!(memory.knows(tag, 7), stays);
            assert_eq!(memory.start(), stays, "one given up does not start again");
            assert_eq!(memory.ahead(), u64::MAX);
        }
    }

    #[test]
    fn a_memory_counts_what_it_keeps() {
        let mut memory = Memory::of(true, 0);
        assert_eq!(memory.bytes(), 0);
        let cells = vec![(Todo::Node(3), None), (Todo::Close(1, 0), Some(0))];
        let first = memory.tag(&cells, 0, None);
        let second = memory.tag(&cells, 1, first);
        assert!(first.is_some() && second.is_some());
        memory.keep(first.unwrap(), 5);
        assert_eq!(memory.bytes(), 2 * SHAPE_BYTES + FAILURE_BYTES);
    }

    #[test]
    fn a_memory_keeps_so_many_shapes_and_failures_at_most() {
        let mut memory = Memory::of(true, 0);
        for i in 0..MOST_SHAPES {
            assert!(memory.tag(&vec![(Todo::Node(i), None)], 0, None).is_some());
        }
        // One more has no tag, and one that is known still has its own.
        let more = memory.tag(&vec![(Todo::Node(MOST_SHAPES), None)], 0, None);
        assert!(more.is_none());
        let known = memory.tag(&vec![(Todo::Node(1), None)], 0, None).unwrap();
        assert_eq!(known.shape, 1);
        assert_eq!(memory.shapes.len(), MOST_SHAPES);

        for at in 0..=MOST_KEPT {
            memory.keep(known, at);
        }
        assert!(memory.knows(known, MOST_KEPT - 1));
        assert!(!memory.knows(known, MOST_KEPT));
        assert_eq!(memory.failed.len(), MOST_KEPT);

        // One that is full is given up, and one that is nearly full is not.
        memory.on = true;
        let budget = Budget::new(0);
        memory.failed.pop();
        memory.takes(memory.bytes(), &budget);
        assert!(memory.is_on());
        memory.keep(known, 0);
        memory.takes(memory.bytes(), &budget);
        assert!(!memory.is_on());
        assert!(budget.remember(MOST_REMEMBERED), "its room is free");
    }

    #[test]
    fn shapes_that_differ_in_one_number_have_hashes_of_their_own() {
        use super::{Passes, Shape, hash_of};
        let passes = |lazy, once, later| Passes {
            of: 1,
            least: 2,
            most: Some(3),
            lazy,
            once,
            later,
        };
        let mut shapes = vec![
            Shape::Numbers(1, 2, 3, 4),
            Shape::Numbers(0, 2, 3, 4),
            Shape::Numbers(1, 0, 3, 4),
            Shape::Numbers(1, 2, 0, 4),
            Shape::Numbers(1, 2, 3, 0),
        ];
        for i in 0..8 {
            shapes.push(Shape::Pass(passes(i & 1 > 0, i & 2 > 0, i & 4 > 0)));
        }
        let mut all: Vec<u64> = shapes.iter().map(|s| hash_of(*s, None)).collect();
        all.sort_unstable();
        all.dedup();
        assert_eq!(all.len(), shapes.len());
    }
}

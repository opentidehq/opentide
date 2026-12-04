//! [`build`]: events to a lossless rowan green tree and its errors.

use crate::green::Builder;
#[cfg(verus_keep_ghost)]
use crate::green::{node_view, plain_root, run, text, token_texts};
use crate::input::offset;
#[cfg(verus_keep_ghost)]
use crate::input::{lexeme_count, lexeme_texts};
use crate::{ErrorKind, Event, Input, TokenSet};
use rowan::{GreenNode, SyntaxKind, TextRange, TextSize};
use std::sync::atomic::{AtomicUsize, Ordering};
use vstd::prelude::*;

/// A syntax error of a parse.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SyntaxError {
    /// Who recorded it.
    pub kind: ErrorKind,
    /// What went wrong, as the diagnostic says it.
    pub message: String,
    /// The kinds the parser looked for.
    pub expected: TokenSet,
    /// Whether the message itself says what was expected ("expected a
    /// name"), as [`Parser::expected`](crate::Parser::expected) records it.
    pub says_expected: bool,
    /// From the end of the last token before the error to the start of the
    /// token after it: the error sits in this gap (its trivia).
    pub gap: TextRange,
    /// The kinds of the nodes open when the grammar recorded it, root first:
    /// the productions it was in. A range cannot tell them at a node's edge
    /// (a closer missing from a call, or a stray token after a whole one);
    /// the order of the parser's events does.
    pub within: Vec<SyntaxKind>,
}

impl SyntaxError {
    /// Where to report the error in a text of `len` bytes: the start of the
    /// token after the gap, or, when that token is the end of the input, the
    /// end of the last token before it. A query that stops too early is
    /// reported right after its last token, not past the blanks, newlines and
    /// comments that follow it (#1431 follow-up: a standalone file's error
    /// sat on the line after its last, a Tide block's after its comment).
    #[must_use]
    pub fn anchor(&self, len: usize) -> TextSize {
        if usize::from(self.gap.end()) >= len {
            self.gap.start()
        } else {
            self.gap.end()
        }
    }
}

/// A green tree and its syntax errors.
#[derive(Clone, Debug)]
pub struct Parse {
    /// The lossless tree: every byte of the source, trivia included.
    pub green: GreenNode,
    /// The errors, in source order.
    pub errors: Vec<SyntaxError>,
    /// How many nodes deep the tree is (the root is 1).
    pub depth: usize,
}

verus! {

/// The deepest tree [`build`] makes, in nodes (the root is 1).
///
/// rowan drops a green tree recursively, a few stack frames per level: on a
/// 1 MB stack (the browser WASM module's) a debug build holds about 10 000
/// levels (measured on aarch64 macOS). [`Parser::enter`](crate::Parser::enter)
/// bounds a grammar's recursion, but a loop that wraps each node in a new one
/// ([`CompletedMarker::precede`](crate::CompletedMarker::precede): a
/// left-associative `a + b + c`) nests the tree without recursing. Past this
/// depth [`build`] opens no more nodes: their tokens go to the node at the
/// limit, with one [`ErrorKind::TreeTooDeep`] diagnostic, so no input can
/// overflow the stack when the tree is dropped. A language keeps chains flat
/// (`a or b or c` as one n-ary node) to stay far below it.
pub const MAX_TREE_DEPTH: usize = 4_096;

} // verus!

/// Replays `events` over `input` into a green tree, iteratively: no
/// recursion, whatever the nesting.
///
/// Trivia before a node goes to its parent, so a node's range starts and
/// ends at a significant token; trivia between a node's tokens stays inside
/// it. Tokens the grammar left unconsumed go into an error node at the end
/// of the root, so the tree is lossless whatever the grammar did.
///
/// Total (proved): whatever the events, it builds one root that reads the
/// whole source. Events that are not one balanced root (a grammar's bug: a
/// token outside the root, a second root or none, a close with nothing
/// open, a node left open) are repaired in place, never with a panic: a
/// stray close is dropped, open nodes are closed at the end, and the rest
/// goes in one error node around the whole tree. [`repairs`] counts them,
/// for the grammar tests and the fuzz targets to assert there were none.
pub fn build(input: &Input<'_>, events: Vec<Event>) -> Parse {
    build_with_limit(input, events, MAX_TREE_DEPTH)
}

/// [`build`], nesting at most `max_tree_depth` nodes.
pub(crate) fn build_with_limit(
    input: &Input<'_>,
    events: Vec<Event>,
    max_tree_depth: usize,
) -> Parse {
    let mut errors = Vec::new();
    let (green, depth, repaired) = replay(input, events, &mut errors, max_tree_depth);
    if repaired {
        REPAIRS.fetch_add(1, Ordering::Relaxed);
    }
    Parse {
        green,
        errors,
        depth,
    }
}

/// How many trees [`build`] repaired.
static REPAIRS: AtomicUsize = AtomicUsize::new(0);

/// How many trees [`build`] has repaired in this process: events that were
/// not one balanced root, a grammar's bug. Zero in a correct engine; the
/// grammar tests and the fuzz targets compare it before and after a parse.
#[must_use]
pub fn repairs() -> usize {
    REPAIRS.load(Ordering::Relaxed)
}

verus! {

// The parser's events and error kinds, as they are: the replay matches on
// them.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExEvent(Event);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExErrorKind(ErrorKind);

// Errors are opaque to the proofs: helpers outside them build each one.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSyntaxError(SyntaxError);

/// How many of `open` the builder opened: the depth of the tree built so far.
pub open spec fn opened(open: Seq<bool>) -> nat
    decreases open.len(),
{
    if open.len() == 0 {
        0
    } else {
        opened(open.drop_last()) + if open.last() {
            1nat
        } else {
            0
        }
    }
}

/// One more node: opened or not.
pub proof fn lemma_opened_push(open: Seq<bool>, b: bool)
    ensures
        opened(open.push(b)) == opened(open) + if b {
            1nat
        } else {
            0
        },
        opened(open) <= open.len(),
    decreases open.len(),
{
    assert(open.push(b).drop_last() =~= open);
    if open.len() > 0 {
        lemma_opened_push(open.drop_last(), open.last());
        assert(open.drop_last().push(open.last()) =~= open);
    }
}

/// A first node opened counts.
pub proof fn lemma_opened_first(open: Seq<bool>)
    requires
        open.len() > 0,
        open[0],
    ensures
        opened(open) >= 1,
    decreases open.len(),
{
    if open.len() > 1 {
        lemma_opened_first(open.drop_last());
    }
}

/// How many of `events` are starts.
pub open spec fn starts(events: Seq<Event>) -> nat
    decreases events.len(),
{
    if events.len() == 0 {
        0
    } else {
        starts(events.drop_last()) + if events.last() is Start {
            1nat
        } else {
            0
        }
    }
}

/// Replacing event `i` with one that is not a start takes one start away,
/// or none.
proof fn lemma_starts_update(events: Seq<Event>, i: int, e: Event)
    requires
        0 <= i < events.len(),
        !(e is Start),
    ensures
        starts(events.update(i, e)) + (if events[i] is Start {
            1nat
        } else {
            0
        }) == starts(events),
    decreases events.len(),
{
    let u = events.update(i, e);
    if i == events.len() - 1 {
        assert(u.drop_last() =~= events.drop_last());
    } else {
        assert(u.drop_last() =~= events.drop_last().update(i, e));
        lemma_starts_update(events.drop_last(), i, e);
    }
}

/// The text of the tree `build` makes from `input`: its lexemes' texts, in
/// order.
pub open spec fn source_text(input: Input<'_>) -> Seq<char> {
    lexeme_texts(input, lexeme_count(input))
}

/// The replay's state: the builder, where it is in the input, and the open
/// nodes.
struct Replay<'s> {
    builder: Builder<'s>,
    /// The next lexeme to emit.
    next: usize,
    /// Each open node, and whether the builder opened it (false past the
    /// depth limit).
    open: Vec<bool>,
    /// How many of `open` the builder opened.
    depth: usize,
    /// The deepest `depth` has been.
    deepest: usize,
    /// Whether the root started: once it closes, the tree is built.
    rooted: bool,
    /// Whether a node was not opened, and its error recorded.
    flattened: bool,
    /// Whether the events took a repair: they were not one balanced root.
    repaired: bool,
    /// The end of the last token the grammar consumed.
    last_end: TextSize,
    /// The kinds of the open nodes, root first: an error's `within`.
    kinds: Vec<SyntaxKind>,
    /// The deepest the builder nests: the limit, 1 at least.
    limit: usize,
    /// The limit asked for, which errors name.
    max_tree_depth: usize,
}

impl<'s> Replay<'s> {
    /// The deepest the builder nests.
    closed spec fn limit(&self) -> usize {
        self.limit
    }

    /// The nodes open.
    closed spec fn open_len(&self) -> nat {
        self.open@.len()
    }

    /// The builder has emitted `input`'s lexemes before `next`, in order,
    /// and all of them once the root closed; `depth` counts the nodes it
    /// opened, never past `limit`; with none open, the builder holds the
    /// root once it started, and nothing before.
    closed spec fn inv(&self, input: Input<'s>) -> bool {
        let plain = run(self.builder.ops());
        &&& self.builder.wf()
        &&& self.next <= lexeme_count(input)
        &&& token_texts(self.builder.ops()) == lexeme_texts(input, self.next as nat)
        &&& self.depth == opened(self.open@)
        &&& self.depth <= self.deepest <= self.limit
        &&& 1 <= self.limit
        &&& !self.rooted ==> self.open@.len() == 0
        &&& self.rooted && self.open@.len() == 0 ==> self.next == lexeme_count(input)
        &&& self.rooted ==> self.deepest >= 1
        &&& self.open@.len() > 0 ==> self.open@[0]
        &&& plain.parents.len() == self.depth
        &&& self.depth > 0 ==> plain.parents[0].1 == 0
        &&& self.depth == 0 ==> plain.children.len() == if self.rooted {
            1nat
        } else {
            0
        }
        &&& self.depth == 0 && self.rooted ==> plain.children[0] is Node
    }

    fn new(input: &Input<'s>, max_tree_depth: usize) -> (r: Self)
        ensures
            r.inv(*input),
            r.limit() == if max_tree_depth > 1 {
                max_tree_depth
            } else {
                1
            },
    {
        let r = Self {
            builder: Builder::new(input.len()),
            next: 0,
            open: Vec::new(),
            depth: 0,
            deepest: 0,
            rooted: false,
            flattened: false,
            repaired: false,
            last_end: origin(),
            kinds: Vec::new(),
            limit: if max_tree_depth > 1 {
                max_tree_depth
            } else {
                1
            },
            max_tree_depth,
        };
        proof {
            assert(lexeme_texts(*input, 0) =~= token_texts(r.builder.ops()));
        }
        r
    }

    /// With no node open, a repair: one error node opens around everything
    /// built (the closed root, if any), as the new root.
    fn wrap(&mut self, input: &Input<'s>)
        requires
            old(self).inv(*input),
            old(self).open_len() == 0,
        ensures
            final(self).inv(*input),
            final(self).limit() == old(self).limit(),
            final(self).open_len() == 1,
    {
        let error = input.error_kind();
        proof {
            assert(self.open@ =~= Seq::<bool>::empty());
        }
        self.builder.wrap(error);
        proof {
            lemma_opened_push(self.open@, true);
            assert(run(self.builder.ops()).parents == seq![(error.0, 0nat)]);
        }
        let ghost before = self.open@;
        self.open.push(true);
        proof {
            assert(before =~= Seq::<bool>::empty());
            assert(self.open@ =~= seq![true]);
        }
        self.depth = 1;
        if self.deepest < 1 {
            self.deepest = 1;
        }
        self.rooted = true;
        self.repaired = true;
        self.kinds.push(error);
    }

    /// Opens a node of `kind`: its trivia before it goes to its parent, and
    /// past the limit it is not opened (one error says so). A second root
    /// is a repair: an error node wraps the first, and this one opens in it.
    fn start(&mut self, input: &Input<'s>, kind: SyntaxKind, errors: &mut Vec<SyntaxError>)
        requires
            old(self).inv(*input),
        ensures
            final(self).inv(*input),
            final(self).limit() == old(self).limit(),
    {
        if self.open.is_empty() && !self.rooted {
            self.rooted = true;
        } else {
            if self.open.is_empty() {
                self.wrap(input);
            }
            flush_trivia(&mut self.builder, input, &mut self.next);
        }
        let opened = self.depth < self.limit;
        proof {
            lemma_opened_push(self.open@, opened);
            if self.open@.len() > 0 {
                lemma_opened_first(self.open@);
            }
        }
        if opened {
            let ghost p0 = run(self.builder.ops());
            self.builder.start_node(kind);
            proof {
                let p1 = run(self.builder.ops());
                assert(p1.parents == p0.parents.push((kind.0, p0.children.len())));
                if self.depth > 0 {
                    assert(p1.parents[0] == p0.parents[0]);
                }
            }
            self.depth += 1;
            if self.deepest < self.depth {
                self.deepest = self.depth;
            }
        } else if !self.flattened {
            self.flattened = true;
            push_too_deep(
                errors,
                self.max_tree_depth,
                input,
                self.next,
                self.last_end,
                self.kinds.as_slice(),
            );
        }
        let ghost before = self.open@;
        self.open.push(opened);
        proof {
            assert(self.open@.drop_last() =~= before);
            if before.len() == 0 {
                assert(self.open@ =~= seq![opened]);
            }
        }
        self.kinds.push(kind);
    }

    /// Closes the innermost open node; with the root, what is left of the
    /// input goes in first. With none open, a repair: the close is dropped.
    fn finish(&mut self, input: &Input<'s>)
        requires
            old(self).inv(*input),
        ensures
            final(self).inv(*input),
            final(self).limit() == old(self).limit(),
            old(self).open_len() > 0 ==> final(self).open_len() + 1 == old(self).open_len(),
            final(self).rooted == old(self).rooted,
    {
        let ghost before = self.open@;
        let Some(opened) = self.open.pop() else {
            self.repaired = true;
            return;
        };
        proof {
            assert(before.drop_last() =~= self.open@);
            assert(self.open@.push(opened) =~= before);
            lemma_opened_push(self.open@, opened);
            if self.open@.len() > 0 {
                assert(self.open@[0] == before[0]);
            }
        }
        self.kinds.pop();
        if self.open.is_empty() {
            flush_rest(&mut self.builder, input, &mut self.next);
        }
        if opened {
            let ghost p0 = run(self.builder.ops());
            self.builder.finish_node();
            proof {
                let p1 = run(self.builder.ops());
                if self.depth > 1 {
                    assert(p1.parents[0] == p0.parents[0]);
                }
            }
            self.depth -= 1;
        }
    }

    /// The next lexeme, as `kind`, after the trivia before it; nothing past
    /// the last. With no node open, a repair: an error node opens around
    /// what was built, and takes it.
    fn token(&mut self, input: &Input<'s>, kind: SyntaxKind)
        requires
            old(self).inv(*input),
        ensures
            final(self).inv(*input),
            final(self).limit() == old(self).limit(),
    {
        if self.open.is_empty() {
            self.wrap(input);
        }
        proof {
            lemma_opened_first(self.open@);
        }
        flush_trivia(&mut self.builder, input, &mut self.next);
        if let Some((text, end)) = input.token_at(self.next) {
            self.builder.token(kind, text);
            self.last_end = end;
            self.next += 1;
        }
    }

    /// The tree: nodes still open are closed (a repair), and with no root at
    /// all, an error node holds the source (a repair).
    fn done(mut self, input: &Input<'s>) -> (r: (GreenNode, usize, bool))
        requires
            self.inv(*input),
        ensures
            text(node_view(r.0)) == source_text(*input),
            1 <= r.1 <= self.limit(),
    {
        let ghost limit = self.limit;
        if !self.rooted {
            self.wrap(input);
        }
        if !self.open.is_empty() {
            self.repaired = true;
        }
        while !self.open.is_empty()
            invariant
                self.inv(*input),
                self.limit() == limit,
                self.rooted,
            decreases self.open_len(),
        {
            self.finish(input);
        }
        let ghost plain = run(self.builder.ops());
        proof {
            assert(self.open@ =~= Seq::<bool>::empty());
            assert(plain.parents.len() == 0);
            assert(plain_root(plain) == Some(plain.children[0]));
        }
        let green = match self.builder.finish() {
            Some(green) => green,
            None => {
                proof {
                    assert(false);
                }
                empty_node(input.error_kind())
            },
        };
        (green, self.deepest, self.repaired)
    }
}

/// The replay: a tree of the whole source whatever the events (repaired
/// when they are not one balanced root), at most `max_tree_depth` builder
/// nodes deep ([`MAX_TREE_DEPTH`]), and whether it took a repair.
fn replay(
    input: &Input<'_>,
    events: Vec<Event>,
    errors: &mut Vec<SyntaxError>,
    max_tree_depth: usize,
) -> (r: (GreenNode, usize, bool))
    ensures
        text(node_view(r.0)) == source_text(*input),
        1 <= r.1 <= if max_tree_depth > 1 {
            max_tree_depth
        } else {
            1
        },
{
    let mut events = events;
    let mut state = Replay::new(input, max_tree_depth);
    let mut parents = Vec::new();
    let n = events.len();
    for i in 0..n
        invariant
            n == events.len(),
            state.inv(*input),
            state.limit() == if max_tree_depth > 1 {
                max_tree_depth
            } else {
                1
            },
    {
        match take(events.as_mut_slice(), i) {
            // A start with no forwarded parent opens one node:
            // `collect_parents` would find it alone.
            Event::Start { kind, forward_parent: None } => {
                state.start(input, kind, errors);
            },
            Event::Start { kind, forward_parent } => {
                collect_parents(events.as_mut_slice(), i, kind, forward_parent, &mut parents);
                // Outermost first.
                let mut j = parents.len();
                while j > 0
                    invariant
                        n == events.len(),
                        j <= parents@.len(),
                        state.inv(*input),
                        state.limit() == if max_tree_depth > 1 {
                            max_tree_depth
                        } else {
                            1
                        },
                    decreases j,
                {
                    j -= 1;
                    state.start(input, parents[j], errors);
                }
            },
            Event::Finish => state.finish(input),
            Event::Token { kind } => state.token(input, kind),
            Event::Error { kind, message, expected, says_expected } => {
                push_error(
                    errors,
                    kind,
                    message,
                    expected,
                    says_expected,
                    input,
                    state.next,
                    state.last_end,
                    state.kinds.as_slice(),
                );
            },
            Event::Tombstone => {},
        }
    }
    state.done(input)
}

/// The kinds of a started node and the nodes forwarded to as its parents
/// (`forward_parent` distances from event `i`), innermost first, in `parents`.
///
/// Each forwarded start is taken (a tombstone takes its place), so the walk
/// ends: every step takes a start, or is the last.
pub(crate) fn collect_parents(
    events: &mut [Event],
    i: usize,
    kind: SyntaxKind,
    forward_parent: Option<u32>,
    parents: &mut Vec<SyntaxKind>,
)
    ensures
        final(events)@.len() == old(events)@.len(),
        final(parents)@.len() >= 1,
        final(parents)@[0] == kind,
        forward_parent is None ==> final(events)@ == old(events)@ && final(parents)@.len() == 1,
{
    parents.clear();
    parents.push(kind);
    let mut at = i;
    let mut fp = forward_parent;
    while let Some(distance) = fp
        invariant
            events@.len() == old(events)@.len(),
            parents@.len() >= 1,
            parents@[0] == kind,
            forward_parent is None ==> fp is None && events@ == old(events)@ && parents@.len()
                == 1,
        decreases starts(events@) + if fp is Some {
            1nat
        } else {
            0
        },
    {
        fp = None;
        // Past the end (or past `usize::MAX`) there is no event to forward to.
        if let Some(to) = at.checked_add(distance as usize) {
            at = to;
            if at < events.len() {
                let ghost before = events@;
                let event = take(events, at);
                proof {
                    lemma_starts_update(before, at as int, Event::Tombstone);
                }
                if let Event::Start { kind, forward_parent } = event {
                    parents.push(kind);
                    fp = forward_parent;
                }
            }
        }
    }
}

/// Emits the trivia at `next`.
fn flush_trivia<'s>(builder: &mut Builder<'s>, input: &Input<'s>, next: &mut usize)
    requires
        old(builder).wf(),
        *old(next) <= lexeme_count(*input),
        token_texts(old(builder).ops()) == lexeme_texts(*input, *old(next) as nat),
    ensures
        final(builder).wf(),
        *old(next) <= *final(next) <= lexeme_count(*input),
        token_texts(final(builder).ops()) == lexeme_texts(*input, *final(next) as nat),
        run(final(builder).ops()).parents == run(old(builder).ops()).parents,
{
    let ghost count = lexeme_count(*input);
    while let Some((kind, text)) = input.trivia(*next)
        invariant
            count == lexeme_count(*input),
            builder.wf(),
            *old(next) <= *next <= count,
            token_texts(builder.ops()) == lexeme_texts(*input, *next as nat),
            run(builder.ops()).parents == run(old(builder).ops()).parents,
        decreases count - *next,
    {
        builder.token(kind, text);
        *next += 1;
    }
}

/// What is left when the root closes: trivia, and tokens the grammar left
/// unconsumed (in an error node, so the tree stays lossless).
fn flush_rest<'s>(builder: &mut Builder<'s>, input: &Input<'s>, next: &mut usize)
    requires
        old(builder).wf(),
        *old(next) <= lexeme_count(*input),
        token_texts(old(builder).ops()) == lexeme_texts(*input, *old(next) as nat),
    ensures
        final(builder).wf(),
        *final(next) == lexeme_count(*input),
        token_texts(final(builder).ops()) == lexeme_texts(*input, *final(next) as nat),
        run(final(builder).ops()).parents == run(old(builder).ops()).parents,
{
    flush_trivia(builder, input, next);
    let count = input.len();
    if *next < count {
        let ghost outer = run(builder.ops()).parents;
        builder.start_node(input.error_kind());
        while *next < count
            invariant
                count == lexeme_count(*input),
                builder.wf(),
                *next <= count,
                token_texts(builder.ops()) == lexeme_texts(*input, *next as nat),
                run(builder.ops()).parents.len() == outer.len() + 1,
                run(builder.ops()).parents.drop_last() == outer,
            decreases count - *next,
        {
            builder.token(input.kind_at(*next), input.text_at(*next));
            *next += 1;
        }
        builder.finish_node();
    }
}

/// Event `i`, a tombstone left in its place: `std::mem::replace`, which
/// vstd does not specify (`mem::swap` with a local copies the event three
/// times). Trusted: docs/internal/proofs.md.
#[verifier::external_body]
pub(crate) fn take(events: &mut [Event], i: usize) -> (r: Event)
    requires
        i < old(events)@.len(),
    ensures
        r == old(events)@[i as int],
        final(events)@ == old(events)@.update(i as int, Event::Tombstone),
{
    std::mem::replace(&mut events[i], Event::Tombstone)
}

/// Offset 0: where the first token starts.
#[verifier::external_body]
fn origin() -> TextSize {
    TextSize::from(0)
}

/// An empty node of `kind`.
#[verifier::external_body]
fn empty_node(kind: SyntaxKind) -> GreenNode {
    GreenNode::new(kind, [])
}

/// Records the grammar's error, in the gap before lexeme `next`, within the
/// open nodes.
#[verifier::external_body]
#[expect(clippy::too_many_arguments, reason = "an event's fields and where it sits")]
fn push_error(
    errors: &mut Vec<SyntaxError>,
    kind: ErrorKind,
    message: String,
    expected: TokenSet,
    says_expected: bool,
    input: &Input<'_>,
    next: usize,
    last_end: TextSize,
    kinds: &[SyntaxKind],
)
    ensures
        final(errors)@.len() == old(errors)@.len() + 1,
{
    errors.push(SyntaxError {
        kind,
        message,
        expected,
        says_expected,
        gap: gap(input, next, last_end),
        within: kinds.to_vec(),
    });
}

/// Records that the tree went past `max_tree_depth` nodes.
#[verifier::external_body]
fn push_too_deep(
    errors: &mut Vec<SyntaxError>,
    max_tree_depth: usize,
    input: &Input<'_>,
    next: usize,
    last_end: TextSize,
    kinds: &[SyntaxKind],
)
    ensures
        final(errors)@.len() == old(errors)@.len() + 1,
{
    errors.push(too_deep(max_tree_depth, gap(input, next, last_end), kinds.to_vec()));
}

} // verus!

/// The error for a tree nested past `max_tree_depth` nodes.
fn too_deep(max_tree_depth: usize, gap: TextRange, within: Vec<SyntaxKind>) -> SyntaxError {
    SyntaxError {
        kind: ErrorKind::TreeTooDeep {
            limit: u32::try_from(max_tree_depth).unwrap_or(u32::MAX),
        },
        message: format!("the syntax tree nests deeper than {max_tree_depth} nodes"),
        expected: TokenSet::EMPTY,
        says_expected: false,
        gap,
        within,
    }
}

/// From the end of the last significant token emitted (`last_end`) to the
/// start of the next one at or after lexeme `next` (or the end of input).
fn gap(input: &Input<'_>, next: usize, last_end: TextSize) -> TextRange {
    let after = input
        .lexemes
        .get(next..)
        .unwrap_or_default()
        .iter()
        .find(|l| !input.grammar.trivia.contains(l.kind))
        .map_or(offset(input.source.len()), |l| l.range.start());
    TextRange::new(last_end, after.max(last_end))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Grammar, Lexeme, input::range};
    use rowan::SyntaxKind;

    const WORD: SyntaxKind = SyntaxKind(1);
    const ERROR: SyntaxKind = SyntaxKind(3);
    const ROOT: SyntaxKind = SyntaxKind(4);

    fn input(source: &str) -> Input<'_> {
        let lexemes = (0..source.len())
            .map(|i| Lexeme {
                kind: WORD,
                range: range(i, i + 1),
            })
            .collect();
        let grammar = Grammar {
            eof: SyntaxKind(2),
            error: ERROR,
            trivia: TokenSet::EMPTY,
            max_depth: 8,
        };
        Input::new(source, lexemes, grammar)
    }

    fn start(kind: SyntaxKind) -> Event {
        Event::Start {
            kind,
            forward_parent: None,
        }
    }

    #[test]
    fn an_error_at_the_end_is_anchored_after_the_last_token() {
        let error = |start: u32, end: u32| SyntaxError {
            kind: ErrorKind::Syntax,
            message: String::new(),
            expected: TokenSet::EMPTY,
            says_expected: false,
            gap: TextRange::new(start.into(), end.into()),
            within: Vec::new(),
        };
        // `a ( // c\n`: the gap after `(` runs to the end, past the comment.
        assert_eq!(error(3, 10).anchor(10), TextSize::from(3));
        // No trivia after the last token: the same place either way.
        assert_eq!(error(3, 3).anchor(3), TextSize::from(3));
        // A token follows: the error is at it.
        assert_eq!(error(3, 5).anchor(10), TextSize::from(5));
    }

    /// The tree of `events`, as `build` makes it, and whether it repaired
    /// them.
    fn repaired(input: &Input<'_>, events: Vec<Event>) -> (String, bool) {
        let mut errors = Vec::new();
        let (green, _, repaired) = replay(input, events, &mut errors, MAX_TREE_DEPTH);
        let tree = rowan::SyntaxNode::<crate::tests::Raw>::new_root(green);
        (crate::debug_tree(&tree, |k| k.0), repaired)
    }

    #[test]
    fn unbalanced_events_are_repaired_into_one_lossless_root() {
        let input = input("ab");
        let token = Event::Token { kind: WORD };
        for events in [
            vec![],
            vec![token.clone()],
            vec![start(ROOT), token.clone()],
            vec![start(ROOT), Event::Finish, Event::Finish],
            vec![start(ROOT), Event::Finish, start(ROOT), Event::Finish],
        ] {
            let parse = build(&input, events.clone());
            assert_eq!(parse.green.to_string(), "ab", "{events:?}");
            assert!(parse.errors.is_empty(), "{events:?}: {:?}", parse.errors);
            assert!(repaired(&input, events.clone()).1, "{events:?}");
        }
    }

    #[test]
    fn each_repair_keeps_the_grammar_nodes_inside_one_error_root() {
        let input = input("ab");
        let token = || Event::Token { kind: WORD };
        // A token before the root: the error node takes it, the root opens in it.
        let (tree, fixed) = repaired(&input, vec![token(), start(ROOT), token(), Event::Finish]);
        assert!(fixed);
        assert_eq!(tree, "3@0..2\n  1@0..1 \"a\"\n  4@1..2\n    1@1..2 \"b\"\n");
        // A second root: the error node wraps both (the first took the rest
        // of the input as it closed).
        let events = vec![
            start(ROOT),
            token(),
            Event::Finish,
            start(ROOT),
            token(),
            Event::Finish,
        ];
        let (tree, fixed) = repaired(&input, events);
        assert!(fixed);
        assert_eq!(
            tree,
            "3@0..2\n  4@0..2\n    1@0..1 \"a\"\n    3@1..2\n      1@1..2 \"b\"\n  4@2..2\n"
        );
        // A token after the root closed: the root took the rest already.
        let (tree, fixed) = repaired(&input, vec![start(ROOT), token(), Event::Finish, token()]);
        assert!(fixed);
        assert_eq!(
            tree,
            "3@0..2\n  4@0..2\n    1@0..1 \"a\"\n    3@1..2\n      1@1..2 \"b\"\n"
        );
        // A node left open is closed at the end; a stray close is dropped.
        let (tree, fixed) = repaired(&input, vec![start(ROOT), token(), token()]);
        assert!(fixed);
        assert_eq!(tree, "4@0..2\n  1@0..1 \"a\"\n  1@1..2 \"b\"\n");
        let events = vec![start(ROOT), token(), Event::Finish, Event::Finish];
        let (tree, fixed) = repaired(&input, events);
        assert!(fixed);
        assert_eq!(tree, "4@0..2\n  1@0..1 \"a\"\n  3@1..2\n    1@1..2 \"b\"\n");
    }

    #[test]
    fn one_balanced_root_takes_no_repair() {
        let input = input("ab");
        let token = || Event::Token { kind: WORD };
        let events = vec![start(ROOT), token(), token(), Event::Finish];
        let before = repairs();
        let parse = build(&input, events.clone());
        assert_eq!(parse.green.to_string(), "ab");
        assert!(!repaired(&input, events).1);
        // Other tests' repairs may land in between, never fewer.
        assert!(repairs() >= before);
    }

    #[test]
    fn build_counts_its_repairs() {
        let input = input("a");
        let before = repairs();
        let parse = build(&input, vec![Event::Token { kind: WORD }]);
        assert_eq!(parse.green.to_string(), "a");
        assert!(repairs() > before);
    }

    #[test]
    fn nodes_past_the_tree_depth_limit_are_flattened_with_one_error() {
        // ROOT[a A[b B[c C[D[d]]]]] on a limit of 3: C and D are flattened
        // into B, which keeps their word.
        let input = input("abcd");
        let (a, b, c, d) = (SyntaxKind(5), SyntaxKind(6), SyntaxKind(7), SyntaxKind(8));
        let token = || Event::Token { kind: WORD };
        let mut events = vec![start(ROOT), token(), start(a), token()];
        events.extend([start(b), token(), start(c), start(d), token()]);
        events.extend([Event::Finish, Event::Finish, Event::Finish, Event::Finish]);
        events.push(Event::Finish);
        let parse = build_with_limit(&input, events, 3);
        let tree = rowan::SyntaxNode::<crate::tests::Raw>::new_root(parse.green);
        let tree = crate::debug_tree(&tree, |k| k.0);
        assert_eq!(
            tree,
            "4@0..4\n  1@0..1 \"a\"\n  5@1..4\n    1@1..2 \"b\"\n    6@2..4\n      1@2..3 \"c\"\n      1@3..4 \"d\"\n"
        );
        assert_eq!(parse.depth, 3);
        assert_eq!(parse.errors.len(), 1, "{:?}", parse.errors);
        assert_eq!(parse.errors[0].kind, ErrorKind::TreeTooDeep { limit: 3 });
        assert_eq!(parse.errors[0].gap, range(3, 3));
    }
}

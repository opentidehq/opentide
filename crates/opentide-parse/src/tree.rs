//! [`build`]: events to a lossless rowan green tree and its errors.

use crate::green::Builder;
#[cfg(verus_keep_ghost)]
use crate::green::{Op, lemma_run_push, node_view, run, step, text, token_texts};
use crate::input::offset;
#[cfg(verus_keep_ghost)]
use crate::input::{lexeme_count, lexeme_texts};
use crate::{ErrorKind, Event, Input, TokenSet};
use rowan::{GreenNode, SyntaxKind, TextRange, TextSize};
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

/// The message of the fallback tree's error.
const UNBALANCED: &str =
    "the parser built an unbalanced tree (an engine bug: please report this query)";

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

/// Replays `events` over `input` into a green tree, iteratively: no
/// recursion, whatever the nesting.
///
/// Trivia before a node goes to its parent, so a node's range starts and
/// ends at a significant token; trivia between a node's tokens stays inside
/// it. Tokens the grammar left unconsumed go into an error node at the end
/// of the root, so the tree is lossless whatever the grammar did.
///
/// # Panics
///
/// In debug builds, when the events do not form one root node (a grammar
/// bug). Release builds return the source as one error node instead, with
/// one diagnostic.
pub fn build(input: &Input<'_>, events: Vec<Event>) -> Parse {
    build_or_fallback(input, events, cfg!(debug_assertions), MAX_TREE_DEPTH)
}

pub(crate) fn build_or_fallback(
    input: &Input<'_>,
    events: Vec<Event>,
    panic_on_bug: bool,
    max_tree_depth: usize,
) -> Parse {
    let mut errors = Vec::new();
    if let Some((green, depth)) = replay(input, events, &mut errors, max_tree_depth) {
        return Parse {
            green,
            errors,
            depth,
        };
    }
    assert!(
        !panic_on_bug,
        "opentide-parse: the events do not form one root node (a Marker completed twice, a token outside the root, or an unclosed node)"
    );
    errors.push(SyntaxError {
        kind: ErrorKind::Unbalanced,
        message: UNBALANCED.to_owned(),
        expected: TokenSet::EMPTY,
        says_expected: false,
        gap: TextRange::empty(TextSize::from(0)),
        within: Vec::new(),
    });
    Parse {
        green: fallback(input),
        errors,
        depth: 1,
    }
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
    /// How many roots started: one, or the events are not one tree.
    roots: usize,
    /// Whether a node was not opened, and its error recorded.
    flattened: bool,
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

    /// The deepest it has nested.
    closed spec fn deepest(&self) -> usize {
        self.deepest
    }

    /// The builder has emitted `input`'s lexemes before `next`, in order,
    /// and all of them once the root closed; `depth` counts the nodes it
    /// opened, never past `limit`.
    closed spec fn inv(&self, input: Input<'s>) -> bool {
        &&& self.builder.wf()
        &&& self.next <= lexeme_count(input)
        &&& token_texts(self.builder.ops()) == lexeme_texts(input, self.next as nat)
        &&& self.depth == opened(self.open@)
        &&& self.depth <= self.deepest <= self.limit
        &&& 1 <= self.limit
        &&& self.roots <= 1
        &&& self.roots == 0 ==> self.open@.len() == 0
        &&& self.roots == 1 && self.open@.len() == 0 ==> self.next == lexeme_count(input)
        &&& self.roots == 1 ==> self.deepest >= 1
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
            roots: 0,
            flattened: false,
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

    /// Opens a node of `kind`: its trivia before it goes to its parent, and
    /// past the limit it is not opened (one error says so). `false` when it
    /// would be a second root.
    fn start(&mut self, input: &Input<'s>, kind: SyntaxKind, errors: &mut Vec<SyntaxError>) -> (r:
        bool)
        requires
            old(self).inv(*input),
        ensures
            final(self).inv(*input),
            final(self).limit() == old(self).limit(),
    {
        if self.open.is_empty() {
            if self.roots >= 1 {
                return false;
            }
            self.roots += 1;
        } else {
            flush_trivia(&mut self.builder, input, &mut self.next);
        }
        let opened = self.depth < self.limit;
        if opened {
            self.builder.start_node(kind);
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
        }
        self.kinds.push(kind);
        true
    }

    /// Closes the innermost open node; with the root, what is left of the
    /// input goes in first. `false` when none is open.
    fn finish(&mut self, input: &Input<'s>) -> (r: bool)
        requires
            old(self).inv(*input),
        ensures
            final(self).inv(*input),
            final(self).limit() == old(self).limit(),
    {
        let ghost before = self.open@;
        let Some(opened) = self.open.pop() else {
            return false;
        };
        proof {
            assert(before.drop_last() =~= self.open@);
        }
        self.kinds.pop();
        if self.open.is_empty() {
            flush_rest(&mut self.builder, input, &mut self.next);
        }
        if opened {
            self.builder.finish_node();
            self.depth -= 1;
        }
        true
    }

    /// The next lexeme, as `kind`, after the trivia before it; nothing past
    /// the last. `false` when no node is open.
    fn token(&mut self, input: &Input<'s>, kind: SyntaxKind) -> (r: bool)
        requires
            old(self).inv(*input),
        ensures
            final(self).inv(*input),
            final(self).limit() == old(self).limit(),
    {
        if self.open.is_empty() {
            return false;
        }
        flush_trivia(&mut self.builder, input, &mut self.next);
        if let Some((text, end)) = input.token_at(self.next) {
            self.builder.token(kind, text);
            self.last_end = end;
            self.next += 1;
        }
        true
    }

    /// The tree, when the events made one root and closed it.
    fn done(self, _input: &Input<'s>) -> (r: Option<(GreenNode, usize)>)
        requires
            self.inv(*_input),
        ensures
            match r {
                Some((green, depth)) => text(node_view(green)) == source_text(*_input) && 1 <= depth
                    <= self.limit(),
                None => true,
            },
    {
        if !self.open.is_empty() || self.roots != 1 {
            return None;
        }
        let green = self.builder.finish()?;
        Some((green, self.deepest))
    }
}

/// The replay; `None` when the events are not one balanced root. Nodes past
/// `max_tree_depth` are not opened ([`MAX_TREE_DEPTH`]).
///
/// Lossless: a tree it returns reads every lexeme, in order, whatever the
/// events; it is at most `max_tree_depth` nodes deep (1 at least).
fn replay(
    input: &Input<'_>,
    mut events: Vec<Event>,
    errors: &mut Vec<SyntaxError>,
    max_tree_depth: usize,
) -> (r: Option<(GreenNode, usize)>)
    ensures
        match r {
            Some((green, depth)) => text(node_view(green)) == source_text(*input) && 1 <= depth
                <= if max_tree_depth > 1 {
                max_tree_depth
            } else {
                1
            },
            None => true,
        },
{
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
                    if !state.start(input, parents[j], errors) {
                        return None;
                    }
                }
            },
            Event::Finish => {
                if !state.finish(input) {
                    return None;
                }
            },
            Event::Token { kind } => {
                if !state.token(input, kind) {
                    return None;
                }
            },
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
fn collect_parents(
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
{
    let ghost count = lexeme_count(*input);
    while let Some((kind, text)) = input.trivia(*next)
        invariant
            count == lexeme_count(*input),
            builder.wf(),
            *old(next) <= *next <= count,
            token_texts(builder.ops()) == lexeme_texts(*input, *next as nat),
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
{
    flush_trivia(builder, input, next);
    let count = input.len();
    if *next < count {
        builder.start_node(input.error_kind());
        while *next < count
            invariant
                count == lexeme_count(*input),
                builder.wf(),
                *next <= count,
                token_texts(builder.ops()) == lexeme_texts(*input, *next as nat),
            decreases count - *next,
        {
            builder.token(input.kind_at(*next), input.text_at(*next));
            *next += 1;
        }
        builder.finish_node();
    }
}

/// The source as one error node: the tree of events that are not one root.
fn fallback(input: &Input<'_>) -> (r: GreenNode)
    ensures
        text(node_view(r)) == source_text(*input),
{
    let count = input.len();
    let mut builder = Builder::new(count);
    let error = input.error_kind();
    builder.start_node(error);
    proof {
        lemma_run_push(Seq::empty(), Op::Start { kind: error.0 });
        assert(lexeme_texts(*input, 0) =~= token_texts(builder.ops()));
    }
    let mut i = 0;
    while i < count
        invariant
            count == lexeme_count(*input),
            builder.wf(),
            i <= count,
            token_texts(builder.ops()) == lexeme_texts(*input, i as nat),
            run(builder.ops()).parents.len() == 1,
            run(builder.ops()).parents[0].1 == 0,
            run(builder.ops()).children.len() == i,
        decreases count - i,
    {
        let ghost before = builder.ops();
        let (kind, word) = (input.kind_at(i), input.text_at(i));
        builder.token(kind, word);
        proof {
            lemma_run_push(before, Op::Token { kind: kind.0, text: word@ });
        }
        i += 1;
    }
    let ghost before = builder.ops();
    builder.finish_node();
    proof {
        lemma_run_push(before, Op::Finish);
    }
    // One node opened and closed around tokens: always one root.
    match builder.finish() {
        Some(green) => green,
        None => empty_node(input.error_kind()),
    }
}

/// Event `i`, a tombstone left in its place: `std::mem::replace`, which
/// vstd does not specify (`mem::swap` with a local copies the event three
/// times). Trusted: docs/internal/proofs.md.
#[verifier::external_body]
fn take(events: &mut [Event], i: usize) -> (r: Event)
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
) {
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
) {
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

    #[test]
    fn unbalanced_events_fall_back_to_one_error_node() {
        let input = input("ab");
        let token = Event::Token { kind: WORD };
        for events in [
            vec![],
            vec![token.clone()],
            vec![start(ROOT), token.clone()],
            vec![start(ROOT), Event::Finish, Event::Finish],
            vec![start(ROOT), Event::Finish, start(ROOT), Event::Finish],
        ] {
            let parse = build_or_fallback(&input, events.clone(), false, MAX_TREE_DEPTH);
            assert_eq!(parse.green.kind(), ERROR, "{events:?}");
            assert_eq!(parse.green.to_string(), "ab");
            assert_eq!(parse.errors.len(), 1);
            assert_eq!(parse.errors[0].message, UNBALANCED);
        }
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
        let parse = build_or_fallback(&input, events, true, 3);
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

    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "do not form one root node")]
    fn unbalanced_events_panic_in_debug_builds() {
        let _ = build(&input("a"), vec![Event::Token { kind: WORD }]);
    }
}

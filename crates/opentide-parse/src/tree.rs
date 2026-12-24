//! [`build`]: events to a lossless rowan green tree and its errors.

use crate::green::Builder;
#[cfg(verus_keep_ghost)]
use crate::green::{node_view, plain_root, run, text, token_texts};
use crate::input::offset;
#[cfg(verus_keep_ghost)]
use crate::input::{lexeme_count, lexeme_texts};
#[cfg(verus_keep_ghost)]
use crate::record::{self, START_CAP, certified, diff, heads_le, taken, target, walked};
#[cfg(verus_keep_ghost)]
use crate::record::{error_of, errors_in, lemma_replayable, replayable};
#[cfg(verus_keep_ghost)]
use crate::record::{
    lemma_cert_basics, lemma_cert_ptr, lemma_chain_gap, lemma_diff_before, lemma_heads_before,
    lemma_heads_gap, lemma_replay_step,
};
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
    /// How many nodes deep the tree is (the root is 1), the error nodes
    /// [`build`] added included.
    pub depth: usize,
}

/// The deepest tree [`build`] makes, in nodes (the root is 1); the error node
/// of a repair can be one more around it, never on a [`Parser`](crate::Parser)'s
/// events.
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
#[verus_verify]
pub const MAX_TREE_DEPTH: usize = 4_096;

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
/// goes in one error node around the whole tree (which can so be one node
/// deeper than [`MAX_TREE_DEPTH`]). [`repairs`] counts them,
/// for the grammar tests and the fuzz targets to assert there were none.
///
/// The errors are those a [`Parser`](crate::Parser)'s events record, in
/// order, and no other (proved).
#[verus_spec(r =>
    ensures
        text(node_view(r.green)) == source_text(*input),
        replayable(events@) ==> kinds_of(r.errors@) == errors_in(events@),
)]
pub fn build(input: &Input<'_>, events: Vec<Event>) -> Parse {
    build_with_limit(input, events, MAX_TREE_DEPTH)
}

/// [`build`], nesting at most `max_tree_depth` nodes.
#[verus_spec(r =>
    ensures
        text(node_view(r.green)) == source_text(*input),
        replayable(events@) && max_tree_depth > START_CAP + 1 ==> kinds_of(r.errors@) == errors_in(
            events@,
        ),
)]
pub(crate) fn build_with_limit(
    input: &Input<'_>,
    events: Vec<Event>,
    max_tree_depth: usize,
) -> Parse {
    let mut errors = Vec::new();
    proof! {
        lemma_replayable(events@);
        assert(kinds_of(errors@) =~= Seq::<ErrorKind>::empty());
    }
    let (green, depth, repaired, _flattened) = replay(input, events, &mut errors, max_tree_depth);
    if repaired {
        note_repair();
    }
    Parse {
        green,
        errors,
        depth,
    }
}

/// Counts one repair: events [`build`] had to mend, or a grammar's misuse
/// of the [`Parser`](crate::Parser) that it neutralised.
#[verus_verify(external_body)]
pub(crate) fn note_repair() {
    REPAIRS.fetch_add(1, Ordering::Relaxed);
    #[cfg(test)]
    THREAD_REPAIRS.with(|count| count.set(count.get() + 1));
}

#[cfg(test)]
std::thread_local! {
    /// This thread's repairs, for this crate's tests: `cargo test` runs them
    /// as threads of one process, so [`repairs`] can move under a test that
    /// counts its own (another test's repair lands in between).
    static THREAD_REPAIRS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The repairs made on this thread (tests only): exact where [`repairs`],
/// shared by every test thread, is not.
#[cfg(test)]
pub(crate) fn thread_repairs() -> usize {
    THREAD_REPAIRS.with(std::cell::Cell::get)
}

/// How many repairs [`build`] and the [`Parser`](crate::Parser) made.
static REPAIRS: AtomicUsize = AtomicUsize::new(0);

/// How many repairs this process has made: events [`build`] had to mend
/// (not one balanced root), and markers a grammar misused that the
/// [`Parser`](crate::Parser) neutralised (dropped open, closed out of order,
/// preceded twice, too many open) or a parse that stalled. Each is a
/// grammar's bug, never a panic: zero in a correct engine; the grammar
/// tests and the fuzz targets compare it before and after a parse.
#[must_use]
pub fn repairs() -> usize {
    REPAIRS.load(Ordering::Relaxed)
}

/// The replay's state: the builder, where it is in the input, and the open
/// nodes.
#[expect(
    clippy::struct_excessive_bools,
    reason = "four independent facts of one replay, each read alone"
)]
#[verus_verify]
struct Replay<'s> {
    builder: Builder<'s>,
    /// The next lexeme to emit.
    next: usize,
    /// Each open node, and whether the builder opened it (false past the
    /// depth limit).
    open: Vec<bool>,
    /// How many of `open` the builder opened.
    depth: usize,
    /// How deep the tree built so far is, the error nodes of the repairs
    /// included.
    deepest: usize,
    /// Whether the root started: once it closes, the tree is built.
    rooted: bool,
    /// Whether an error node was opened around everything built: it stays
    /// open to the end, so there is one at most.
    wrapped: bool,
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

#[verus_verify]
impl<'s> Replay<'s> {
    #[verus_spec(r =>
        ensures
            r.inv(*input),
            r.held() && !r.is_wrapped(),
            !r.flattened && r.depth == 0 && r.deepest == 0 && r.open_len() == 0,
            r.limit() == if max_tree_depth > 1 {
                max_tree_depth
            } else {
                1
            },
    )]
    fn new(input: &Input<'s>, max_tree_depth: usize) -> Self {
        let r = Self {
            builder: Builder::new(input.len()),
            next: 0,
            open: Vec::new(),
            depth: 0,
            deepest: 0,
            rooted: false,
            wrapped: false,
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
        proof! {
            assert(lexeme_texts(*input, 0) =~= token_texts(r.builder.ops()));
        }
        r
    }

    /// With no node open, a repair: one error node opens around everything
    /// built (the closed root, if any), as the new root: what was built is
    /// one node deeper.
    #[verus_spec(
        requires
            old(self).inv(*input),
            old(self).held(),
            old(self).open_len() == 0,
        ensures
            final(self).inv(*input),
            final(self).held() && final(self).is_wrapped(),
            final(self).limit() == old(self).limit(),
            final(self).open_len() == 1,
            final(self).depth == 1,
            final(self).deepest <= old(self).deepest + 1,
            final(self).flattened == old(self).flattened,
    )]
    fn wrap(&mut self, input: &Input<'s>) {
        let error = input.error_kind();
        proof! {
            assert(self.open@ =~= Seq::<bool>::empty());
        }
        self.builder.wrap(error);
        proof! {
            lemma_opened_push(self.open@, true);
            assert(run(self.builder.ops()).parents == seq![(error.0, 0nat)]);
        }
        proof_decl! { let ghost before = self.open@; }
        self.open.push(true);
        proof! {
            assert(before =~= Seq::<bool>::empty());
            assert(self.open@ =~= seq![true]);
        }
        self.depth = 1;
        self.deepest = self.deepest.saturating_add(1);
        self.rooted = true;
        self.wrapped = true;
        self.repaired = true;
        self.kinds.push(error);
    }

    /// Opens a node of `kind`: its trivia before it goes to its parent, and
    /// past the limit it is not opened (one error says so). A second root
    /// is a repair: an error node wraps the first, and this one opens in it.
    #[verus_spec(
        requires
            old(self).inv(*input),
            old(self).held(),
        ensures
            final(self).inv(*input),
            final(self).held(),
            final(self).limit() == old(self).limit(),
            final(self).is_wrapped() == (old(self).is_wrapped() || old(self).open_len() == 0
                && old(self).rooted),
            // Below the limit, nothing is flattened: the node opens (after
            // the error node a second root takes).
            !old(self).flattened && old(self).depth == old(self).open_len() && old(self).open_len()
                + 1 < old(self).limit() ==> {
                &&& !final(self).flattened
                &&& final(self).depth == final(self).open_len()
                &&& final(self).open_len() == old(self).open_len() + 1 + if old(self).open_len()
                    == 0 && old(self).rooted {
                    1nat
                } else {
                    0
                }
                &&& final(self).deepest <= old(self).deepest + if old(self).open_len() == 0
                    && old(self).rooted {
                    1nat
                } else {
                    0
                } || final(self).deepest == final(self).depth
            },
            !final(self).flattened ==> final(errors)@ == old(errors)@,
    )]
    fn start(&mut self, input: &Input<'s>, kind: SyntaxKind, errors: &mut Vec<SyntaxError>) {
        if self.open.is_empty() && !self.rooted {
            self.rooted = true;
        } else {
            if self.open.is_empty() {
                self.wrap(input);
            }
            flush_trivia(&mut self.builder, input, &mut self.next);
        }
        let opened = self.depth < self.limit;
        proof! {
            lemma_opened_push(self.open@, opened);
            if self.open@.len() > 0 {
                lemma_opened_first(self.open@);
            }
        }
        if opened {
            proof_decl! { let ghost p0 = run(self.builder.ops()); }
            self.builder.start_node(kind);
            proof! {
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
        proof_decl! { let ghost before = self.open@; }
        self.open.push(opened);
        proof! {
            assert(self.open@.drop_last() =~= before);
            if before.len() == 0 {
                assert(self.open@ =~= seq![opened]);
            }
        }
        self.kinds.push(kind);
    }

    /// Closes the innermost node the events opened. With none, a repair:
    /// the close is dropped (the error node of a repair is not theirs: it
    /// stays open to the end, or each stray close could nest the tree one
    /// node deeper, past any limit).
    #[verus_spec(
        requires
            old(self).inv(*input),
            old(self).held(),
        ensures
            final(self).inv(*input),
            final(self).held(),
            final(self).limit() == old(self).limit(),
            final(self).is_wrapped() == old(self).is_wrapped(),
            old(self).open_len() > (if old(self).is_wrapped() {
                1nat
            } else {
                0
            }) ==> final(self).open_len() + 1 == old(self).open_len(),
            final(self).flattened == old(self).flattened,
            final(self).deepest <= old(self).deepest || final(self).deepest == 2,
            old(self).depth == old(self).open_len() ==> final(self).depth == final(self).open_len(),
    )]
    fn finish(&mut self, input: &Input<'s>) {
        if self.wrapped && self.open.len() == 1 {
            self.repaired = true;
        } else {
            self.close(input);
        }
    }

    /// Closes the innermost open node; with the root, what is left of the
    /// input goes in first, in an error node one below it. With none open, a
    /// repair: nothing closes.
    #[verus_spec(
        requires
            old(self).inv(*input),
        ensures
            final(self).inv(*input),
            final(self).limit() == old(self).limit(),
            final(self).is_wrapped() == old(self).is_wrapped(),
            old(self).open_len() > 0 ==> final(self).open_len() + 1 == old(self).open_len(),
            old(self).open_len() == 0 ==> final(self).open_len() == 0,
            final(self).rooted == old(self).rooted,
            final(self).flattened == old(self).flattened,
            final(self).deepest == old(self).deepest || old(self).deepest < final(self).deepest
                && final(self).deepest == 2,
            old(self).depth == old(self).open_len() ==> final(self).depth == final(self).open_len(),
    )]
    fn close(&mut self, input: &Input<'s>) {
        proof_decl! { let ghost before = self.open@; }
        let Some(opened) = self.open.pop() else {
            self.repaired = true;
            return;
        };
        proof! {
            assert(before.drop_last() =~= self.open@);
            assert(self.open@.push(opened) =~= before);
            lemma_opened_push(self.open@, opened);
            if self.open@.len() > 0 {
                assert(self.open@[0] == before[0]);
            }
        }
        self.kinds.pop();
        if self.open.is_empty() {
            let rest = flush_rest(&mut self.builder, input, &mut self.next);
            if rest && self.deepest < 2 {
                self.deepest = 2;
            }
        }
        if opened {
            proof_decl! { let ghost p0 = run(self.builder.ops()); }
            self.builder.finish_node();
            proof! {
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
    #[verus_spec(
        requires
            old(self).inv(*input),
            old(self).held(),
        ensures
            final(self).inv(*input),
            final(self).held(),
            final(self).limit() == old(self).limit(),
            final(self).is_wrapped() == (old(self).is_wrapped() || old(self).open_len() == 0),
            final(self).flattened == old(self).flattened,
            old(self).open_len() > 0 ==> final(self).open_len() == old(self).open_len()
                && final(self).depth == old(self).depth && final(self).deepest == old(
                self,
            ).deepest,
            old(self).open_len() == 0 ==> final(self).open_len() == 1 && final(self).depth == 1
                && final(self).deepest <= old(self).deepest + 1,
    )]
    fn token(&mut self, input: &Input<'s>, kind: SyntaxKind) {
        if self.open.is_empty() {
            self.wrap(input);
        }
        proof! {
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
    #[verus_spec(r =>
        requires
            self.inv(*input),
            self.held(),
        ensures
            text(node_view(r.0)) == source_text(*input),
            1 <= r.1 <= deepest_tree(self.limit() as int),
            r.1 == self.deepest || r.1 <= 2,
            r.3 == self.flattened,
    )]
    fn done(mut self, input: &Input<'s>) -> (GreenNode, usize, bool, bool) {
        proof_decl! { let ghost limit = self.limit; }
        proof_decl! { let ghost deepest = self.deepest; }
        proof_decl! { let ghost flattened = self.flattened; }
        if !self.rooted {
            self.wrap(input);
        }
        if !self.open.is_empty() {
            self.repaired = true;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.inv(*input),
                self.limit() == limit,
                self.rooted,
                self.deepest == deepest || self.deepest <= 2,
                self.flattened == flattened,
            decreases self.open_len(),
        ))]
        while !self.open.is_empty() {
            self.close(input);
        }
        proof_decl! { let ghost plain = run(self.builder.ops()); }
        proof! {
            assert(self.open@ =~= Seq::<bool>::empty());
            assert(plain.parents.len() == 0);
            assert(plain_root(plain) == Some(plain.children[0]));
        }
        let green = match self.builder.finish() {
            Some(green) => green,
            None => {
                proof! {
                    assert(false);
                }
                empty_node(input.error_kind())
            }
        };
        (green, self.deepest, self.repaired, self.flattened)
    }
}

/// The replay: a tree of the whole source whatever the events (repaired
/// when they are not one balanced root), how deep it is, whether it took a
/// repair, and whether it flattened nodes past the limit. It is at most
/// `max_tree_depth` nodes deep ([`MAX_TREE_DEPTH`]; two at least, for the
/// tokens left when the root closes), and one more for the error node a
/// repair opens around it. Events a parser's recorder hands out
/// (`certified`) never reach the limit: nothing is flattened.
#[expect(
    clippy::too_many_lines,
    reason = "one loop over the events, and its invariants"
)]
#[verus_spec(r =>
    ensures
        text(node_view(r.0)) == source_text(*input),
        1 <= r.1 <= deepest_tree(max_tree_depth as int),
        (exists|eff: Seq<int>| certified(events@, eff, START_CAP as int)) && max_tree_depth
            > START_CAP + 1 ==> {
            &&& r.1 <= START_CAP + 1 && !r.3
            &&& kinds_of(final(errors)@) == kinds_of(old(errors)@) + errors_in(events@)
        },
)]
fn replay(
    input: &Input<'_>,
    events: Vec<Event>,
    errors: &mut Vec<SyntaxError>,
    max_tree_depth: usize,
) -> (GreenNode, usize, bool, bool) {
    proof_decl! { let ghost orig = events@; }
    proof_decl! { let ghost before = kinds_of(errors@); }
    proof_decl! {
        let ghost cert = (exists|eff: Seq<int>| certified(orig, eff, START_CAP as int))
            && max_tree_depth > START_CAP + 1;
    }
    proof_decl! {
        let ghost eff = if cert {
            choose|eff: Seq<int>| certified(orig, eff, START_CAP as int)
        } else {
            Seq::empty()
        };
    }
    let mut events = events;
    let mut state = Replay::new(input, max_tree_depth);
    let mut parents = Vec::new();
    let n = events.len();
    proof! {
        if cert {
            lemma_cert_basics(orig, eff, START_CAP as int);
            lemma_diff_before(orig, eff, orig.len());
            assert(events@ =~= taken(orig, eff, 0));
        }
        assert(orig.take(0) =~= Seq::empty());
        assert(before + errors_in(orig.take(0)) =~= before);
        assert(orig.take(n as int) =~= orig);
        if cert {
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == events.len(),
            n == orig.len(),
            state.inv(*input),
            state.held(),
            state.limit() == if max_tree_depth > 1 {
                max_tree_depth
            } else {
                1
            },
            cert ==> {
                &&& certified(orig, eff, START_CAP as int)
                &&& max_tree_depth > START_CAP + 1
                &&& events@ == taken(orig, eff, i as int)
                &&& !state.flattened
                &&& state.depth == state.open_len()
                &&& state.open_len() == diff(orig, eff, i - 1) + state.wraps()
                &&& state.deepest <= START_CAP + state.wraps()
                &&& kinds_of(errors@) == before + errors_in(orig.take(i as int))
            },
    ))]
    for i in 0..n {
        proof! {
            if cert {
                lemma_cert_basics(orig, eff, START_CAP as int);
                lemma_replay_step(orig, eff, START_CAP as int, i as int);
            }
            assert(orig.take(i + 1).drop_last() =~= orig.take(i as int));
            assert(orig.take(i + 1).last() == orig[i as int]);
            assert(before + errors_in(orig.take(i as int)) + error_of(orig[i as int])
                =~= before + errors_in(orig.take(i + 1)));
        }
        proof_decl! { let ghost so_far = kinds_of(errors@); }
        match std::mem::replace(&mut events[i], Event::Tombstone) {
            // A start with no forwarded parent opens one node:
            // `collect_parents` would find it alone.
            Event::Start {
                kind,
                forward_parent: None,
            } => {
                state.start(input, kind, errors);
            }
            Event::Start {
                kind,
                forward_parent,
            } => {
                proof! {
                    if cert {
                        assert(orig[i as int] == Event::Start { kind, forward_parent });
                    }
                }
                proof_with! { Tracked(Ghost(orig)), Tracked(Ghost(eff)), Tracked(Ghost(cert)) }
                collect_parents(events.as_mut_slice(), i, kind, forward_parent, &mut parents);
                // Outermost first.
                let mut j = parents.len();
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        n == events.len(),
                        j <= parents@.len(),
                        state.inv(*input),
                        state.held(),
                        state.limit() == if max_tree_depth > 1 {
                            max_tree_depth
                        } else {
                            1
                        },
                        cert ==> {
                            let plen = parents@.len() as int;
                            &&& max_tree_depth > START_CAP + 1
                            &&& diff(orig, eff, i as int) == diff(orig, eff, i - 1) + plen
                            &&& 0 <= diff(orig, eff, i - 1)
                            &&& diff(orig, eff, i as int) <= START_CAP
                            &&& !state.flattened
                            &&& state.depth == state.open_len()
                            &&& state.open_len() == diff(orig, eff, i - 1) + (plen - j)
                                + state.wraps()
                            &&& state.deepest <= START_CAP + state.wraps()
                            &&& kinds_of(errors@) == so_far
                        },
                    decreases j,
                ))]
                while j > 0 {
                    j -= 1;
                    state.start(input, parents[j], errors);
                }
            }
            Event::Finish => state.finish(input),
            Event::Token { kind } => state.token(input, kind),
            Event::Error {
                kind,
                message,
                expected,
                says_expected,
            } => {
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
            }
            Event::Tombstone => {}
        }
    }
    state.done(input)
}

/// The kinds of a started node and the nodes forwarded to as its parents
/// (`forward_parent` distances from event `i`), innermost first, in `parents`.
///
/// Each forwarded start is taken (a tombstone takes its place), so the walk
/// ends: every step takes a start, or is the last. On certified events (as
/// the replay holds them, `walked`), it takes exactly the starts that open
/// at `i`.
#[verus_spec(
    with
        Tracked(orig): Tracked<Ghost<Seq<Event>>>,
        Tracked(eff): Tracked<Ghost<Seq<int>>>,
        Tracked(cert): Tracked<Ghost<bool>>
    requires
        cert@ ==> {
            &&& certified(orig@, eff@, START_CAP as int)
            &&& eff@.len() == orig@.len()
            &&& i < orig@.len()
            &&& old(events)@ == walked(orig@, eff@, i as int, i as int)
            &&& orig@[i as int] is Start
            &&& eff@[i as int] == i
            &&& record::fp(orig@[i as int]) == forward_parent
        },
    ensures
        final(events)@.len() == old(events)@.len(),
        final(parents)@.len() >= 1,
        final(parents)@[0] == kind,
        forward_parent is None ==> final(events)@ == old(events)@ && final(parents)@.len() == 1,
        cert@ ==> final(events)@ == walked(orig@, eff@, i as int, orig@.len() as int)
            && final(parents)@.len() == heads_le(orig@, eff@, orig@.len(), i as int),
)]
pub(crate) fn collect_parents(
    events: &mut [Event],
    i: usize,
    kind: SyntaxKind,
    forward_parent: Option<u32>,
    parents: &mut Vec<SyntaxKind>,
) {
    proof_decl! { let ghost ev = orig@; }
    proof_decl! { let ghost ef = eff@; }
    proof_decl! { let ghost n = ev.len() as int; }
    proof_decl! { let ghost hi = i as int; }
    parents.clear();
    parents.push(kind);
    let mut at = i;
    let mut fp = forward_parent;
    proof_decl! { let ghost mut h = i as int; }
    proof! {
        if cert@ {
            lemma_cert_basics(ev, ef, START_CAP as int);
            lemma_heads_before(ev, ef, START_CAP as int, hi);
            assert(heads_le(ev, ef, (hi + 1) as nat, hi) == 1);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            events@.len() == old(events)@.len(),
            parents@.len() >= 1,
            parents@[0] == kind,
            forward_parent is None ==> fp is None && events@ == old(events)@ && parents@.len()
                == 1,
            cert@ ==> {
                &&& certified(ev, ef, START_CAP as int)
                &&& n == events@.len()
                &&& hi <= h < n
                &&& ev[h] is Start
                &&& ef[h] == hi
                &&& events@ == walked(ev, ef, hi, h)
                &&& parents@.len() == heads_le(ev, ef, (h + 1) as nat, hi)
                &&& forall|s: int|
                    0 <= s < h && (#[trigger] ev[s]) is Start && ef[s] == hi ==> record::fp(ev[s]) is Some
                        && target(ev, s) <= h
                &&& fp is Some ==> at == h && fp == record::fp(ev[h])
                &&& fp is None ==> record::fp(ev[h]) is None || ev[target(ev, h)] is Tombstone
            },
        decreases starts(events@) + if fp is Some {
            1nat
        } else {
            0
        },
    ))]
    while fp.is_some() {
        let distance = fp.unwrap_or(0);
        proof! {
            if cert@ {
                lemma_cert_basics(ev, ef, START_CAP as int);
                lemma_cert_ptr(ev, ef, START_CAP as int, h);
            }
        }
        fp = None;
        // Past the end (or past `usize::MAX`) there is no event to forward to.
        if let Some(to) = at.checked_add(distance as usize) {
            at = to;
            if at < events.len() {
                proof_decl! { let ghost before = events@; }
                let event = std::mem::replace(&mut events[at], Event::Tombstone);
                proof! {
                    lemma_starts_update(before, at as int, Event::Tombstone);
                }
                if let Event::Start {
                    kind,
                    forward_parent,
                } = event
                {
                    parents.push(kind);
                    fp = forward_parent;
                    proof! {
                        if cert@ {
                            let t = at as int;
                            assert forall|u: int| h < u < t implies !((#[trigger] ev[u]) is Start && ef[u] == hi) by {
                                lemma_chain_gap(ev, ef, START_CAP as int, hi, h, t, u);
                            }
                            lemma_heads_gap(ev, ef, (h + 1) as nat, t as nat, hi);
                            assert(events@ =~= walked(ev, ef, hi, t));
                            h = t;
                        }
                    };
                }
            }
        }
    }
    proof! {
        if cert@ {
            assert(fp is None);
            lemma_cert_basics(ev, ef, START_CAP as int);
            assert forall|u: int| h < u < n implies !((#[trigger] ev[u]) is Start && ef[u] == hi) by {
                lemma_chain_gap(ev, ef, START_CAP as int, hi, h, n, u);
            }
            lemma_heads_gap(ev, ef, (h + 1) as nat, n as nat, hi);
            assert(walked(ev, ef, hi, h) =~= walked(ev, ef, hi, n));
        }
    };
}

/// Emits the trivia at `next`.
#[verus_spec(
    requires
        old(builder).wf(),
        *old(next) <= lexeme_count(*input),
        token_texts(old(builder).ops()) == lexeme_texts(*input, *old(next) as nat),
    ensures
        final(builder).wf(),
        *old(next) <= *final(next) <= lexeme_count(*input),
        token_texts(final(builder).ops()) == lexeme_texts(*input, *final(next) as nat),
        run(final(builder).ops()).parents == run(old(builder).ops()).parents,
)]
fn flush_trivia<'s>(builder: &mut Builder<'s>, input: &Input<'s>, next: &mut usize) {
    proof_decl! { let ghost count = lexeme_count(*input); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            count == lexeme_count(*input),
            builder.wf(),
            *old(next) <= *next <= count,
            token_texts(builder.ops()) == lexeme_texts(*input, *next as nat),
            run(builder.ops()).parents == run(old(builder).ops()).parents,
        decreases count - *next,
    ))]
    while let Some((kind, text)) = input.trivia(*next) {
        builder.token(kind, text);
        *next += 1;
    }
}

/// What is left when the root closes: trivia, and tokens the grammar left
/// unconsumed (in an error node, so the tree stays lossless). Whether that
/// error node was needed.
#[verus_spec(
    requires
        old(builder).wf(),
        *old(next) <= lexeme_count(*input),
        token_texts(old(builder).ops()) == lexeme_texts(*input, *old(next) as nat),
    ensures
        final(builder).wf(),
        *final(next) == lexeme_count(*input),
        token_texts(final(builder).ops()) == lexeme_texts(*input, *final(next) as nat),
        run(final(builder).ops()).parents == run(old(builder).ops()).parents,
)]
fn flush_rest<'s>(builder: &mut Builder<'s>, input: &Input<'s>, next: &mut usize) -> bool {
    flush_trivia(builder, input, next);
    let count = input.len();
    if *next < count {
        proof_decl! { let ghost outer = run(builder.ops()).parents; }
        builder.start_node(input.error_kind());
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                count == lexeme_count(*input),
                builder.wf(),
                *next <= count,
                token_texts(builder.ops()) == lexeme_texts(*input, *next as nat),
                run(builder.ops()).parents.len() == outer.len() + 1,
                run(builder.ops()).parents.drop_last() == outer,
            decreases count - *next,
        ))]
        while *next < count {
            builder.token(input.kind_at(*next), input.text_at(*next));
            *next += 1;
        }
        builder.finish_node();
        return true;
    }
    false
}

/// Offset 0: where the first token starts.
#[verus_verify(external_body)]
fn origin() -> TextSize {
    TextSize::from(0)
}

/// An empty node of `kind`.
#[verus_verify(external_body)]
fn empty_node(kind: SyntaxKind) -> GreenNode {
    GreenNode::new(kind, [])
}

/// Records the grammar's error, in the gap before lexeme `next`, within the
/// open nodes.
#[verus_verify(external_body)]
#[expect(
    clippy::too_many_arguments,
    reason = "an event's fields and where it sits"
)]
#[verus_spec(ensures kinds_of(final(errors)@) == kinds_of(old(errors)@).push(kind))]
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
#[verus_verify(external_body)]
#[verus_spec(ensures final(errors)@.len() == old(errors)@.len() + 1)]
fn push_too_deep(
    errors: &mut Vec<SyntaxError>,
    max_tree_depth: usize,
    input: &Input<'_>,
    next: usize,
    last_end: TextSize,
    kinds: &[SyntaxKind],
) {
    errors.push(too_deep(
        max_tree_depth,
        gap(input, next, last_end),
        kinds.to_vec(),
    ));
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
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

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExParse(Parse);

/// The kind of a syntax error: its `kind`. Trusted, with the error opaque.
pub uninterp spec fn error_kind(e: SyntaxError) -> ErrorKind;

/// The kinds of a parse's errors, in order.
pub open spec fn kinds_of(errors: Seq<SyntaxError>) -> Seq<ErrorKind> {
    errors.map_values(|e: SyntaxError| error_kind(e))
}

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

/// The deepest tree a replay limited to `max_tree_depth` nodes makes: a root
/// and the error node of its unconsumed tokens at least, and the error node
/// of a repair around it.
pub open spec fn deepest_tree(max_tree_depth: int) -> int {
    if max_tree_depth > 2 {
        max_tree_depth + 1
    } else {
        3
    }
}

#[expect(
    clippy::elidable_lifetime_names,
    reason = "the type invariant of Verus matches the impl's generics"
)]
impl<'s> Replay<'s> {
    /// The deepest the builder nests.
    closed spec fn limit(&self) -> usize {
        self.limit
    }

    /// Whether a repair opened an error node around the tree.
    closed spec fn is_wrapped(&self) -> bool {
        self.wrapped
    }

    /// How many error nodes repairs opened around the tree.
    spec fn wraps(&self) -> int {
        if self.is_wrapped() {
            1
        } else {
            0
        }
    }

    /// The error node around the tree is still open: it closes only at the
    /// end, so no second one opens.
    closed spec fn held(&self) -> bool {
        self.wrapped ==> self.open@.len() > 0
    }

    /// The nodes open.
    closed spec fn open_len(&self) -> nat {
        self.open@.len()
    }

    /// The builder has emitted `input`'s lexemes before `next`, in order,
    /// and all of them once the root closed; `depth` counts the nodes it
    /// opened, never past `limit`, and `deepest` is past it by the error
    /// nodes of the repairs alone; with none open, the builder holds the
    /// root once it started, and nothing before.
    closed spec fn inv(&self, input: Input<'s>) -> bool {
        let plain = run(self.builder.ops());
        &&& self.builder.wf()
        &&& self.next <= lexeme_count(input)
        &&& token_texts(self.builder.ops()) == lexeme_texts(input, self.next as nat)
        &&& self.depth == opened(self.open@)
        &&& self.depth <= self.limit
        &&& self.depth <= self.deepest
        &&& self.deepest <= (if self.limit > 2 {
            self.limit as int
        } else {
            2
        }) + self.wraps()
        &&& 1 <= self.limit
        &&& !self.rooted ==> self.open@.len() == 0 && self.deepest == 0 && !self.wrapped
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
        let (green, _, repaired, _) = replay(input, events, &mut errors, MAX_TREE_DEPTH);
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

    /// How deep `green` nests, read from the tree itself.
    fn measured(green: &GreenNode) -> usize {
        let mut deepest = 0;
        let mut level = vec![rowan::SyntaxNode::<crate::tests::Raw>::new_root(
            green.clone(),
        )];
        while !level.is_empty() {
            deepest += 1;
            level = level.iter().flat_map(rowan::SyntaxNode::children).collect();
        }
        deepest
    }

    #[test]
    fn the_depth_counts_the_error_nodes_of_the_repairs() {
        let token = || Event::Token { kind: WORD };
        let close = || Event::Finish;
        for (source, events, depth) in [
            // One balanced root, and no events at all.
            ("a", vec![start(ROOT), token(), close()], 1),
            ("a", vec![], 2),
            ("", vec![], 1),
            // Tokens left when the root closes: an error node inside it.
            ("ab", vec![start(ROOT), token(), close()], 2),
            // ... no deeper than what the root holds already.
            (
                "ab",
                vec![
                    start(ROOT),
                    start(ROOT),
                    start(ROOT),
                    token(),
                    close(),
                    close(),
                    close(),
                ],
                3,
            ),
            // A stray token, or a second root, after a closed root.
            ("a", vec![start(ROOT), token(), close(), token()], 2),
            ("ab", vec![start(ROOT), token(), close(), token()], 3),
            (
                "a",
                vec![start(ROOT), token(), close(), start(ROOT), close()],
                2,
            ),
            // Before the root: the error node is around nothing yet.
            ("ab", vec![token(), start(ROOT), token(), close()], 2),
        ] {
            let parse = build(&input(source), events.clone());
            assert_eq!(parse.green.to_string(), source, "{events:?}");
            assert_eq!(parse.depth, depth, "{source:?} {events:?}");
            assert_eq!(measured(&parse.green), depth, "{source:?} {events:?}");
        }
    }

    #[test]
    fn stray_closes_never_nest_the_tree_past_the_limit() {
        // Each pair closed the error node of the repair before it, so the
        // next token opened another around it.
        let input = input("abcdefgh");
        let events: Vec<Event> = (0..8)
            .flat_map(|_| [Event::Token { kind: WORD }, Event::Finish])
            .collect();
        let (tree, fixed) = repaired(&input, events.clone());
        assert!(fixed);
        assert_eq!(tree.lines().next(), Some("3@0..8"));
        assert_eq!(tree.lines().count(), 9, "{tree}");
        assert_eq!(build(&input, events).depth, 1);
        // At the limit, the one error node of a repair is one more.
        let token = || Event::Token { kind: WORD };
        let mut events = vec![start(ROOT); 5];
        events.push(token());
        events.extend(vec![Event::Finish; 5]);
        events.extend([token(), Event::Finish, token()]);
        let parse = build_with_limit(&input, events, 3);
        assert_eq!((parse.depth, measured(&parse.green)), (4, 4));
    }

    #[test]
    fn one_balanced_root_takes_no_repair() {
        let input = input("ab");
        let token = || Event::Token { kind: WORD };
        let events = vec![start(ROOT), token(), token(), Event::Finish];
        let before = thread_repairs();
        let parse = build(&input, events.clone());
        assert_eq!(parse.green.to_string(), "ab");
        assert!(!repaired(&input, events).1);
        assert_eq!(thread_repairs(), before);
    }

    #[test]
    fn build_counts_its_repairs() {
        let input = input("a");
        let before = thread_repairs();
        let parse = build(&input, vec![Event::Token { kind: WORD }]);
        assert_eq!(parse.green.to_string(), "a");
        assert_eq!(thread_repairs(), before + 1);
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

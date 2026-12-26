//! The [`Parser`] a grammar drives, its [`Marker`]s and the [`Event`]s it
//! records.
//!
//! Proved (docs/internal/proofs.md): what each call does to the [`Cursor`] a
//! grammar's proof reads (the tokens, where the parser is, the errors it
//! recorded), so that a language can prove its parser accepts exactly its
//! grammar, but for a parse that hits a limit, whose errors say so.

use crate::fuel::Tank;
#[cfg(verus_keep_ghost)]
use crate::input::{Tok, eof_of, kind_in, max_depth_of, range_in, text_in, tokens_of, touching};
use crate::record::{NONE, Precede, Recorder};
#[cfg(verus_keep_ghost)]
use crate::record::{errors_in, replayable};
use crate::tree::note_repair;
use crate::{Input, TokenKind, TokenSet};
use rowan::{SyntaxKind, TextRange};
use vstd::prelude::*;

/// Why the toolkit itself recorded an error (the grammar's own errors are
/// [`ErrorKind::Syntax`]): a language maps these to its diagnostic codes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    /// The grammar's error (`expect`, `error`, `err_*`).
    Syntax,
    /// Nesting went past [`Grammar::max_depth`](crate::Grammar::max_depth),
    /// or the tree would have gone past [`TREE_BUDGET`] nodes first (a level
    /// that opens many nodes: a call in an operand of each precedence); the
    /// rest of the input is one error node. The message says which.
    TooDeep {
        /// The limit hit: `max_depth` levels, or [`TREE_BUDGET`] nodes.
        limit: u32,
    },
    /// The tree went past [`MAX_TREE_DEPTH`](crate::MAX_TREE_DEPTH) nodes;
    /// the nodes past it are flattened into the node at the limit, their
    /// tokens kept. Only events built by hand reach it: the events a
    /// [`Parser`] records never do (proved), since [`Parser::start`] and
    /// [`CompletedMarker::precede`] stop at their budgets first.
    TreeTooDeep {
        /// The depth at which nodes were flattened ([`MAX_TREE_DEPTH`](crate::MAX_TREE_DEPTH)).
        limit: u32,
    },
    /// The grammar looked ahead without consuming until its fuel ran out: an
    /// engine bug (a loop that never advances). The rest of the input is one
    /// error node, and [`repairs`](crate::repairs) counts the parse.
    Stalled,
    /// Never recorded: [`build`](crate::build) is total (proved), and repairs
    /// events that are not one root node instead of falling back with this
    /// error ([`repairs`](crate::repairs) counts them). Kept so code that
    /// matches on the kinds still compiles.
    Unbalanced,
}

/// What a grammar function records; [`build`](crate::build) replays them
/// into a tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    /// A node starts. `forward_parent` is the distance to the event of a
    /// node that [`CompletedMarker::precede`] opened around this one.
    Start {
        /// The node's kind.
        kind: SyntaxKind,
        /// The node that encloses this one, opened later.
        forward_parent: Option<u32>,
    },
    /// The next significant token, as `kind` (a grammar may reclassify it).
    Token {
        /// The kind it takes in the tree.
        kind: SyntaxKind,
    },
    /// The innermost open node ends.
    Finish,
    /// A syntax error before the next token.
    Error {
        /// Who recorded it.
        kind: ErrorKind,
        /// What went wrong, as the diagnostic says it.
        message: String,
        /// The kinds the parser looked for there.
        expected: TokenSet,
        /// Whether `message` itself says what was expected there
        /// ([`Parser::expected`]): a caller that adds the expected set to a
        /// message (`; expected a name, or (`) leaves this one as it is.
        says_expected: bool,
    },
    /// A marker never completed, or one moved by `precede`.
    Tombstone,
}

/// Lookups without progress before the parser stops: a grammar loop that
/// never consumes ends with [`ErrorKind::Stalled`] instead of hanging. Far
/// above what unwinding the deepest legitimate nesting at end of input costs.
#[verus_verify]
const FUEL: u32 = 1 << 24;

/// The deepest tree [`Parser::enter`] and [`CompletedMarker::precede`] let a
/// grammar build, in nodes: [`MAX_TREE_DEPTH`](crate::MAX_TREE_DEPTH) less
/// room for the few nodes a level opens before its next `enter`, and for the
/// error node. A level is charged the nodes it opens, so a grammar whose
/// levels open many nodes ends in one [`ErrorKind::TooDeep`], never in
/// [`ErrorKind::TreeTooDeep`]: the floor `max_depth` promises holds for
/// parenthesised nesting, and a shape that opens more nodes a level stops
/// earlier, cleanly (#1427).
#[verus_verify]
pub const TREE_BUDGET: usize = crate::MAX_TREE_DEPTH - 64;

/// The message of [`ErrorKind::Stalled`].
const STALLED: &str =
    "the parser stopped making progress here (an engine bug: please report this query)";

/// [`STALLED`], as an event holds it.
#[cold]
#[verus_verify(external_body)]
fn stalled_message() -> String {
    STALLED.to_owned()
}

/// The message of a [`ErrorKind::TooDeep`] at `max_depth` levels.
#[cold]
#[verus_verify(external_body)]
fn levels_message(limit: u32) -> String {
    format!("nesting deeper than {limit} levels")
}

/// The message of a [`ErrorKind::TooDeep`] at [`TREE_BUDGET`] nodes, and that
/// limit.
#[cold]
#[verus_verify(external_body)]
fn nodes_message() -> (u32, String) {
    let limit = u32::try_from(TREE_BUDGET).unwrap_or(u32::MAX);
    let message = format!("nesting deeper than the syntax tree allows ({limit} nodes)");
    (limit, message)
}

/// The most tokens [`usual_events`] makes room for: a parse of more grows its
/// list, which then costs little a token, and a huge input reserves no memory
/// it may not use.
#[verus_verify]
const ROOMY: usize = 4096;

/// Room for the events of a parse of `tokens` tokens. Four a token hold the
/// parse of about half of Datadog's published queries, and one doubling the
/// others: each token, the nodes around it, and the markers abandoned where a
/// grammar tried a node.
#[verus_spec(r =>
    ensures
        tokens <= ROOMY ==> r == 4 * tokens,
        tokens >= ROOMY ==> r == 4 * ROOMY,
)]
fn usual_events(tokens: usize) -> usize {
    4 * tokens.min(ROOMY)
}

/// "expected *what*", in one allocation of its size.
#[verus_verify(external_body)]
fn expected_message(what: &str) -> String {
    ["expected ", what].concat()
}

/// The text of a message.
#[inline]
#[verus_verify(external_body)]
fn text_of(message: impl Into<String>) -> String {
    message.into()
}

/// A grammar's cursor over an [`Input`]: lookahead, consumption, markers,
/// errors with the expected set, the nesting guard and the fuel guard.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug)]
pub struct Parser<'i> {
    input: &'i Input<'i>,
    pos: usize,
    /// The events and the open nodes (proved: the tree they make never
    /// nests past [`MAX_TREE_DEPTH`](crate::MAX_TREE_DEPTH)).
    rec: Recorder,
    expected: TokenSet,
    /// The fuel guard ([`Tank`]): a look-up burns a unit, a token consumed
    /// refills it.
    fuel: Tank,
    stall_reported: bool,
    depth: u32,
    poisoned: bool,
}

#[verus_verify]
impl<'i> Parser<'i> {
    /// A parser at the start of `input`.
    #[verus_spec(r =>
        ensures
            r.wf(),
            r@.toks == tokens_of(*input),
            r@.eof == eof_of(*input),
            r@.max_depth == max_depth_of(*input),
            r@.pos == 0,
            r@.depth == 0,
            !r@.halted,
            r@.errors == Seq::<ErrorKind>::empty(),
    )]
    pub fn new(input: &'i Input<'i>) -> Self {
        Self::with_fuel(input, FUEL)
    }

    /// A parser that stops after `fuel` lookups without progress (the default
    /// is 2²⁴): for tests of a grammar's loops.
    #[verus_spec(r =>
        ensures
            r.wf(),
            r@.toks == tokens_of(*input),
            r@.eof == eof_of(*input),
            r@.max_depth == max_depth_of(*input),
            r@.pos == 0,
            r@.depth == 0,
            !r@.halted,
            r@.errors == Seq::<ErrorKind>::empty(),
    )]
    pub fn with_fuel(input: &'i Input<'i>, fuel: u32) -> Self {
        // Read for the invariant too: how many tokens there are fits in a `usize`.
        let tokens = input.token_count();
        Self {
            input,
            pos: 0,
            rec: Recorder::with_room(usual_events(tokens)),
            expected: TokenSet::empty(),
            fuel: Tank::new(fuel),
            stall_reported: false,
            depth: 0,
            poisoned: false,
        }
    }

    /// The kind of the `n`th significant token ahead; end of input past the
    /// last one, and once the parser has stalled.
    #[verus_spec(r =>
        requires
            self.wf(),
            n <= 0xffff || self@.pos + n <= self@.toks.len(),
        ensures
            r == self@.kind(n as int) || self@.stalls && r == self@.eof,
            self@.halted ==> r == self@.eof,
    )]
    pub fn nth(&self, n: usize) -> SyntaxKind {
        if !self.look() {
            return self.input.eof();
        }
        self.input.kind_after(self.pos, n)
    }

    /// The kind of the current token.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r == self@.kind(0) || self@.stalls && r == self@.eof,
            self@.halted ==> r == self@.eof,
    )]
    pub fn current(&self) -> SyntaxKind {
        self.nth(0)
    }

    /// The text of the `n`th significant token ahead (`""` past the last):
    /// for contextual keywords, which a language lexes as words.
    #[verus_spec(r =>
        requires
            self.wf(),
            n <= 0xffff || self@.pos + n <= self@.toks.len(),
        ensures
            r@ == self@.text(n as int) || self@.stalls,
    )]
    pub fn nth_text(&self, n: usize) -> &'i str {
        if self.stalled() {
            return "";
        }
        self.input.text_after(self.pos, n)
    }

    /// The text of the current token.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r@ == self@.text(0) || self@.stalls,
    )]
    pub fn current_text(&self) -> &'i str {
        self.nth_text(0)
    }

    /// Where the current token is; `None` at end of input, and once the
    /// parser has stalled (as [`Parser::nth`]).
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r == self@.range(0) || self@.stalls,
    )]
    pub fn current_range(&self) -> Option<TextRange> {
        self.nth_range(0)
    }

    /// Where the `n`th significant token ahead is; `None` past the last one,
    /// and once the parser has stalled. With [`Parser::nth`] it lets a
    /// grammar read layout the kinds do not carry: whether two tokens touch
    /// (`nth_range(0)` ends where `nth_range(1)` starts) or what follows a
    /// keyword in the source (a context keyword, Kibana's trailing `or`).
    #[verus_spec(r =>
        requires
            self.wf(),
            n <= 0xffff || self@.pos + n <= self@.toks.len(),
        ensures
            r == self@.range(n as int) || self@.stalls,
    )]
    pub fn nth_range(&self, n: usize) -> Option<TextRange> {
        // Look-ahead like `nth`: it burns fuel, so a loop that only reads
        // ranges stalls instead of hanging.
        if !self.look() {
            return None;
        }
        self.input.range_after(self.pos, n)
    }

    /// Whether nothing is between the `n`th significant token ahead and the
    /// one after it: a grammar that glues what touches asks this.
    #[verus_spec(r =>
        requires
            self.wf(),
            n < 0xffff,
        ensures
            r ==> !self@.halted && self@.touching(n as int),
            !r ==> self@.stalls || !self@.touching(n as int),
    )]
    pub fn touches(&self, n: usize) -> bool {
        self.look() && self.input.touching_after(self.pos, n)
    }

    /// Whether nothing is between the current token and the one before it.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r ==> !self@.halted && self@.touching(-1),
            !r ==> self@.stalls || !self@.touching(-1),
    )]
    pub fn touches_previous(&self) -> bool {
        self.pos > 0 && self.look() && self.input.touching_after(self.pos - 1, 0)
    }

    /// The kind of the token before the current one; end of input at the first
    /// token, and once the parser has stalled.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r == self@.kind(-1) || self@.stalls && r == self@.eof,
            self@.halted ==> r == self@.eof,
    )]
    pub fn previous(&self) -> SyntaxKind {
        if self.pos == 0 || !self.look() {
            return self.input.eof();
        }
        self.input.kind_after(self.pos - 1, 0)
    }

    /// The source text, for a grammar that must look past the tokens (the
    /// byte after a keyword) with [`Parser::nth_range`].
    #[verus_verify(external_body)]
    pub fn source(&self) -> &'i str {
        self.input.source()
    }

    /// Whether the current token is `kind`; a miss adds `kind` to the
    /// expected set of the next error. A kind no [`TokenSet`] holds (a node
    /// kind: [`TokenKind::new`]) is compared and never expected.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.quiet(old(self)@),
            r == (old(self)@.kind(0) == kind) || final(self)@.halted,
            r ==> kind == old(self)@.eof || final(self)@.on(kind),
    )]
    pub fn at(&mut self, kind: SyntaxKind) -> bool {
        match TokenKind::new(kind) {
            Some(token) => self.at_set(TokenSet::empty().with(token)),
            None => self.peek().0 == kind.0,
        }
    }

    /// Whether the current token is in `set` (recorded as [`Parser::at`]).
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.quiet(old(self)@),
            r == set@.contains(old(self)@.kind(0).0) || final(self)@.halted,
            r ==> set@.contains(old(self)@.eof.0) || !final(self)@.halted && old(self)@.pos
                < old(self)@.toks.len() && set@.contains(old(self)@.kind(0).0),
    )]
    pub fn at_set(&mut self, set: TokenSet) -> bool {
        self.expected = self.expected.union(set);
        set.contains(self.peek())
    }

    /// The kind of the current token, as [`Parser::current`]. A look-up that
    /// finds no fuel is recorded there and then, so an answer is the token's
    /// or the parser has [`Cursor::halted`].
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.quiet(old(self)@),
            if final(self)@.halted {
                r == old(self)@.eof
            } else {
                r == old(self)@.kind(0)
            },
    )]
    #[inline]
    fn peek(&mut self) -> SyntaxKind {
        if !self.look() {
            self.halt();
            return self.input.eof();
        }
        self.input.kind_after(self.pos, 0)
    }

    /// How many significant tokens are consumed: the index of the current one.
    #[verus_spec(r => ensures r == self@.pos)]
    pub fn position(&self) -> usize {
        self.pos
    }

    /// Whether the input is consumed.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            r == (self@.kind(0) == self@.eof) || self@.stalls && r,
            !r ==> !self@.halted && self@.pos < self@.toks.len(),
    )]
    pub fn at_eof(&self) -> bool {
        self.current().0 == self.input.eof().0
    }

    /// Consumes the current token as it was lexed.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.bumped(old(self)@),
    )]
    pub fn bump(&mut self) {
        let kind = self.current();
        self.bump_as(kind);
    }

    /// Consumes the current token as `kind` (a keyword read as a word).
    /// Nothing at end of input, or once the parser has stalled.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.bumped(old(self)@),
    )]
    pub fn bump_as(&mut self, kind: SyntaxKind) {
        if self.check_stall() || self.pos >= self.input.token_count() {
            return;
        }
        self.rec.token(kind);
        self.pos += 1;
        self.expected = TokenSet::empty();
        self.fuel.progress();
    }

    /// Consumes the current token if it is `kind`.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r == (old(self)@.kind(0) == kind) || final(self)@.halted,
            !r ==> final(self)@.quiet(old(self)@),
            r ==> final(self)@.bumped(old(self)@) && (kind == old(self)@.eof || old(self)@.on(kind)),
    )]
    pub fn eat(&mut self, kind: SyntaxKind) -> bool {
        let found = self.at(kind);
        if found {
            self.bump();
        }
        found
    }

    /// Consumes `kind`, or records `message` without consuming.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r == (old(self)@.kind(0) == kind) || final(self)@.halted,
            !r ==> final(self)@.erred(old(self)@),
            r ==> final(self)@.bumped(old(self)@) && (kind == old(self)@.eof || old(self)@.on(kind)),
    )]
    pub fn expect(&mut self, kind: SyntaxKind, message: impl Into<String>) -> bool {
        let found = self.eat(kind);
        if !found {
            self.error(message);
        }
        found
    }

    /// Records an error before the current token, with the expected set.
    /// After the nesting or fuel guard has fired, errors are dropped: one is
    /// enough.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.erred(old(self)@),
    )]
    pub fn error(&mut self, message: impl Into<String>) {
        self.check_stall();
        self.push_error(ErrorKind::Syntax, text_of(message), false);
    }

    /// Records an error whose message already says what to write instead, as
    /// [`Parser::error`] does: the expected set would only blur it
    /// ([`SyntaxError::says_expected`](crate::SyntaxError)).
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.erred(old(self)@),
    )]
    pub fn error_with_advice(&mut self, message: impl Into<String>) {
        self.check_stall();
        self.push_error(ErrorKind::Syntax, text_of(message), true);
    }

    /// Records the error "expected *what*" before the current token, as
    /// [`Parser::error`] does, and marks it as one whose message says what
    /// was expected ([`SyntaxError::says_expected`](crate::SyntaxError)).
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.erred(old(self)@),
    )]
    pub fn expected(&mut self, what: &str) {
        self.check_stall();
        self.push_error(ErrorKind::Syntax, expected_message(what), true);
    }

    /// Records an error and wraps the current token in an error node.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.follows(old(self)@),
            final(self)@.failed(),
            final(self)@.grew(old(self)@),
            final(self)@.advanced(old(self)@),
            final(self)@.depth == old(self)@.depth,
    )]
    pub fn err_and_bump(&mut self, message: impl Into<String>) {
        let m = self.start();
        self.error(message);
        self.bump();
        m.complete(self, self.input.error_kind());
    }

    /// Records an error; wraps the current token in an error node unless it
    /// is in `recovery`, where an enclosing rule takes over.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.follows(old(self)@),
            final(self)@.failed(),
            final(self)@.grew(old(self)@),
            final(self)@.depth == old(self)@.depth,
            final(self)@.advanced(old(self)@) || old(self)@.kind(0) == old(self)@.eof
                || recovery@.contains(old(self)@.kind(0).0) || final(self)@.cut(),
    )]
    pub fn err_recover(&mut self, message: impl Into<String>, recovery: TokenSet) {
        if self.at_eof() || recovery.contains(self.current()) {
            self.error(message);
        } else {
            self.err_and_bump(message);
        }
    }

    /// Records an error and wraps the tokens up to one in `stop` (or the end)
    /// in an error node.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.follows(old(self)@),
            final(self)@.failed(),
            final(self)@.grew(old(self)@),
            final(self)@.depth == old(self)@.depth,
            final(self)@.kind(0) == old(self)@.eof || stop@.contains(final(self)@.kind(0).0)
                || final(self)@.halted,
    )]
    pub fn err_until(&mut self, message: impl Into<String>, stop: TokenSet) {
        let m = self.start();
        self.error(message);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self@.follows(old(self)@),
                self@.failed(),
                self@.grew(old(self)@),
                self@.depth == old(self)@.depth,
            ensures
                self.wf(),
                self@.follows(old(self)@),
                self@.failed(),
                self@.grew(old(self)@),
                self@.depth == old(self)@.depth,
                self@.kind(0) == old(self)@.eof || stop@.contains(self@.kind(0).0)
                    || self@.halted,
            decreases self@.left(),
        ))]
        loop {
            let kind = self.peek();
            if kind.0 == self.input.eof().0 || stop.contains(kind) {
                break;
            }
            self.bump();
        }
        m.complete(self, self.input.error_kind());
    }

    /// Opens a node.
    ///
    /// A level opens few nodes before its next [`Parser::enter`]; the
    /// headroom of [`TREE_BUDGET`] assumes under 64 (the grammars open at most
    /// 9). Past it (a grammar's bug) nothing opens: the parse ends in one
    /// [`ErrorKind::TooDeep`], and [`repairs`](crate::repairs) counts it.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.opened(old(self)@),
    )]
    pub fn start(&mut self) -> Marker {
        self.check_stall();
        let pos = self.rec.start();
        if pos == NONE && !self.poisoned {
            note_repair();
            self.too_many_nodes();
        }
        Marker { pos, armed: true }
    }

    /// One level deeper. Past `max_depth` it records one error, wraps the
    /// rest of the input in an error node, and returns `false`: the caller
    /// returns at once without [`Parser::exit`]. The rules above it unwind
    /// as usual; whether they call `exit` makes no difference, since the
    /// input is consumed and the parser records nothing more.
    ///
    /// It bounds the grammar's recursion. A loop that wraps a node in a new
    /// one ([`CompletedMarker::precede`]) nests the tree without recursing:
    /// [`build`](crate::build) bounds that at
    /// [`MAX_TREE_DEPTH`](crate::MAX_TREE_DEPTH).
    ///
    /// A level is also charged the tree nodes open above it: past
    /// [`TREE_BUDGET`] it is the same one error, naming that limit.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.follows(old(self)@),
            r ==> final(self)@.pos == old(self)@.pos && final(self)@.kept(old(self)@),
            r ==> final(self)@.depth <= old(self)@.max_depth,
            r ==> final(self)@.depth == old(self)@.depth + 1,
            !r ==> final(self)@.cut() && final(self)@.ended(),
    )]
    pub fn enter(&mut self) -> bool {
        self.check_stall();
        let limit = self.input.max_depth();
        let full = self.depth >= limit;
        self.depth = self.depth.saturating_add(1);
        if full {
            self.too_deep(limit, levels_message(limit));
            return false;
        }
        if self.rec.open_nodes() >= TREE_BUDGET {
            self.too_many_nodes();
            return false;
        }
        true
    }

    /// Stops the parse: one [`ErrorKind::TooDeep`] error and the rest of the
    /// input in an error node.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.follows(old(self)@),
            final(self)@.depth == old(self)@.depth,
            final(self)@.ended(),
            limited(final(self)@.errors),
    )]
    fn too_deep(&mut self, limit: u32, message: String) {
        if self.poisoned {
            return;
        }
        // The error node; past the open nodes' cap the rest goes into the
        // node open instead.
        let pos = self.rec.start();
        self.push_error(ErrorKind::TooDeep { limit }, message, false);
        proof! { lemma_limited_push(old(self)@.errors, ErrorKind::TooDeep { limit }); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self@.follows(old(self)@),
                self@.depth == old(self)@.depth,
                limited(self@.errors),
            ensures
                self@.ended(),
            decreases self@.left(),
        ))]
        while !self.check_stall() && self.pos < self.input.token_count() {
            self.bump();
        }
        let _ = self.rec.complete(pos, self.input.error_kind());
        self.poisoned = true;
    }

    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.follows(old(self)@),
            final(self)@.depth == old(self)@.depth,
            final(self)@.ended(),
            limited(final(self)@.errors),
    )]
    fn too_many_nodes(&mut self) {
        let (limit, message) = nodes_message();
        self.too_deep(limit, message);
    }

    /// One level up, after an [`Parser::enter`] that returned `true`.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.follows(old(self)@),
            final(self)@.pos == old(self)@.pos,
            final(self)@.errors == old(self)@.errors,
            final(self)@.halted == old(self)@.halted,
            final(self)@.depth == if old(self)@.depth > 0 {
                old(self)@.depth - 1
            } else {
                0
            },
    )]
    pub fn exit(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    /// Whether the fuel guard has fired.
    #[verus_spec(r => requires self.wf(), ensures r ==> self@.stalls)]
    pub fn stalled(&self) -> bool {
        self.fuel.stalled()
    }

    /// One look-up's fuel: `false` once it has run out, and on every look-up
    /// after.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            !r ==> self@.stalls,
            self@.halted ==> !r,
    )]
    fn look(&self) -> bool {
        !self.stall_reported && self.fuel.look()
    }

    /// The events, for [`build`](crate::build). A parse that stalled (a
    /// grammar loop that never consumes) is counted in
    /// [`repairs`](crate::repairs); its diagnostic is in the events, unless a
    /// limit had stopped the parse before.
    #[verus_spec(r =>
        requires
            self.wf(),
        ensures
            replayable(r@),
            !self@.stalls ==> errors_in(r@) == self@.errors,
            errors_in(r@).len() > 0 <==> self@.failed() || self@.stalls,
            limited(errors_in(r@)) <==> self@.cut(),
    )]
    pub fn finish(mut self) -> Vec<Event> {
        proof! { lemma_limited_push(self@.errors, ErrorKind::Stalled); }
        if self.fuel.end() {
            note_repair();
            if !self.poisoned {
                self.rec
                    .error(ErrorKind::Stalled, stalled_message(), self.expected, false);
            }
        }
        self.rec.finish()
    }

    #[verus_spec(
        requires
            old(self).wf(),
            old(self).stall_reported ==> old(self).poisoned,
        ensures
            final(self).wf(),
            final(self)@ == (Cursor { errors: final(self)@.errors, ..old(self)@ }),
            final(self).same_guards(*old(self)),
            final(self)@.errors == if old(self).poisoned {
                old(self)@.errors
            } else {
                old(self)@.errors.push(kind)
            },
    )]
    fn push_error(&mut self, kind: ErrorKind, message: String, says_expected: bool) {
        if self.poisoned {
            return;
        }
        self.rec.error(kind, message, self.expected, says_expected);
    }

    /// The first call that may record after the fuel ran out records the
    /// stall, once, and stops every later error. Whether it has run out.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@.quiet(old(self)@),
            r ==> final(self)@.halted,
            !r ==> *final(self) == *old(self) && !final(self)@.halted,
    )]
    fn check_stall(&mut self) -> bool {
        if !self.stall_reported && !self.stalled() {
            return false;
        }
        self.halt();
        true
    }

    /// Records the stall, once: the parser is at the end of the input from
    /// then on.
    #[verus_spec(
        requires
            old(self).wf(),
            old(self)@.stalls,
        ensures
            final(self).wf(),
            final(self)@.quiet(old(self)@),
            final(self)@.halted,
    )]
    #[cold]
    #[inline(never)]
    fn halt(&mut self) {
        if !self.stall_reported {
            self.push_error(ErrorKind::Stalled, stalled_message(), false);
            proof! { lemma_limited_push(old(self)@.errors, ErrorKind::Stalled); }
            self.stall_reported = true;
            self.poisoned = true;
        }
    }
}

/// An open node: [`Marker::complete`] closes it, [`Marker::abandon`] drops
/// it. Dropping it otherwise is a grammar bug, which
/// [`repairs`](crate::repairs) counts: the node is abandoned when a marker
/// opened before it closes.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug)]
#[must_use = "a node is complete()d or abandon()ed"]
pub struct Marker {
    /// Where its start event is ([`NONE`]: nothing opened).
    pos: u32,
    armed: bool,
}

#[verus_verify]
impl Marker {
    /// Closes the node as `kind`. Nodes opened after it and still open (a
    /// grammar's bug, counted in [`repairs`](crate::repairs)) are abandoned
    /// first.
    #[verus_spec(r =>
        requires
            old(p).wf(),
        ensures
            final(p).wf(),
            final(p)@.quiet(old(p)@),
            final(p)@ == old(p)@,
            r.node() == kind,
    )]
    pub fn complete(mut self, p: &mut Parser<'_>, kind: SyntaxKind) -> CompletedMarker {
        self.armed = false;
        let (pos, misused) = p.rec.complete(self.pos, kind);
        if misused {
            note_repair();
        }
        CompletedMarker { pos, kind }
    }

    /// Drops the node; its tokens belong to the enclosing one. A node
    /// [`CompletedMarker::precede`] opened lets go of the node it was to
    /// enclose, which can be preceded again.
    #[verus_spec(
        requires
            old(p).wf(),
        ensures
            final(p).wf(),
            final(p)@.quiet(old(p)@),
            final(p)@ == old(p)@,
    )]
    pub fn abandon(mut self, p: &mut Parser<'_>) {
        self.armed = false;
        if p.rec.abandon(self.pos) {
            note_repair();
        }
    }
}

impl Drop for Marker {
    fn drop(&mut self) {
        if self.armed {
            note_repair();
        }
    }
}

/// A closed node, which [`CompletedMarker::precede`] can wrap in a new one.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub struct CompletedMarker {
    pos: u32,
    kind: SyntaxKind,
}

#[verus_verify]
impl CompletedMarker {
    /// Opens a node that starts where this one does and encloses it
    /// (`a + b` after `a` is parsed).
    ///
    /// The wrap pushes this node, and any sibling completed after it, one
    /// level down: past [`TREE_BUDGET`] nodes it ends the parse with one
    /// [`ErrorKind::TooDeep`], and the marker it returns wraps nothing (an
    /// empty node after the input), so no wrap can deepen the tree past the
    /// budget. A node that cannot be wrapped (already preceded, or not a
    /// child of the innermost open node: a grammar's bug, counted in
    /// [`repairs`](crate::repairs)) is not: the marker opens a plain node.
    #[verus_spec(r =>
        requires
            old(p).wf(),
        ensures
            final(p).wf(),
            final(p)@.opened(old(p)@),
    )]
    pub fn precede(self, p: &mut Parser<'_>) -> Marker {
        match p.rec.precede(self.pos, TREE_BUDGET) {
            Precede::Opened(pos) => Marker { pos, armed: true },
            Precede::Full => {
                p.too_many_nodes();
                p.start()
            }
            Precede::Refused => {
                if self.pos != NONE {
                    note_repair();
                }
                p.start()
            }
        }
    }

    /// The node's kind.
    #[verus_spec(r => ensures r == self.node())]
    pub fn kind(self) -> SyntaxKind {
        self.kind
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

#[cfg(verus_keep_ghost)]
impl CompletedMarker {
    /// The node's kind, as [`CompletedMarker::kind`] answers it.
    pub closed spec fn node(self) -> SyntaxKind {
        self.kind
    }
}

/// What a grammar's proof reads of a [`Parser`]: the tokens, where it is and
/// the errors so far. What is added later (the nodes) goes in new fields, so
/// that a contract stated over [`Cursor::follows`] stays as it is.
#[cfg(verus_keep_ghost)]
pub ghost struct Cursor {
    /// The significant tokens.
    pub toks: Seq<Tok>,
    /// The kind past the last one.
    pub eof: SyntaxKind,
    /// The deepest nesting [`Parser::enter`] allows.
    pub max_depth: u32,
    /// How many tokens are consumed.
    pub pos: int,
    /// How many levels are entered.
    pub depth: int,
    /// The errors recorded, in order.
    pub errors: Seq<ErrorKind>,
    /// Whether the parser has reported that it ran out of fuel: it is at the
    /// end of the input from then on.
    pub halted: bool,
    /// Whether this parse runs out of fuel, now or later: from then on a
    /// look-up answers as at the end of the input. A parse that does ends with
    /// an [`ErrorKind::Stalled`], or with the [`ErrorKind::TooDeep`] that
    /// stopped it before ([`Parser::finish`]).
    pub stalls: bool,
}

/// Whether one of `errors` is a limit hit, and not the grammar's error.
pub open spec fn limited(errors: Seq<ErrorKind>) -> bool {
    exists|i: int| 0 <= i < errors.len() && !(#[trigger] errors[i] is Syntax)
}

/// One more error: a limit hit is one already, or this one.
pub proof fn lemma_limited_push(errors: Seq<ErrorKind>, kind: ErrorKind)
    ensures
        limited(errors.push(kind)) == (limited(errors) || !(kind is Syntax)),
{
    let more = errors.push(kind);
    assert(more[errors.len() as int] == kind);
    if limited(errors) {
        let i = choose|i: int| 0 <= i < errors.len() && !(#[trigger] errors[i] is Syntax);
        assert(more[i] == errors[i]);
    }
    if limited(more) {
        let i = choose|i: int| 0 <= i < more.len() && !(#[trigger] more[i] is Syntax);
        assert(i < errors.len() ==> more[i] == errors[i]);
    }
}

/// A limit hit stays one of the errors, and so does an error. A language's
/// proofs take it with `broadcast use`.
pub broadcast proof fn lemma_limited_follows(new: Cursor, old: Cursor)
    requires
        #[trigger] new.follows(old),
    ensures
        limited(old.errors) ==> limited(new.errors),
        old.cut() ==> new.cut(),
        old.failed() ==> new.failed(),
{
    if limited(old.errors) {
        let i = choose|i: int| 0 <= i < old.errors.len() && !(#[trigger] old.errors[i] is Syntax);
        assert(new.errors[i] == old.errors[i]);
    }
}

/// What follows a parse that follows another follows both.
pub broadcast proof fn lemma_follows_trans(new: Cursor, mid: Cursor, old: Cursor)
    requires
        #[trigger] new.follows(mid),
        #[trigger] mid.follows(old),
    ensures
        new.follows(old),
{
    assert(old.errors =~= new.errors.subrange(0, old.errors.len() as int)) by {
        assert forall|i: int| 0 <= i < old.errors.len() implies old.errors[i] == new.errors[i] by {
            assert(old.errors[i] == mid.errors[i]);
            assert(mid.errors[i] == new.errors[i]);
        }
    }
}

/// Where a parser is; and one that has reported a stall is cut short.
pub broadcast proof fn lemma_at(p: Parser<'_>)
    requires
        #[trigger] p.wf(),
    ensures
        0 <= p@.pos <= p@.toks.len(),
        0 <= p@.depth,
        p@.halted ==> p@.cut(),
{
}

/// How the calls of a rule add up: a language's proofs take it with
/// `broadcast use`.
#[cfg(verus_keep_ghost)]
pub broadcast group group_follows {
    lemma_limited_follows,
    lemma_follows_trans,
    lemma_at,
}

#[cfg(verus_keep_ghost)]
impl Cursor {
    /// The kind of the `n`th token ahead.
    pub open spec fn kind(self, n: int) -> SyntaxKind {
        kind_in(self.toks, self.eof, self.pos + n)
    }

    /// The text of the `n`th token ahead.
    pub open spec fn text(self, n: int) -> Seq<char> {
        text_in(self.toks, self.pos + n)
    }

    /// Where the `n`th token ahead is.
    pub open spec fn range(self, n: int) -> Option<TextRange> {
        range_in(self.toks, self.pos + n)
    }

    /// Whether nothing is between the `n`th token ahead and the one after.
    pub open spec fn touching(self, n: int) -> bool {
        touching(self.toks, self.pos + n)
    }

    /// Whether an error is recorded.
    pub open spec fn failed(self) -> bool {
        self.errors.len() > 0
    }

    /// Whether a limit cuts this parse short: its nesting, its nodes or its
    /// fuel. What it does then says nothing of the grammar. When a limit is
    /// hit is not proved: only that the errors then name one.
    pub open spec fn cut(self) -> bool {
        self.stalls || limited(self.errors)
    }

    /// Whether the current token is a `kind`, and will be read as one.
    pub open spec fn on(self, kind: SyntaxKind) -> bool {
        !self.halted && self.pos < self.toks.len() && self.kind(0) == kind
    }

    /// What is left to do: a loop that consumes a token at each turn, or
    /// stops at the end of the input, lowers it.
    pub open spec fn left(self) -> int {
        if self.halted {
            0
        } else {
            self.toks.len() - self.pos + 1
        }
    }

    /// The same parse as `old`, no earlier: what every call keeps.
    pub open spec fn follows(self, old: Cursor) -> bool {
        &&& self.toks == old.toks
        &&& self.eof == old.eof
        &&& self.max_depth == old.max_depth
        &&& self.stalls == old.stalls
        &&& old.pos <= self.pos <= self.toks.len()
        &&& old.errors.is_prefix_of(self.errors)
        &&& old.halted ==> self.halted
    }

    /// At a token, which the parser will consume.
    pub open spec fn live(self) -> bool {
        !self.halted && self.pos < self.toks.len()
    }

    /// One token past `old`, if one was left.
    pub open spec fn steps(self, old: Cursor) -> bool {
        &&& self.follows(old)
        &&& self.level(old)
        &&& old.live() ==> self.left() < old.left()
        &&& self.cut() || self.errors == old.errors && self.pos == if old.live() {
            old.pos + 1
        } else {
            old.pos
        }
    }

    /// As deep as `old`: each level a rule entered, it has left. A level kept
    /// would end a long flat query as one nested too deep.
    pub open spec fn level(self, old: Cursor) -> bool {
        self.cut() || self.depth == old.depth
    }

    /// What the parser is after reading a rule from `old`: at the `end` the
    /// grammar gives it, with no error, or with an error when the grammar has
    /// no reading. A limit that cuts the parse short leaves both open.
    pub open spec fn reads(self, old: Cursor, end: Option<int>) -> bool {
        &&& self.follows(old)
        &&& self.level(old)
        &&& self.cut() || match end {
            Some(e) => self.pos == e && self.errors == old.errors,
            None => self.errors.len() > old.errors.len(),
        }
    }

    /// An error more than `old`, or a parse cut short.
    pub open spec fn fails(self, old: Cursor) -> bool {
        self.follows(old) && self.level(old) && (self.cut() || self.errors.len() > old.errors.len())
    }

    /// The errors of `old`, or a limit hit since.
    pub open spec fn kept(self, old: Cursor) -> bool {
        self.errors == old.errors && self.halted == old.halted || limited(self.errors)
    }

    /// Nothing consumed, and no error of the grammar's.
    pub open spec fn quiet(self, old: Cursor) -> bool {
        self.follows(old) && self.kept(old) && self.pos == old.pos && self.depth == old.depth
    }

    /// A node opened: as [`Cursor::quiet`], unless the tree is full, which
    /// ends the parse.
    pub open spec fn opened(self, old: Cursor) -> bool {
        &&& self.follows(old)
        &&& self.depth == old.depth
        &&& self.pos == old.pos && self.kept(old) || limited(self.errors) && self.ended()
    }

    /// Nothing is left to consume.
    pub open spec fn ended(self) -> bool {
        self.halted || self.pos == self.toks.len()
    }

    /// Past the token `old` was at, or at the end.
    pub open spec fn advanced(self, old: Cursor) -> bool {
        self.halted || self.pos > old.pos || old.pos == old.toks.len()
    }

    /// One token consumed, if one was left.
    pub open spec fn bumped(self, old: Cursor) -> bool {
        &&& self.follows(old)
        &&& self.kept(old)
        &&& self.depth == old.depth
        &&& self.advanced(old)
        &&& self.pos <= old.pos + 1
        &&& self.pos == old.pos ==> self.halted || old.pos == old.toks.len()
    }

    /// An error more than `old`, or a limit hit.
    pub open spec fn grew(self, old: Cursor) -> bool {
        self.errors.len() > old.errors.len() || limited(self.errors)
    }

    /// Nothing consumed, and an error recorded.
    pub open spec fn erred(self, old: Cursor) -> bool {
        &&& self.follows(old)
        &&& self.pos == old.pos
        &&& self.depth == old.depth
        &&& self.failed()
        &&& self.errors == old.errors.push(ErrorKind::Syntax) || limited(self.errors)
    }
}

#[cfg(verus_keep_ghost)]
impl View for Parser<'_> {
    type V = Cursor;

    closed spec fn view(&self) -> Cursor {
        Cursor {
            toks: tokens_of(*self.input),
            eof: eof_of(*self.input),
            max_depth: max_depth_of(*self.input),
            pos: self.pos as int,
            depth: self.depth as int,
            errors: self.rec.errors(),
            halted: self.stall_reported,
            stalls: self.fuel.stalls(),
        }
    }
}

impl Parser<'_> {
    /// The tokens fit in a `usize`: what counts them does not overflow.
    pub proof fn lemma_length(&self)
        requires
            self.wf(),
        ensures
            0 <= self@.pos <= self@.toks.len() <= usize::MAX,
    {
    }

    /// The invariant: every call keeps it.
    pub closed spec fn wf(&self) -> bool {
        &&& self.rec.inv()
        &&& self.pos <= tokens_of(*self.input).len() <= usize::MAX
        &&& self.stall_reported ==> self.poisoned && self.fuel.stalls()
        &&& self.poisoned ==> limited(self.rec.errors()) && self@.ended()
    }

    /// Whether the guards that stop the errors are as in `old`.
    spec fn same_guards(self, old: Self) -> bool {
        self.poisoned == old.poisoned && self.stall_reported == old.stall_reported
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Grammar, Input, Lexeme, build, input::range};

    const WORD: SyntaxKind = SyntaxKind(1);
    const EOF: SyntaxKind = SyntaxKind(2);
    const ERROR: SyntaxKind = SyntaxKind(3);
    const ROOT: SyntaxKind = SyntaxKind(4);

    fn words(n: usize) -> (String, Vec<Lexeme>) {
        let source = "w".repeat(n);
        let lexemes = (0..n)
            .map(|i| Lexeme {
                kind: WORD,
                range: range(i, i + 1),
            })
            .collect();
        (source, lexemes)
    }

    const GRAMMAR: Grammar = Grammar {
        eof: EOF,
        error: ERROR,
        trivia: TokenSet::EMPTY,
        max_depth: 8,
    };

    /// A kind past `TokenSet::CAPACITY` (a node kind) used to panic in `at`
    /// and `eat`, which built a one-kind set of it (#2588): it is compared,
    /// and never recorded as expected.
    #[test]
    fn at_a_kind_no_set_holds_compares_and_never_panics() {
        let (source, lexemes) = words(1);
        let input = Input::new(&source, lexemes, GRAMMAR);
        let mut p = Parser::new(&input);
        let past = SyntaxKind(TokenSet::CAPACITY);
        assert!(!p.at(past));
        assert!(!p.eat(SyntaxKind(u16::MAX)));
        assert!(p.expected.is_empty());
        assert!(p.at(WORD));
        assert!(p.expected.contains(WORD));
    }

    /// A loop that looks at the current token and never consumes it.
    fn stuck(p: &mut Parser<'_>) {
        p.bump();
        while !p.at_eof() {
            let _ = p.at(WORD);
        }
    }

    #[test]
    fn a_stall_is_one_diagnostic_and_the_rest_is_an_error_node() {
        let (source, lexemes) = words(3);
        let input = Input::new(&source, lexemes, GRAMMAR);
        let mut p = Parser::with_fuel(&input, 1_000);
        let root = p.start();
        stuck(&mut p);
        assert_eq!(
            p.current_range(),
            None,
            "a stalled parser is at end of input"
        );
        p.error("dropped: the stall is the one error");
        root.complete(&mut p, ROOT);
        assert!(p.stalled());
        let parse = build(&input, p.finish());
        assert_eq!(parse.errors.len(), 1, "{:?}", parse.errors);
        assert_eq!(parse.errors[0].kind, ErrorKind::Stalled);
        assert_eq!(
            parse.errors[0].message,
            "the parser stopped making progress here (an engine bug: please report this query)"
        );
        assert_eq!(parse.errors[0].gap, range(1, 1));
        let tree = rowan::SyntaxNode::<crate::tests::Raw>::new_root(parse.green);
        assert_eq!(tree.to_string(), source, "lossless");
        assert_eq!(tree.last_child().map(|n| n.kind()), Some(ERROR));
    }

    /// A stall is a grammar's bug: never a panic, debug builds included,
    /// but counted.
    #[test]
    fn a_stall_counts_as_a_repair() {
        let (source, lexemes) = words(3);
        let input = Input::new(&source, lexemes, GRAMMAR);
        let mut p = Parser::with_fuel(&input, 1_000);
        let root = p.start();
        stuck(&mut p);
        root.complete(&mut p, ROOT);
        let before = crate::tree::thread_repairs();
        let events = p.finish();
        assert_eq!(crate::tree::thread_repairs(), before + 1);
        let parse = build(&input, events);
        assert_eq!(parse.green.to_string(), source);
    }

    #[test]
    fn progress_refuels() {
        // 10 000 tokens, a few lookups each, on 100 units of fuel.
        let (source, lexemes) = words(10_000);
        let input = Input::new(&source, lexemes, GRAMMAR);
        let mut p = Parser::with_fuel(&input, 100);
        let root = p.start();
        while !p.at_eof() {
            let _ = p.at(EOF);
            p.bump();
        }
        root.complete(&mut p, ROOT);
        assert!(!p.stalled());
        assert!(build(&input, p.finish()).errors.is_empty());
    }

    /// A marker dropped open is counted, never a panic; the marker opened
    /// before it closes it as abandoned, its tokens kept.
    #[test]
    fn a_forgotten_marker_counts_as_a_repair() {
        let (source, lexemes) = words(2);
        let input = Input::new(&source, lexemes, GRAMMAR);
        let mut p = Parser::new(&input);
        let before = crate::tree::thread_repairs();
        let root = p.start();
        p.bump();
        drop(p.start());
        p.bump();
        root.complete(&mut p, ROOT);
        assert_eq!(
            crate::tree::thread_repairs(),
            before + 2,
            "the drop and the close"
        );
        let parse = build(&input, p.finish());
        let tree = rowan::SyntaxNode::<crate::tests::Raw>::new_root(parse.green);
        assert_eq!(
            crate::debug_tree(&tree, |k| k.0),
            "4@0..2\n  1@0..1 \"w\"\n  1@1..2 \"w\"\n"
        );
    }

    /// Markers completed out of order: the outer one closes the inner one
    /// as abandoned, and the inner one's own close changes nothing. Counted.
    #[test]
    fn markers_closed_out_of_order_are_counted_and_stay_one_tree() {
        let (source, lexemes) = words(2);
        let input = Input::new(&source, lexemes, GRAMMAR);
        let mut p = Parser::new(&input);
        let before = crate::tree::thread_repairs();
        let root = p.start();
        let outer = p.start();
        p.bump();
        let inner = p.start();
        p.bump();
        let outer = outer.complete(&mut p, ERROR);
        let inner = inner.complete(&mut p, ERROR);
        root.complete(&mut p, ROOT);
        assert_eq!(outer.kind(), ERROR);
        assert_eq!(inner.kind(), ERROR);
        assert_eq!(
            crate::tree::thread_repairs(),
            before + 2,
            "the close above, and the dead close"
        );
        let mid = crate::tree::thread_repairs();
        let parse = build(&input, p.finish());
        assert_eq!(
            crate::tree::thread_repairs(),
            mid,
            "the events need no repair"
        );
        let tree = rowan::SyntaxNode::<crate::tests::Raw>::new_root(parse.green);
        assert_eq!(
            crate::debug_tree(&tree, |k| k.0),
            "4@0..2\n  3@0..2\n    1@0..1 \"w\"\n    1@1..2 \"w\"\n"
        );
    }

    /// Past `START_CAP` open nodes a start opens nothing: one `TooDeep`, the
    /// rest of the input in the node open, counted, and never a panic.
    #[test]
    fn a_start_past_the_cap_ends_the_parse_and_is_counted() {
        let (source, lexemes) = words(3);
        let input = Input::new(&source, lexemes, GRAMMAR);
        let mut p = Parser::new(&input);
        let before = crate::tree::thread_repairs();
        let mut open = Vec::new();
        for _ in 0..crate::record::START_CAP {
            open.push(p.start());
        }
        p.bump();
        let refused = p.start();
        assert_eq!(crate::tree::thread_repairs(), before + 1);
        refused.complete(&mut p, ERROR);
        while let Some(m) = open.pop() {
            m.complete(&mut p, ROOT);
        }
        assert_eq!(
            crate::tree::thread_repairs(),
            before + 1,
            "the rest closes cleanly"
        );
        let parse = build(&input, p.finish());
        assert_eq!(parse.green.to_string(), source, "lossless");
        assert_eq!(parse.errors.len(), 1, "{:?}", parse.errors);
        assert!(matches!(parse.errors[0].kind, ErrorKind::TooDeep { .. }));
        assert!(parse.depth <= crate::MAX_TREE_DEPTH);
    }
}

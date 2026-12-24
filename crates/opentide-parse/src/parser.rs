//! The [`Parser`] a grammar drives, its [`Marker`]s and the [`Event`]s it
//! records.

use crate::fuel::Fuel;
use crate::record::{NONE, Precede, Recorder};
use crate::tree::note_repair;
use crate::{Input, TokenKind, TokenSet};
use rowan::{SyntaxKind, TextRange};
use std::cell::Cell;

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
const FUEL: u32 = 1 << 24;

/// The deepest tree [`Parser::enter`] and [`CompletedMarker::precede`] let a
/// grammar build, in nodes: [`MAX_TREE_DEPTH`](crate::MAX_TREE_DEPTH) less
/// room for the few nodes a level opens before its next `enter`, and for the
/// error node. A level is charged the nodes it opens, so a grammar whose
/// levels open many nodes ends in one [`ErrorKind::TooDeep`], never in
/// [`ErrorKind::TreeTooDeep`]: the floor `max_depth` promises holds for
/// parenthesised nesting, and a shape that opens more nodes a level stops
/// earlier, cleanly (#1427).
pub const TREE_BUDGET: usize = crate::MAX_TREE_DEPTH - 64;

/// The message of [`ErrorKind::Stalled`].
const STALLED: &str =
    "the parser stopped making progress here (an engine bug: please report this query)";

/// A grammar's cursor over an [`Input`]: lookahead, consumption, markers,
/// errors with the expected set, the nesting guard and the fuel guard.
#[derive(Debug)]
pub struct Parser<'i> {
    input: &'i Input<'i>,
    pos: usize,
    /// The events and the open nodes (proved: the tree they make never
    /// nests past [`MAX_TREE_DEPTH`](crate::MAX_TREE_DEPTH)).
    rec: Recorder,
    expected: TokenSet,
    /// The fuel guard ([`Fuel`]): a look-up burns a unit, a token consumed
    /// refills it. A `Cell`, since look-ups take `&self`.
    fuel: Cell<Fuel>,
    stall_reported: bool,
    depth: u32,
    poisoned: bool,
}

impl<'i> Parser<'i> {
    /// A parser at the start of `input`.
    pub fn new(input: &'i Input<'i>) -> Self {
        Self::with_fuel(input, FUEL)
    }

    /// A parser that stops after `fuel` lookups without progress (the default
    /// is 2²⁴): for tests of a grammar's loops.
    pub fn with_fuel(input: &'i Input<'i>, fuel: u32) -> Self {
        Self {
            input,
            pos: 0,
            rec: Recorder::new(),
            expected: TokenSet::EMPTY,
            fuel: Cell::new(Fuel::new(fuel)),
            stall_reported: false,
            depth: 0,
            poisoned: false,
        }
    }

    /// The kind of the `n`th significant token ahead; end of input past the
    /// last one, and once the parser has stalled.
    pub fn nth(&self, n: usize) -> SyntaxKind {
        if !self.look() {
            return self.input.grammar.eof;
        }
        self.input
            .significant(self.pos + n)
            .map_or(self.input.grammar.eof, |l| l.kind)
    }

    /// The kind of the current token.
    pub fn current(&self) -> SyntaxKind {
        self.nth(0)
    }

    /// The text of the `n`th significant token ahead (`""` past the last):
    /// for contextual keywords, which a language lexes as words.
    pub fn nth_text(&self, n: usize) -> &'i str {
        if self.stalled() {
            return "";
        }
        self.input
            .significant(self.pos + n)
            .map_or("", |l| self.input.text(l))
    }

    /// The text of the current token.
    pub fn current_text(&self) -> &'i str {
        self.nth_text(0)
    }

    /// Where the current token is; `None` at end of input, and once the
    /// parser has stalled (as [`Parser::nth`]).
    pub fn current_range(&self) -> Option<TextRange> {
        self.nth_range(0)
    }

    /// Where the `n`th significant token ahead is; `None` past the last one,
    /// and once the parser has stalled. With [`Parser::nth`] it lets a
    /// grammar read layout the kinds do not carry: whether two tokens touch
    /// (`nth_range(0)` ends where `nth_range(1)` starts) or what follows a
    /// keyword in the source (a context keyword, Kibana's trailing `or`).
    pub fn nth_range(&self, n: usize) -> Option<TextRange> {
        // Look-ahead like `nth`: it burns fuel, so a loop that only reads
        // ranges stalls instead of hanging.
        if !self.look() {
            return None;
        }
        self.input.significant(self.pos + n).map(|l| l.range)
    }

    /// The source text, for a grammar that must look past the tokens (the
    /// byte after a keyword) with [`Parser::nth_range`].
    pub fn source(&self) -> &'i str {
        self.input.source()
    }

    /// Whether the current token is `kind`; a miss adds `kind` to the
    /// expected set of the next error. A kind no [`TokenSet`] holds (a node
    /// kind: [`TokenKind::new`]) is compared and never expected.
    pub fn at(&mut self, kind: SyntaxKind) -> bool {
        match TokenKind::new(kind) {
            Some(token) => self.at_set(TokenSet::EMPTY.with(token)),
            None => {
                self.check_stall();
                self.current() == kind
            }
        }
    }

    /// Whether the current token is in `set` (recorded as [`Parser::at`]).
    pub fn at_set(&mut self, set: TokenSet) -> bool {
        self.check_stall();
        self.expected = self.expected.union(set);
        set.contains(self.current())
    }

    /// Whether the input is consumed.
    pub fn at_eof(&self) -> bool {
        self.current() == self.input.grammar.eof
    }

    /// Consumes the current token as it was lexed.
    pub fn bump(&mut self) {
        let kind = self.current();
        self.bump_as(kind);
    }

    /// Consumes the current token as `kind` (a keyword read as a word).
    /// Nothing at end of input, or once the parser has stalled.
    pub fn bump_as(&mut self, kind: SyntaxKind) {
        self.check_stall();
        if self.stalled() || self.pos >= self.input.significant.len() {
            return;
        }
        self.rec.token(kind);
        self.pos += 1;
        self.expected = TokenSet::EMPTY;
        self.fuel.set(self.fuel.get().progress());
    }

    /// Consumes the current token if it is `kind`.
    pub fn eat(&mut self, kind: SyntaxKind) -> bool {
        let found = self.at(kind);
        if found {
            self.bump();
        }
        found
    }

    /// Consumes `kind`, or records `message` without consuming.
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
    pub fn error(&mut self, message: impl Into<String>) {
        self.check_stall();
        self.push_error(ErrorKind::Syntax, message.into(), false);
    }

    /// Records an error whose message already says what to write instead, as
    /// [`Parser::error`] does: the expected set would only blur it
    /// ([`SyntaxError::says_expected`](crate::SyntaxError)).
    pub fn error_with_advice(&mut self, message: impl Into<String>) {
        self.check_stall();
        self.push_error(ErrorKind::Syntax, message.into(), true);
    }

    /// Records the error "expected *what*" before the current token, as
    /// [`Parser::error`] does, and marks it as one whose message says what
    /// was expected ([`SyntaxError::says_expected`](crate::SyntaxError)).
    pub fn expected(&mut self, what: &str) {
        self.check_stall();
        // One allocation of the message's size, as `error`'s own string is.
        self.push_error(ErrorKind::Syntax, ["expected ", what].concat(), true);
    }

    /// Records an error and wraps the current token in an error node.
    pub fn err_and_bump(&mut self, message: impl Into<String>) {
        let m = self.start();
        self.error(message);
        self.bump();
        m.complete(self, self.input.grammar.error);
    }

    /// Records an error; wraps the current token in an error node unless it
    /// is in `recovery`, where an enclosing rule takes over.
    pub fn err_recover(&mut self, message: impl Into<String>, recovery: TokenSet) {
        if self.at_eof() || recovery.contains(self.current()) {
            self.error(message);
        } else {
            self.err_and_bump(message);
        }
    }

    /// Records an error and wraps the tokens up to one in `stop` (or the end)
    /// in an error node.
    pub fn err_until(&mut self, message: impl Into<String>, stop: TokenSet) {
        let m = self.start();
        self.error(message);
        while !self.at_eof() && !stop.contains(self.current()) {
            self.bump();
        }
        m.complete(self, self.input.grammar.error);
    }

    /// Opens a node.
    ///
    /// A level opens few nodes before its next [`Parser::enter`]; the
    /// headroom of [`TREE_BUDGET`] assumes under 64 (the grammars open at most
    /// 9). Past it (a grammar's bug) nothing opens: the parse ends in one
    /// [`ErrorKind::TooDeep`], and [`repairs`](crate::repairs) counts it.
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
    pub fn enter(&mut self) -> bool {
        self.check_stall();
        self.depth = self.depth.saturating_add(1);
        let limit = self.input.grammar.max_depth;
        if self.depth > limit {
            self.too_deep(limit, format!("nesting deeper than {limit} levels"));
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
    fn too_deep(&mut self, limit: u32, message: String) {
        if self.poisoned {
            return;
        }
        // The error node; past the open nodes' cap the rest goes into the
        // node open instead.
        let pos = self.rec.start();
        self.push_error(ErrorKind::TooDeep { limit }, message, false);
        while !self.at_eof() {
            self.bump();
        }
        let _ = self.rec.complete(pos, self.input.grammar.error);
        self.poisoned = true;
    }

    fn too_many_nodes(&mut self) {
        let limit = u32::try_from(TREE_BUDGET).unwrap_or(u32::MAX);
        self.too_deep(
            limit,
            format!("nesting deeper than the syntax tree allows ({limit} nodes)"),
        );
    }

    /// One level up, after an [`Parser::enter`] that returned `true`.
    pub fn exit(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    /// Whether the fuel guard has fired.
    pub fn stalled(&self) -> bool {
        self.fuel.get().stalled()
    }

    /// One look-up's fuel (the glue to the proved [`Fuel::look`]): `false`
    /// once it has run out, and on every look-up after.
    fn look(&self) -> bool {
        let (fuel, found) = self.fuel.get().look();
        self.fuel.set(fuel);
        found
    }

    /// The events, for [`build`](crate::build). A parse that stalled (a
    /// grammar loop that never consumes) is counted in
    /// [`repairs`](crate::repairs); its diagnostic is in the events.
    pub fn finish(mut self) -> Vec<Event> {
        self.check_stall();
        if self.stall_reported {
            note_repair();
        }
        self.rec.finish()
    }

    fn push_error(&mut self, kind: ErrorKind, message: String, says_expected: bool) {
        if self.poisoned {
            return;
        }
        self.rec.error(kind, message, self.expected, says_expected);
    }

    /// The first call that may record after the fuel ran out records the
    /// stall, once, and stops every later error.
    fn check_stall(&mut self) {
        if self.stalled() && !self.stall_reported {
            self.stall_reported = true;
            self.push_error(ErrorKind::Stalled, STALLED.to_owned(), false);
            self.poisoned = true;
        }
    }
}

/// An open node: [`Marker::complete`] closes it, [`Marker::abandon`] drops
/// it. Dropping it otherwise is a grammar bug, which
/// [`repairs`](crate::repairs) counts: the node is abandoned when a marker
/// opened before it closes.
#[derive(Debug)]
#[must_use = "a node is complete()d or abandon()ed"]
pub struct Marker {
    /// Where its start event is ([`NONE`]: nothing opened).
    pos: u32,
    armed: bool,
}

impl Marker {
    /// Closes the node as `kind`. Nodes opened after it and still open (a
    /// grammar's bug, counted in [`repairs`](crate::repairs)) are abandoned
    /// first.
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
#[derive(Clone, Copy, Debug)]
pub struct CompletedMarker {
    pos: u32,
    kind: SyntaxKind,
}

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
    pub fn kind(self) -> SyntaxKind {
        self.kind
    }
}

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

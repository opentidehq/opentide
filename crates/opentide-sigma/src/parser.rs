//! The grammar of `sigma.ungram` as functions over [`opentide_parse::Parser`]: a YAML subset
//! read by indentation, with the Sigma structure layered on by key path.
//!
//! Block structure comes from columns, not from tokens: a block mapping's entries are the keys
//! at the column of its first key, a block sequence's the dashes at its column, and what is
//! indented less ends them (`Layout` holds each token's column and line, computed once).
//! Every recursive rule calls [`Parser::enter`]; runs of entries are loops, so a long file is
//! no deeper than a short one.
//!
//! The Sigma structure is a [`Ctx`] passed down: the value of the top-level `detection` is a
//! `DETECTION` whose entries' values are `SEARCH_IDENTIFIER`s (their mappings' keys
//! `FIELD_KEY`s) except `condition`, whose scalar is a `CONDITION`; `filter`, `correlation` and
//! `logsource` are read the same way. The pieces of a field key and of a condition are
//! tokens of a second lexing: the first parse records which scalars are in those positions
//! ([`Split`]), `lexer::splice` cuts them, and the grammar runs again over the result; a scalar
//! that stays whole (one with an escape YAML refuses) is one token of its node.
//!
//! Verus: out of scope (rule 5): grammar productions of Sigma's YAML subset; the parser's `Input` is built at the lexer's verified `input`

use crate::lexer::{self, Split, SplitKind};
use crate::model;
use crate::resolve;
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use opentide_parse::{
    CompletedMarker, Event, Grammar, Input, Lexeme, Marker, Parse, Parser, TokenSet, build,
};
use std::collections::HashSet;

/// Nesting deeper than this is one error, for YAML collections and condition parentheses alike:
/// the floor every new language keeps (`deep_queries`' `NESTING_CEILING`, 1,000 levels) *in a
/// rule's value*, which sits a few levels down (the mapping of the document, `detection`, the
/// search or the condition), plus ten for them. A level opens at most four nodes (a parenthesis
/// under `or`, `and`, `not`), so these levels stay under the toolkit's `TREE_BUDGET`.
pub(crate) const MAX_DEPTH: u32 = 1_010;

/// The parent column of a node no block holds: a document's value, and an item of a flow
/// collection (whose properties `properties_only` reads without a column).
const NO_PARENT: i64 = -1;

/// The toolkit's kinds for Sigma.
pub(crate) const GRAMMAR: Grammar = Grammar {
    eof: K::EOF.raw(),
    error: K::ERROR.raw(),
    trivia: K::set(&[K::WHITESPACE, K::NEWLINE, K::COMMENT]),
    max_depth: MAX_DEPTH,
};

const UNEXPECTED: &str = "unexpected";
const EXPECTED_KEY: &str = "expected a mapping key";
const EXPECTED_COLON: &str = "expected `:` after a key";
const UNEXPECTED_INDENT: &str = "unexpected indentation";
const AFTER_VALUE: &str = "unexpected content after a value on the same line";
const EXPLICIT_KEY: &str = "explicit keys (`? `) are not supported";
const INLINE_BLOCK: &str = "a block mapping cannot start on its parent key's line";
const INLINE_SEQUENCE: &str = "a block sequence cannot start on its parent key's line";
const AFTER_DOCUMENT: &str = "unexpected content after the document's value";
const UNCLOSED_SEQUENCE: &str = "the flow sequence is never closed: missing `]`";
const UNCLOSED_MAPPING: &str = "the flow mapping is never closed: missing `}`";
const EXPECTED_SEPARATOR_SEQUENCE: &str = "expected `,` or `]`";
const EXPECTED_SEPARATOR_MAPPING: &str = "expected `,` or `}`";
const ALIAS_PROPERTIES: &str = "an alias takes no tag or anchor of its own";
const EXPECTED_CONDITION: &str = "expected a condition";
const MISSING_PAREN: &str = "missing `)`";

/// Where the grammar is in the Sigma structure.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ctx {
    /// Anything else.
    Generic,
    /// The top-level mapping of a document.
    Top,
    Logsource,
    Detection,
    Filter,
    Correlation,
    /// A search identifier's value: its mappings' keys are field keys.
    Search,
    /// A condition's value: a scalar is a condition, and so are a sequence's items.
    Condition,
    /// A correlation `timespan`'s value.
    Timespan,
}

/// The node kind that wraps the value of `key` in `ctx`, and the context of that value.
fn child_ctx(ctx: Ctx, key: &str) -> (Option<K>, Ctx) {
    match (ctx, key) {
        (Ctx::Top, "logsource") => (Some(K::LOGSOURCE), Ctx::Logsource),
        (Ctx::Top, "detection") => (Some(K::DETECTION), Ctx::Detection),
        (Ctx::Top, "correlation") => (Some(K::CORRELATION), Ctx::Correlation),
        (Ctx::Top, "filter") => (Some(K::FILTER), Ctx::Filter),
        (Ctx::Detection | Ctx::Filter, "condition") => (None, Ctx::Condition),
        (Ctx::Filter, "rules") | (Ctx::Detection, "timeframe") => (None, Ctx::Generic),
        (Ctx::Detection | Ctx::Filter, _) => (Some(K::SEARCH_IDENTIFIER), Ctx::Search),
        (Ctx::Correlation, "condition") => (Some(K::CORRELATION_CONDITION), Ctx::Generic),
        (Ctx::Correlation, "timespan") => (None, Ctx::Timespan),
        _ => (None, Ctx::Generic),
    }
}

/// The context of a sequence's items.
fn item_ctx(ctx: Ctx) -> Ctx {
    match ctx {
        Ctx::Search | Ctx::Condition => ctx,
        _ => Ctx::Generic,
    }
}

/// How a node comes to start where it does.
#[derive(Clone, Copy, PartialEq, Eq)]
enum How {
    /// On a line of its own, or the document's first.
    Own,
    /// On the same line as the colon of its parent key.
    AfterKey,
    /// On the same line as the dash of its parent entry.
    AfterDash,
    /// Inside a flow collection.
    Flow,
}

/// Each significant token's column (in characters) and first and last line.
struct Layout {
    col: Vec<u32>,
    line: Vec<u32>,
    end_line: Vec<u32>,
}

fn layout(input: &Input<'_>) -> Layout {
    let source = input.source();
    let mut lay = Layout {
        col: Vec::new(),
        line: Vec::new(),
        end_line: Vec::new(),
    };
    let (mut line, mut col) = (0u32, 0u32);
    let mut after_cr = false;
    for (index, lexeme) in input.lexemes().iter().enumerate() {
        let significant = !GRAMMAR.trivia.contains(lexeme.kind);
        if significant {
            lay.col.push(col);
            lay.line.push(line);
        }
        let text = source
            .get(usize::from(lexeme.range.start())..usize::from(lexeme.range.end()))
            .unwrap_or("");
        if index == 0 && text == "\u{feff}" {
            continue;
        }
        for ch in text.chars() {
            match ch {
                '\n' => {
                    if !after_cr {
                        line += 1;
                    }
                    col = 0;
                    after_cr = false;
                }
                '\r' => {
                    line += 1;
                    col = 0;
                    after_cr = true;
                }
                _ => {
                    col = col.saturating_add(1);
                    after_cr = false;
                }
            }
        }
        if significant {
            lay.end_line.push(line);
        }
    }
    lay
}

#[expect(
    clippy::struct_field_names,
    reason = "`p` is the toolkit's parser the grammar reads through"
)]
struct P<'a> {
    p: Parser<'a>,
    lay: &'a Layout,
    /// Index of the current significant token.
    pos: usize,
    /// The scalars to cut for the second parse.
    splits: Vec<Split>,
    /// The anchors the document has defined so far.
    anchors: HashSet<&'a str>,
}

impl<'a> P<'a> {
    fn k(&self, n: usize) -> K {
        K::from_raw(self.p.nth(n))
    }

    fn at(&self, kind: K) -> bool {
        self.k(0) == kind
    }

    fn eof(&self) -> bool {
        self.p.at_eof()
    }

    fn text(&self, n: usize) -> &'a str {
        self.p.nth_text(n)
    }

    /// The column of the current token.
    fn col(&self) -> i64 {
        self.lay.col.get(self.pos).map_or(0, |&c| i64::from(c))
    }

    fn line(&self, n: usize) -> u32 {
        self.lay.line.get(self.pos + n).copied().unwrap_or(u32::MAX)
    }

    fn end_line(&self, n: usize) -> u32 {
        self.lay
            .end_line
            .get(self.pos + n)
            .copied()
            .unwrap_or(u32::MAX)
    }

    /// Whether the current token is the first of its line.
    fn first_on_line(&self) -> bool {
        self.pos == 0
            || self
                .lay
                .end_line
                .get(self.pos - 1)
                .is_none_or(|&end| end != self.line(0))
    }

    /// Whether token `a` ends on the line token `b` starts on.
    fn same_line(&self, a: usize, b: usize) -> bool {
        self.end_line(a) == self.line(b)
    }

    fn boundary(&self) -> bool {
        self.eof() || matches!(self.k(0), K::DOC_START | K::DOC_END)
    }

    fn bump(&mut self) {
        if !self.p.at_eof() {
            self.pos += 1;
        }
        self.p.bump();
    }

    fn bump_as(&mut self, kind: K) {
        if !self.p.at_eof() {
            self.pos += 1;
        }
        self.p.bump_as(kind.raw());
    }

    fn start(&mut self) -> Marker {
        self.p.start()
    }

    fn complete(&mut self, m: Marker, kind: K) -> CompletedMarker {
        m.complete(&mut self.p, kind.raw())
    }

    fn error(&mut self, message: &str) {
        self.p.error(message);
    }

    /// An error, and the current token in an error node.
    fn err_and_bump(&mut self, message: &str) {
        if self.eof() {
            self.p.error(message);
        } else {
            self.pos += 1;
            self.p.err_and_bump(message);
        }
    }

    /// An error, and the rest of the current line in an error node.
    fn error_line(&mut self, message: &str) {
        let m = self.p.start();
        self.p.error(message);
        let line = self.line(0);
        while !self.boundary() && self.line(0) == line {
            let header = self.at(K::BLOCK_HEADER);
            self.bump();
            if header && self.at(K::BLOCK_BODY) {
                self.bump();
            }
        }
        m.complete(&mut self.p, K::ERROR.raw());
    }

    /// Records the current token, a `scalar`, to be cut, unless it holds an escape YAML refuses: that is a
    /// syntax error, and the scalar stays whole.
    fn record(&mut self, scalar: K, kind: SplitKind) {
        if scalar == K::DQUOTED && self.bad_escape() {
            return;
        }
        if let Some(range) = self.p.current_range() {
            self.splits.push(Split { range, kind });
        }
    }

    /// The error of the double-quoted scalar at the current token when it holds an escape YAML
    /// refuses (the first one's, which `errors::describe` places); whether there was one.
    fn bad_escape(&mut self) -> bool {
        let Some((_, fault)) = model::bad_escape(self.text(0)) else {
            return false;
        };
        self.error(fault.message());
        true
    }

    /// Consumes the anchors and tags before a value; defines the anchors. The last tag's text.
    /// `before_key` holds, at the first property of a line, when that line's belong to a key: they
    /// are left to it (`s: &a` and then `!!str b: c`, where the mapping has the anchor).
    fn properties(&mut self, before_key: impl Fn(&Self) -> bool) -> Option<&'a str> {
        let mut tag = None;
        let mut first = true;
        while matches!(self.k(0), K::ANCHOR | K::TAG) {
            if !first && self.first_on_line() && before_key(self) {
                break;
            }
            first = false;
            if self.at(K::TAG) {
                tag = Some(self.text(0));
            } else {
                let name = self.text(0).get(1..).unwrap_or("");
                self.anchors.insert(name);
            }
            self.bump();
        }
        tag
    }

    /// Consumes an alias, an error when no anchor of the document has its name.
    fn alias(&mut self) {
        let name = self.text(0).get(1..).unwrap_or("");
        if !self.anchors.contains(name) {
            self.error("the alias names no anchor defined before it");
        }
        self.bump();
    }
}

/// Parses `source`: the tree and its errors.
pub(crate) fn parse(source: &str) -> (SyntaxNode, Parse) {
    let first = lexer::gated(source, lexer::lex(source), GRAMMAR);
    let lay = layout(&first);
    let (events, splits) = run(&first, &lay);
    if splits.is_empty() {
        let parse = build(&first, events);
        return (SyntaxNode::new_root(parse.green.clone()), parse);
    }
    let second = lexer::gated(
        source,
        lexer::splice(source, first.lexemes(), &splits),
        GRAMMAR,
    );
    let lay = layout(&second);
    let (events, _) = run(&second, &lay);
    let parse = build(&second, events);
    (SyntaxNode::new_root(parse.green.clone()), parse)
}

/// The lexings [`parse`] reads, as the scans make them, before the gate: the first, and
/// `splice`'s when the parse cuts scalars. `tests/lexer_corpus.rs` holds that each tiles.
pub(crate) fn lexings(source: &str) -> Vec<Vec<Lexeme>> {
    let lexemes = lexer::lex(source);
    let first = lexer::input(source, lexemes.clone(), GRAMMAR);
    let (_, splits) = run(&first, &layout(&first));
    let mut out = vec![lexemes];
    if !splits.is_empty() {
        out.push(lexer::splice(source, first.lexemes(), &splits));
    }
    out
}

fn run<'a>(input: &'a Input<'a>, lay: &'a Layout) -> (Vec<Event>, Vec<Split>) {
    let mut p = P {
        p: Parser::new(input),
        lay,
        pos: 0,
        splits: Vec::new(),
        anchors: HashSet::new(),
    };
    let root = p.start();
    while !p.eof() {
        document(&mut p);
    }
    p.complete(root, K::SOURCE_FILE);
    (p.p.finish(), p.splits)
}

// ---- Documents ------------------------------------------------------------------------------

fn document(p: &mut P<'_>) {
    p.anchors.clear();
    let m = p.start();
    while p.at(K::DIRECTIVE) {
        p.bump();
    }
    if p.at(K::DOC_START) {
        p.bump();
    }
    while !p.boundary() {
        node(p, Ctx::Top, NO_PARENT, How::Own);
        if !p.boundary() {
            // One error for the rest of the document, not one for each piece of it.
            let rest = p.p.start();
            p.p.error(AFTER_DOCUMENT);
            while !p.boundary() {
                p.bump();
            }
            rest.complete(&mut p.p, K::ERROR.raw());
        }
    }
    if p.at(K::DOC_END) {
        p.bump();
    }
    p.complete(m, K::DOCUMENT);
}

// ---- Block structure ------------------------------------------------------------------------

/// Whether a mapping key starts at the current token: properties, a scalar or an alias and then
/// a colon (on the same line in a block), or the pieces of a field key, or a colon alone.
fn key_ahead(p: &P<'_>, fields: bool, block: bool) -> bool {
    let mut j = 0;
    while j < 2 && matches!(p.k(j), K::ANCHOR | K::TAG) {
        j += 1;
    }
    match p.k(j) {
        K::PLAIN | K::SQUOTED | K::DQUOTED | K::ALIAS => {
            p.k(j + 1) == K::COLON && (!block || (p.same_line(j, j + 1) && p.same_line(0, j)))
        }
        // Properties on the line above are the mapping's, not this key's.
        K::FIELD_NAME | K::PIPE | K::MODIFIER | K::QUOTE => fields && (j == 0 || p.same_line(0, j)),
        K::COLON => true,
        _ => false,
    }
}

/// One node of a value, starting at the current token.
fn node(p: &mut P<'_>, ctx: Ctx, parent: i64, how: How) {
    let m = p.start();
    if how != How::Flow && key_ahead(p, ctx == Ctx::Search, true) {
        if how == How::AfterKey {
            // Not a nested mapping: the rest of the line is the error (a `a: b: c: …` line
            // would otherwise nest a mapping per colon).
            m.abandon(&mut p.p);
            p.error_line(INLINE_BLOCK);
            return;
        }
        block_mapping(p, m, ctx);
        return;
    }
    let props = matches!(p.k(0), K::ANCHOR | K::TAG);
    let props_line = p.line(0);
    let tag = p.properties(|p| how != How::Flow && key_ahead(p, ctx == Ctx::Search, true));
    if props && properties_only(p, parent, how, props_line) {
        p.complete(m, K::SCALAR);
        return;
    }
    if how != How::Flow && key_ahead(p, ctx == Ctx::Search, true) {
        block_mapping(p, m, ctx);
        return;
    }
    if ctx == Ctx::Condition && !is_null(p, tag) && is_condition_start(p) {
        condition(p, m);
        return;
    }
    match p.k(0) {
        K::DASH => {
            // On the key's line: `a: - b`. Properties on that line and the dash on the next
            // (`a: &x` and then `- b`) are a sequence in its own place.
            if how == How::AfterKey && p.line(0) == props_line {
                m.abandon(&mut p.p);
                p.error_line(INLINE_SEQUENCE);
                return;
            }
            block_sequence(p, m, ctx);
        }
        K::L_BRACK => flow_sequence(p, m, ctx),
        K::L_BRACE => flow_mapping(p, m, ctx),
        K::BLOCK_HEADER => block_scalar(p, m),
        K::ALIAS => {
            if props {
                p.error(ALIAS_PROPERTIES);
            }
            p.alias();
            p.complete(m, K::ALIAS_REF);
        }
        K::PLAIN | K::SQUOTED | K::DQUOTED | K::UNCLOSED_QUOTED => scalar(p, m, ctx),
        K::QUESTION => {
            m.abandon(&mut p.p);
            p.error_line(EXPLICIT_KEY);
        }
        _ => {
            m.abandon(&mut p.p);
            p.err_and_bump(UNEXPECTED);
        }
    }
}

/// Whether the value at the current token, after `tag`, is a null, which is no condition but a null
/// scalar as in any other value: `!!null` makes one of any scalar, no tag (or `!`, which names
/// none) leaves `~` and `null` one, and another tag may make a string of them (`!!str null`).
fn is_null(p: &P<'_>, tag: Option<&str>) -> bool {
    match tag {
        Some("!!null") => true,
        None | Some("!") => p.at(K::PLAIN) && resolve::resolve(p.text(0)) == K::NULL,
        Some(_) => false,
    }
}

/// Whether the properties just consumed stand alone: nothing follows that they could be on.
fn properties_only(p: &P<'_>, parent: i64, how: How, props_line: u32) -> bool {
    if p.boundary() {
        return true;
    }
    if how == How::Flow {
        return matches!(p.k(0), K::COMMA | K::R_BRACK | K::R_BRACE | K::COLON);
    }
    if p.line(0) == props_line {
        return false;
    }
    let col = p.col();
    !(col > parent || (p.at(K::DASH) && col == parent))
}

fn scalar(p: &mut P<'_>, m: Marker, ctx: Ctx) {
    match p.k(0) {
        K::UNCLOSED_QUOTED => {
            p.error("the quoted string is never closed");
            p.bump();
        }
        K::PLAIN => {
            let text = p.text(0);
            let kind = if ctx == Ctx::Timespan && resolve::is_duration(text) {
                K::DURATION
            } else {
                resolve::resolve(text)
            };
            p.bump_as(kind);
        }
        K::DQUOTED => {
            p.bad_escape();
            p.bump();
        }
        _ => p.bump(),
    }
    p.complete(m, K::SCALAR);
}

fn block_scalar(p: &mut P<'_>, m: Marker) {
    p.bump();
    if p.at(K::BLOCK_BODY) {
        p.bump();
    }
    p.complete(m, K::BLOCK_SCALAR);
}

/// The wrap and context of the value of the key scalar `text` of `kind` (`child_ctx`), its
/// quotes removed and a double-quoted key's escapes read (`model::unquote`). A single-quoted
/// key's doubled quote is not read: no key `child_ctx` names holds a quote.
fn key_ctx(ctx: Ctx, kind: K, text: &str) -> (Option<K>, Ctx) {
    match kind {
        K::DQUOTED => child_ctx(ctx, &model::unquote(kind, text)),
        K::SQUOTED => child_ctx(ctx, text.get(1..text.len() - 1).unwrap_or(text)),
        _ => child_ctx(ctx, text),
    }
}

/// A mapping key: a `KEY`, or a `FIELD_KEY` in a search identifier. Returns the node that wraps
/// its value and the value's context (`child_ctx`), chosen by the key's text as the model reads
/// it (`model::key_of`): quotes removed and escapes read, so that `"\x63ondition"` is the
/// condition here as in the checks.
fn key(p: &mut P<'_>, ctx: Ctx) -> (Option<K>, Ctx) {
    let m = p.start();
    let props = matches!(p.k(0), K::ANCHOR | K::TAG);
    p.properties(|_| false);
    let fields = ctx == Ctx::Search;
    let mut value = child_ctx(ctx, "");
    match p.k(0) {
        scalar @ (K::PLAIN | K::SQUOTED | K::DQUOTED) if fields => {
            p.record(scalar, SplitKind::Key);
            p.bump();
        }
        // The pieces of a split key: `splice` cuts them only from a key the first parse read in
        // a search identifier, where the second reads it again (`fields`).
        K::FIELD_NAME | K::PIPE | K::MODIFIER | K::QUOTE => {
            while matches!(p.k(0), K::FIELD_NAME | K::PIPE | K::MODIFIER | K::QUOTE) {
                p.bump();
            }
        }
        scalar @ (K::PLAIN | K::SQUOTED | K::DQUOTED) => {
            value = key_ctx(ctx, scalar, p.text(0));
            if scalar == K::DQUOTED {
                p.bad_escape();
            }
            p.bump();
        }
        K::ALIAS => {
            if props {
                p.error(ALIAS_PROPERTIES);
            }
            p.alias();
        }
        K::UNCLOSED_QUOTED => {
            p.error("the quoted string is never closed");
            p.bump();
        }
        K::COLON | K::COMMA | K::R_BRACK | K::R_BRACE | K::EOF => {}
        _ => {
            p.err_and_bump(EXPECTED_KEY);
        }
    }
    p.complete(m, if fields { K::FIELD_KEY } else { K::KEY });
    value
}

/// A block mapping whose first key is at the current token; `m` is open before any
/// properties.
fn block_mapping(p: &mut P<'_>, m: Marker, ctx: Ctx) {
    if !p.p.enter() {
        m.abandon(&mut p.p);
        return;
    }
    let column = p.col();
    loop {
        entry(p, ctx, column);
        if !more_entries(p, ctx, column) {
            break;
        }
    }
    p.p.exit();
    p.complete(m, K::BLOCK_MAPPING);
}

/// Whether another key of the mapping at `column` comes next; errors on stray lines are
/// recorded and skipped.
fn more_entries(p: &mut P<'_>, ctx: Ctx, column: i64) -> bool {
    loop {
        if p.boundary() {
            return false;
        }
        if !p.first_on_line() {
            p.error_line(AFTER_VALUE);
            continue;
        }
        let col = p.col();
        if col < column {
            return false;
        }
        if col == column {
            if key_ahead(p, ctx == Ctx::Search, true) {
                return true;
            }
            p.error_line(if p.at(K::DASH) {
                UNEXPECTED
            } else {
                EXPECTED_KEY
            });
        } else {
            p.error_line(UNEXPECTED_INDENT);
        }
    }
}

/// `key: value`, in a block mapping at `column`.
fn entry(p: &mut P<'_>, ctx: Ctx, column: i64) {
    let m = p.start();
    let (wrap, vctx) = key(p, ctx);
    if p.at(K::COLON) {
        let colon_line = p.line(0);
        p.bump();
        entry_value(p, wrap, vctx, column, colon_line);
    } else {
        p.error(EXPECTED_COLON);
    }
    p.complete(m, K::MAPPING_ENTRY);
}

fn entry_value(p: &mut P<'_>, wrap: Option<K>, vctx: Ctx, column: i64, colon_line: u32) {
    if p.boundary() {
        return;
    }
    let (inline, own) = (
        p.line(0) == colon_line,
        p.col() > column || (p.col() == column && p.at(K::DASH)),
    );
    if !inline && !own {
        return;
    }
    let w = wrap.map(|_| p.start());
    node(
        p,
        vctx,
        column,
        if inline { How::AfterKey } else { How::Own },
    );
    if let (Some(w), Some(kind)) = (w, wrap) {
        p.complete(w, kind);
    }
}

/// A block sequence whose first dash is at the current token.
fn block_sequence(p: &mut P<'_>, m: Marker, ctx: Ctx) {
    if !p.p.enter() {
        m.abandon(&mut p.p);
        return;
    }
    let column = p.col();
    loop {
        sequence_entry(p, ctx, column);
        if !more_dashes(p, column) {
            break;
        }
    }
    p.p.exit();
    p.complete(m, K::BLOCK_SEQUENCE);
}

fn more_dashes(p: &mut P<'_>, column: i64) -> bool {
    loop {
        if p.boundary() {
            return false;
        }
        if !p.first_on_line() {
            p.error_line(AFTER_VALUE);
            continue;
        }
        let col = p.col();
        if col < column || (col == column && !p.at(K::DASH)) {
            return false;
        }
        if col == column {
            return true;
        }
        p.error_line(UNEXPECTED_INDENT);
    }
}

fn sequence_entry(p: &mut P<'_>, ctx: Ctx, column: i64) {
    let m = p.start();
    let dash_line = p.line(0);
    p.bump();
    if !p.boundary() {
        let item = item_ctx(ctx);
        if p.line(0) == dash_line {
            node(p, item, column, How::AfterDash);
        } else if p.col() > column {
            node(p, item, column, How::Own);
        }
    }
    p.complete(m, K::SEQUENCE_ENTRY);
}

// ---- Flow collections -----------------------------------------------------------------------

fn flow_sequence(p: &mut P<'_>, m: Marker, ctx: Ctx) {
    flow_collection(p, m, ctx, true);
}

fn flow_mapping(p: &mut P<'_>, m: Marker, ctx: Ctx) {
    flow_collection(p, m, ctx, false);
}

/// `[ … ]` or `{ … }`: items separated by commas.
fn flow_collection(p: &mut P<'_>, m: Marker, ctx: Ctx, sequence: bool) {
    if !p.p.enter() {
        m.abandon(&mut p.p);
        return;
    }
    let (close, unclosed, separator) = if sequence {
        (K::R_BRACK, UNCLOSED_SEQUENCE, EXPECTED_SEPARATOR_SEQUENCE)
    } else {
        (K::R_BRACE, UNCLOSED_MAPPING, EXPECTED_SEPARATOR_MAPPING)
    };
    p.bump();
    loop {
        if p.at(close) {
            p.bump();
            break;
        }
        if p.boundary() {
            p.error(unclosed);
            break;
        }
        if p.at(K::COMMA) {
            p.err_and_bump(UNEXPECTED);
            continue;
        }
        // A flow collection as an item, and as a mapping's key: it nests, and is read as an item
        // (what follows it, a colon, is the separator's error).
        let nested = matches!(p.k(0), K::L_BRACE | K::L_BRACK);
        if nested || (sequence && !key_ahead(p, ctx == Ctx::Search, false)) {
            node(p, item_ctx(ctx), NO_PARENT, How::Flow);
        } else {
            flow_entry(p, ctx);
        }
        if p.at(K::COMMA) {
            p.bump();
        } else if !p.at(close) && !p.boundary() {
            p.err_and_bump(separator);
        }
    }
    p.p.exit();
    p.complete(
        m,
        if sequence {
            K::FLOW_SEQUENCE
        } else {
            K::FLOW_MAPPING
        },
    );
}

/// `key: value` in a flow collection; the colon and the value may be missing.
fn flow_entry(p: &mut P<'_>, ctx: Ctx) {
    let m = p.start();
    let (wrap, vctx) = key(p, ctx);
    if p.at(K::COLON) {
        p.bump();
        if !p.boundary() && !matches!(p.k(0), K::COMMA | K::R_BRACK | K::R_BRACE) {
            let w = wrap.map(|_| p.start());
            node(p, vctx, NO_PARENT, How::Flow);
            if let (Some(w), Some(kind)) = (w, wrap) {
                p.complete(w, kind);
            }
        }
    }
    p.complete(m, K::MAPPING_ENTRY);
}

// ---- Conditions -----------------------------------------------------------------------------

/// The tokens of a condition other than the quote marks around it.
const CONDITION_TOKENS: TokenSet = K::set(&[
    K::NAME,
    K::L_PAREN,
    K::R_PAREN,
    K::PIPE,
    K::LT,
    K::LT_EQ,
    K::GT,
    K::GT_EQ,
    K::EQ,
    K::COND_JUNK,
]);

/// Whether the current token begins a condition: a whole scalar (before the second lexing), a
/// block scalar's header, a quote mark or one of its pieces.
fn is_condition_start(p: &P<'_>) -> bool {
    matches!(
        p.k(0),
        K::PLAIN | K::SQUOTED | K::DQUOTED | K::UNCLOSED_QUOTED | K::BLOCK_HEADER | K::QUOTE
    ) || CONDITION_TOKENS.contains(p.k(0).raw())
}

/// A condition: the properties already consumed, then a whole scalar, or (after the second
/// lexing) an optional quote, the expression, an optional Sigma 1 aggregation, the quote.
fn condition(p: &mut P<'_>, m: Marker) {
    match p.k(0) {
        scalar @ (K::PLAIN | K::SQUOTED | K::DQUOTED) => {
            p.record(scalar, SplitKind::Condition);
            p.bump();
            p.complete(m, K::CONDITION);
            return;
        }
        K::UNCLOSED_QUOTED => {
            p.error("the quoted string is never closed");
            p.bump();
            p.complete(m, K::CONDITION);
            return;
        }
        K::BLOCK_HEADER => {
            p.bump();
            if p.at(K::BLOCK_BODY) {
                p.record(K::BLOCK_BODY, SplitKind::Condition);
                p.bump();
                p.complete(m, K::CONDITION);
                return;
            }
        }
        _ => {}
    }
    if p.at(K::QUOTE) {
        p.bump();
    }
    if or_expr(p).is_none() {
        p.error(EXPECTED_CONDITION);
    }
    if p.at(K::PIPE) {
        aggregation(p);
    }
    if CONDITION_TOKENS.contains(p.k(0).raw()) {
        let junk = p.start();
        p.error("unexpected in a condition");
        while CONDITION_TOKENS.contains(p.k(0).raw()) {
            p.bump();
        }
        p.complete(junk, K::ERROR);
    }
    // The closing quote: `splice` puts one after a quoted condition's pieces, and no other
    // condition is followed by a quote mark.
    if p.at(K::QUOTE) {
        p.bump();
    }
    p.complete(m, K::CONDITION);
}

/// Whether the token `n` ahead is the NAME `word`, exactly: the condition's keywords are lower
/// case, as pySigma's `Keyword`s are, so `AND` here is an identifier (an operand). The one place
/// the upper-case `AND` and `OR` are read as keywords is an operator position, [`is_operator`].
fn is_word(p: &P<'_>, n: usize, word: &str) -> bool {
    p.k(n) == K::NAME
        && {
            let text = p.text(n);
            // Only a word cut out of a double-quoted condition holds a backslash (an escape), and it
            // starts with one or with the word's own first byte.
            text == word
                || (matches!(text.as_bytes().first(), Some(&first) if first == b'\\' || Some(&first) == word.as_bytes().first())
                    && text.contains('\\')
                    && model::word(text) == word)
        }
}

/// Whether the token at the operator position is `word`, or its upper-case form `upper`:
/// HarfangLab's tenant reads `AND` and `OR` as `and` and `or` between two operands (6.3.25), and
/// the standard dialect's checks refuse them (the parser never reads the dialect, ADR 0015). Only
/// there: after an operand, a standard rule never had a name, so no valid tree changes.
fn is_operator(p: &P<'_>, word: &str, upper: &str) -> bool {
    is_word(p, 0, word) || is_word(p, 0, upper)
}

fn or_expr(p: &mut P<'_>) -> Option<CompletedMarker> {
    chain(p, ("or", "OR"), K::OR_KW, K::OR_EXPR, and_expr)
}

fn and_expr(p: &mut P<'_>) -> Option<CompletedMarker> {
    chain(p, ("and", "AND"), K::AND_KW, K::AND_EXPR, not_expr)
}

/// `operand (word operand)*` as one flat node.
fn chain(
    p: &mut P<'_>,
    (word, upper): (&str, &str),
    keyword: K,
    node_kind: K,
    operand: fn(&mut P<'_>) -> Option<CompletedMarker>,
) -> Option<CompletedMarker> {
    let first = operand(p)?;
    if !is_operator(p, word, upper) {
        return Some(first);
    }
    let m = first.precede(&mut p.p);
    while is_operator(p, word, upper) {
        // The error names the operator as written: `AND` under HarfangLab.
        let written = if is_word(p, 0, word) { word } else { upper };
        p.bump_as(keyword);
        if operand(p).is_none() {
            missing_operand(p, written);
            break;
        }
    }
    Some(p.complete(m, node_kind))
}

/// The error of a `word` with no operand after it. Out of line: `chain` is on the stack once per
/// operator at every level of nesting, and the formatting would otherwise widen each frame
/// (on the 1 MB stack of the browser module, and Windows' larger debug frames: #4123).
#[inline(never)]
fn missing_operand(p: &mut P<'_>, word: &str) {
    p.error(&format!("expected a condition after `{word}`"));
}

fn not_expr(p: &mut P<'_>) -> Option<CompletedMarker> {
    if !is_word(p, 0, "not") {
        return atom(p);
    }
    if !p.p.enter() {
        return None;
    }
    let m = p.start();
    p.bump_as(K::NOT_KW);
    if not_expr(p).is_none() {
        p.error("expected a condition after `not`");
    }
    p.p.exit();
    Some(p.complete(m, K::NOT_EXPR))
}

fn atom(p: &mut P<'_>) -> Option<CompletedMarker> {
    match p.k(0) {
        K::L_PAREN => paren(p),
        K::NAME if is_word(p, 0, "and") || is_word(p, 0, "or") => None,
        K::NAME => Some(name_or_quantifier(p)),
        _ => None,
    }
}

/// A name, or the quantifier of an `of` expression. Out of line, so that `atom`, on the stack at
/// every level of nesting, keeps a small frame (#4123).
#[inline(never)]
fn name_or_quantifier(p: &mut P<'_>) -> CompletedMarker {
    // A run of digits reads as a quantifier so that `2 of x` is one error, at the number,
    // and not two operands in a row.
    let quantifier = is_word(p, 0, "all")
        || is_word(p, 0, "any")
        || model::word(p.text(0)).bytes().all(|c| c.is_ascii_digit());
    if quantifier && is_word(p, 1, "of") {
        return of_expr(p);
    }
    let m = p.start();
    p.bump();
    p.complete(m, K::NAME_REF)
}

fn paren(p: &mut P<'_>) -> Option<CompletedMarker> {
    if !p.p.enter() {
        return None;
    }
    let m = p.start();
    p.bump();
    if or_expr(p).is_none() {
        p.error("expected a condition after `(`");
    }
    if p.at(K::R_PAREN) {
        p.bump();
    } else {
        p.error(MISSING_PAREN);
    }
    p.p.exit();
    Some(p.complete(m, K::PAREN_EXPR))
}

/// `1 of selection*`, `all of them`.
fn of_expr(p: &mut P<'_>) -> CompletedMarker {
    let m = p.start();
    let quantifier = if is_word(p, 0, "all") {
        K::ALL_KW
    } else if is_word(p, 0, "any") {
        K::ANY_KW
    } else {
        // pySigma's quantifiers are `1`, `any` and `all`: neither Sigma 2.1.0 nor pySigma has
        // `2 of`, and `01` is not `1`.
        if model::word(p.text(0)) != "1" {
            p.error("a quantifier is `1`, `any` or `all`: Sigma has no other number before `of`");
        }
        K::NUMBER
    };
    p.bump_as(quantifier);
    p.bump_as(K::OF_KW);
    if is_word(p, 0, "them") {
        p.bump_as(K::THEM_KW);
    } else if p.at(K::NAME) {
        p.bump();
    } else {
        p.error("expected `them` or a search identifier pattern after `of`");
    }
    p.complete(m, K::OF_EXPR)
}

/// Sigma 1's `| count(field) by group > 5` and `| near a and b`, kept so the tree is whole.
fn aggregation(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    if is_word(p, 0, "near") {
        p.bump_as(K::NEAR_KW);
        if or_expr(p).is_none() {
            p.error(EXPECTED_CONDITION);
        }
    } else if ["count", "min", "max", "avg", "sum"]
        .iter()
        .any(|f| is_word(p, 0, f))
    {
        p.bump_as(K::AGG_FN);
        if p.at(K::L_PAREN) {
            p.bump();
            if p.at(K::NAME) {
                p.bump();
            }
            if p.at(K::R_PAREN) {
                p.bump();
            } else {
                p.error(MISSING_PAREN);
            }
        }
        if is_word(p, 0, "by") {
            p.bump_as(K::BY_KW);
            if p.at(K::NAME) {
                p.bump();
            } else {
                p.error("expected a field after `by`");
            }
        }
        if matches!(p.k(0), K::LT | K::LT_EQ | K::GT | K::GT_EQ | K::EQ) {
            p.bump();
            if p.at(K::NAME) {
                p.bump_as(K::NUMBER);
            } else {
                p.error("expected a number");
            }
        }
    } else {
        p.error("expected an aggregation function (`count`, `min`, `max`, `avg`, `sum`) or `near`");
    }
    p.complete(m, K::AGGREGATION);
}

#[cfg(test)]
mod tests {
    use super::{K, parse};
    use crate::syntax::SyntaxNode;
    use std::fmt::Write as _;

    /// The syntax errors of `source`: each its message and gap.
    fn errors_of(source: &str) -> Vec<(String, std::ops::Range<usize>)> {
        parse(source)
            .1
            .errors
            .iter()
            .map(|e| (e.message.clone(), e.gap.start().into()..e.gap.end().into()))
            .collect()
    }

    #[test]
    fn a_carriage_return_alone_ends_a_line() {
        for source in ["a: b\rc: d\r", "a:\r  b: c\rd: e\r", "a:\r- b\r"] {
            assert_eq!(errors_of(source), [], "{source:?}");
        }
    }

    #[test]
    fn a_token_taken_as_an_error_moves_the_parse_past_it() {
        let e = |m: &str, gap: std::ops::Range<usize>| (m.to_owned(), gap);
        assert_eq!(
            errors_of("a:\n  ] b\n  c: d\n"),
            [
                e("unexpected", 2..5),
                e("unexpected content after a value on the same line", 6..7),
                e("unexpected indentation", 8..11),
            ]
        );
        assert_eq!(
            errors_of("a: ]\n  b\n"),
            [e("unexpected", 2..3), e("unexpected indentation", 4..7)]
        );
    }

    /// The messages of `source`'s syntax errors.
    fn errors(source: &str) -> Vec<String> {
        crate::debug_errors(source)
            .into_iter()
            .map(|e| e.message)
            .collect()
    }

    #[test]
    fn a_key_may_carry_properties_and_be_an_alias() {
        assert_eq!(errors("&a b: c\n"), Vec::<String>::new());
        assert_eq!(errors("&a !t b: c\n"), Vec::<String>::new());
        assert_eq!(errors("&k a: 1\n*k : 2\n"), Vec::<String>::new());
    }

    #[test]
    fn a_block_keys_colon_is_on_its_line() {
        assert_eq!(
            errors("a\n: b\n"),
            ["unexpected content after the document's value"]
        );
    }

    /// The tree's nodes, kinds only, nested in parentheses.
    fn shape(source: &str) -> String {
        fn walk(node: &SyntaxNode, out: &mut String) {
            let _ = write!(out, "{:?}", node.kind());
            let children: Vec<SyntaxNode> = node.children().collect();
            if !children.is_empty() {
                out.push('(');
                for (n, child) in children.iter().enumerate() {
                    if n > 0 {
                        out.push(' ');
                    }
                    walk(child, out);
                }
                out.push(')');
            }
        }
        let mut out = String::new();
        walk(&parse(source).0, &mut out);
        out
    }

    #[test]
    fn a_byte_order_mark_takes_no_column() {
        assert_eq!(errors("\u{feff}a: 1\nb: 2\n"), Vec::<String>::new());
        assert_eq!(
            shape("\u{feff}a: 1\nb: 2\n"),
            shape("a: 1\nb: 2\n"),
            "the mark is trivia of the same tree"
        );
        // Any other first token keeps its columns: an indented first key is deeper than the
        // next line's.
        assert_eq!(
            errors("  a: 1\nb: 2\n"),
            ["unexpected content after the document's value"]
        );
    }

    #[test]
    fn the_lexings_are_yamls_tokens_and_then_the_cut_scalars() {
        let source = "detection:\n  s:\n    a|re: x\n";
        let whole = vec![
            (K::PLAIN, 0..9),
            (K::COLON, 9..10),
            (K::NEWLINE, 10..11),
            (K::WHITESPACE, 11..13),
            (K::PLAIN, 13..14),
            (K::COLON, 14..15),
            (K::NEWLINE, 15..16),
            (K::WHITESPACE, 16..20),
            (K::PLAIN, 20..24),
            (K::COLON, 24..25),
            (K::WHITESPACE, 25..26),
            (K::PLAIN, 26..27),
            (K::NEWLINE, 27..28),
        ];
        let mut cut = whole.clone();
        cut.splice(
            8..9,
            [
                (K::FIELD_NAME, 20..21),
                (K::PIPE, 21..22),
                (K::MODIFIER, 22..24),
            ],
        );
        assert_eq!(crate::debug_lexings(source), [whole, cut]);
        // Without a scalar to cut there is one lexing.
        assert_eq!(
            crate::debug_lexings("a: b"),
            [[
                (K::PLAIN, 0..1),
                (K::COLON, 1..2),
                (K::WHITESPACE, 2..3),
                (K::PLAIN, 3..4),
            ]]
        );
    }

    #[test]
    fn a_line_in_error_takes_its_block_scalars_body_and_no_other_line() {
        // The header after `b` has no body: the next line's key is an entry of its own.
        assert_eq!(
            shape("a: 'b' |\nc: d\n"),
            "SOURCE_FILE(DOCUMENT(BLOCK_MAPPING(MAPPING_ENTRY(KEY SCALAR) ERROR MAPPING_ENTRY(KEY SCALAR))))"
        );
        // Here it has one, which is in the error too.
        let (root, parse) = parse("a: 'b' |\n  x\nc: d\n");
        let in_error: Vec<String> = root
            .descendants()
            .filter(|n| n.kind() == K::ERROR)
            .map(|n| n.text().to_string())
            .collect();
        assert_eq!(in_error, ["|\n  x"]);
        assert_eq!(parse.errors.len(), 1);
    }

    #[test]
    fn properties_alone_on_a_line_hold_the_next_lines_value() {
        // The document's value: a mapping on the line after its anchor, at the margin.
        assert_eq!(errors("&a\nb: 1\n"), Vec::<String>::new());
        assert_eq!(
            shape("&a\nb: 1\n"),
            "SOURCE_FILE(DOCUMENT(BLOCK_MAPPING(MAPPING_ENTRY(KEY SCALAR))))"
        );
        // A key's: a sequence at the key's column is its value, a key at that column its
        // sibling.
        assert_eq!(errors("a: &x\n- 1\n"), Vec::<String>::new());
        assert_eq!(
            shape("a: &x\n- 1\n"),
            "SOURCE_FILE(DOCUMENT(BLOCK_MAPPING(MAPPING_ENTRY(KEY BLOCK_SEQUENCE(SEQUENCE_ENTRY(SCALAR))))))"
        );
        assert_eq!(
            shape("a: &x\nb: 1\n"),
            "SOURCE_FILE(DOCUMENT(BLOCK_MAPPING(MAPPING_ENTRY(KEY SCALAR) MAPPING_ENTRY(KEY SCALAR))))"
        );
        // At the end of the text, and before a flow collection's separators.
        assert_eq!(errors("a: &x\n"), Vec::<String>::new());
        assert_eq!(errors("a: [&x, &y]\nb: {&z : 1}\n"), Vec::<String>::new());
    }

    #[test]
    fn a_key_takes_at_most_two_properties() {
        // Two: the key is the mapping's first, at the first property's column.
        assert_eq!(errors("&a !t k: 1\nz: 2\n"), Vec::<String>::new());
        // Three: they are the mapping's, which starts at the key, so the next line's key at
        // the margin is past the document's value.
        assert_eq!(
            errors("&a !t &b k: 1\nz: 2\n"),
            ["unexpected content after the document's value"]
        );
    }

    #[test]
    fn an_unclosed_quote_as_a_flow_key_says_so() {
        assert_eq!(
            errors("a: {'b\n"),
            [
                "the quoted string is never closed",
                "the flow mapping is never closed: missing `}`"
            ]
        );
    }

    #[test]
    fn a_dash_on_the_next_line_at_the_column_is_the_next_entry() {
        assert_eq!(
            shape("-\n- b\n"),
            "SOURCE_FILE(DOCUMENT(BLOCK_SEQUENCE(SEQUENCE_ENTRY SEQUENCE_ENTRY(SCALAR))))"
        );
        assert_eq!(
            shape("-\n  - b\n"),
            "SOURCE_FILE(DOCUMENT(BLOCK_SEQUENCE(SEQUENCE_ENTRY(BLOCK_SEQUENCE(SEQUENCE_ENTRY(SCALAR))))))"
        );
    }

    #[test]
    fn a_flow_key_without_a_value_is_whole() {
        assert_eq!(errors("x: {a:}\ny: {a:, b: 1}\n"), Vec::<String>::new());
        assert_eq!(
            shape("x: {a:}\n"),
            "SOURCE_FILE(DOCUMENT(BLOCK_MAPPING(MAPPING_ENTRY(KEY FLOW_MAPPING(MAPPING_ENTRY(KEY))))))"
        );
    }

    #[test]
    fn a_quoted_key_takes_its_context_by_its_text_with_its_escapes_read() {
        let condition = "MAPPING_ENTRY(KEY CONDITION(NAME_REF))";
        let search =
            "MAPPING_ENTRY(KEY SEARCH_IDENTIFIER(BLOCK_MAPPING(MAPPING_ENTRY(FIELD_KEY SCALAR))))";
        let detection = |entries: &str| {
            format!(
                "SOURCE_FILE(DOCUMENT(BLOCK_MAPPING(MAPPING_ENTRY(KEY DETECTION(BLOCK_MAPPING({entries}))))))"
            )
        };
        for key in [
            "condition",
            "'condition'",
            "\"condition\"",
            "\"\\x63ondition\"",
            "\"\\u0063ondition\"",
        ] {
            let source = format!("detection:\n  sel:\n    a: 1\n  {key}: sel\n");
            assert_eq!(
                shape(&source),
                detection(&format!("{search} {condition}")),
                "{key}"
            );
        }
        assert_eq!(
            shape("\"\\x64etection\":\n  sel:\n    a: 1\n"),
            detection(search)
        );
        // In a flow mapping too.
        assert_eq!(
            shape("detection: {sel: {a: 1}, \"\\x63ondition\": sel}\n"),
            "SOURCE_FILE(DOCUMENT(BLOCK_MAPPING(MAPPING_ENTRY(KEY DETECTION(FLOW_MAPPING(\
             MAPPING_ENTRY(KEY SEARCH_IDENTIFIER(FLOW_MAPPING(MAPPING_ENTRY(FIELD_KEY SCALAR)))) \
             MAPPING_ENTRY(KEY CONDITION(NAME_REF))))))))"
        );
        // A single-quoted key reads no backslash escape: this one is a search identifier.
        assert_eq!(
            shape("detection:\n  '\\x63ondition': sel\n"),
            detection("MAPPING_ENTRY(KEY SEARCH_IDENTIFIER(SCALAR))")
        );
    }

    #[test]
    fn a_conditions_flow_sequence_holds_conditions() {
        let source = "detection:\n  sel:\n    a: b\n  condition: [sel, 'sel']\n";
        assert_eq!(errors(source), Vec::<String>::new());
        assert_eq!(
            shape(source),
            "SOURCE_FILE(DOCUMENT(BLOCK_MAPPING(MAPPING_ENTRY(KEY DETECTION(BLOCK_MAPPING(\
             MAPPING_ENTRY(KEY SEARCH_IDENTIFIER(BLOCK_MAPPING(MAPPING_ENTRY(FIELD_KEY SCALAR)))) \
             MAPPING_ENTRY(KEY FLOW_SEQUENCE(CONDITION(NAME_REF) CONDITION(NAME_REF)))))))))"
        );
    }

    #[test]
    fn an_unclosed_quoted_condition_says_so() {
        assert_eq!(
            errors("detection:\n  condition: 'sel\n"),
            ["the quoted string is never closed"]
        );
    }

    #[test]
    fn and_and_or_are_no_operand() {
        for word in ["and", "or"] {
            assert_eq!(
                errors(&format!("detection:\n  condition: {word}\n")),
                ["expected a condition", "unexpected in a condition"],
                "{word}"
            );
        }
        // `not` is an operator with no operand.
        assert_eq!(
            errors("detection:\n  condition: not\n"),
            ["expected a condition after `not`"]
        );
    }
}

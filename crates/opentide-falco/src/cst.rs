//! Falco's concrete syntax tree: a parser over [`opentide_parse`] that
//! follows `grammars/tree-sitter-opentide-falco/grammar.js` (libsinsp's
//! condition grammar), and what the editor reads from the tree: the field
//! names. The highlight captures are `highlight.rs`'s, handed out by the one
//! walk of `check.rs`.
//!
//! The tree recovers: its errors place the broken pieces for the editor. Its
//! verdict is libsinsp's (#1612): the parse also follows libsinsp's parser
//! (`userspace/libsinsp/filter/parser.cpp`) as far as its first failure, and
//! records it as a [`Refusal`], libsinsp's message at libsinsp's cursor, byte
//! for byte. The checks read the tree through the typed AST of
//! `falco.ungram` ([`crate::lower`]).
//!
//! `or` < `and` < `not`; a run of `and` (or `or`) is one flat node, so a
//! 20,000-term chain is not 20,000 levels deep.

use crate::expr::{MODIFIERS, unescape_str};
use crate::lexer::lex;
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use opentide_parse::{
    Grammar, Input, LastParse, Parse, Parser, TokenSet, build, debug_errors, debug_tree,
};
use rowan::{NodeOrToken, TextRange, TextSize};
use std::collections::BTreeSet;
use std::ops::{Deref, DerefMut};
use std::rc::Rc;
use vstd::prelude::*;

verus! {

/// The parser's input: `source`'s lexemes, which tile it (`lex`'s `ensures`).
fn input(source: &str, grammar: Grammar) -> Input<'_> {
    Input::new(source, lex(source), grammar)
}

} // verus!

/// Nesting deeper than this is one error. libsinsp's own limit is 100
/// frames of its descent ([`LIBSINSP_MAX_DEPTH`], a [`Refusal`]); the floor
/// every language keeps is `deep_queries`' `NESTING_CEILING`. A level of
/// parentheses is six frames of this descent (`group`, `expression`, the `or`
/// and `and` `chain`s, `unary`, `check`) and a transformer one (`call`,
/// `transformer_argument`); a level is at most four nodes of the tree (`m or
/// m and not (`: or, and, not, the parentheses), so the tree stays near 2,050
/// levels, under [`opentide_parse::MAX_TREE_DEPTH`].
pub(crate) const MAX_DEPTH: u32 = 512;

/// libsinsp's `max_depth`: a frame of its descent at this depth fails.
const LIBSINSP_MAX_DEPTH: u32 = 100;

const UNEXPECTED: &str = "unexpected";

/// What ends a bare string: delimiters, `=`, quotes. A transformer's name
/// holds its `(`.
const VALUE_STOP: TokenSet = K::set(&[
    K::LParen,
    K::RParen,
    K::Comma,
    K::Eq,
    K::QuotedString,
    K::ErrorToken,
    K::TransformerName,
]);
/// What ends a field argument's value: brackets and quotes.
const ARGUMENT_STOP: TokenSet = K::set(&[K::LBracket, K::RBracket, K::QuotedString, K::ErrorToken]);
const OPERAND_START: TokenSet =
    K::set(&[K::LParen, K::FieldName, K::TransformerName, K::Identifier]);

/// The string operators (a modifier may follow them).
const COMPARISON_WORDS: [&str; 9] = [
    "contains",
    "icontains",
    "bcontains",
    "startswith",
    "bstartswith",
    "endswith",
    "glob",
    "iglob",
    "regex",
];
const LIST_WORDS: [&str; 3] = ["in", "intersects", "pmatch"];

/// libsinsp's messages, word for word (`parser.cpp`).
mod says {
    pub(super) const EMPTY: &str = "filter input string is empty";
    pub(super) const DEPTH: &str = "exceeded max depth limit of 100";
    pub(super) const CHECK: &str = "expected a '(' token, a field check, or an identifier";
    pub(super) const CLOSE: &str = "expected a ')' token";
    pub(super) const CLOSE_TRANSFORMER: &str = "expected a ')' token closing the transformer";
    pub(super) const CLOSE_LIST: &str = "expected ')'";
    pub(super) const FIELD_ARGUMENT: &str =
        "expected a valid field argument: a quoted string or a bare string";
    pub(super) const CLOSE_ARGUMENT: &str = "expected a ']' token";
    pub(super) const TRANSFORMER_ARGUMENT: &str = "expected field transformer argument: field, transformer, quoted string, number, or transformer list";
    pub(super) const LIST_ARGUMENT: &str =
        "expected transformer list argument: field, transformer, quoted string, or number";
    pub(super) const OPERATOR: &str = "expected a valid check operator: one of 'exists', '<=', '<', '>=', '>', '==', '=', '!=', 'glob', 'iglob', 'contains', 'icontains', 'bcontains', 'startswith', 'bstartswith', 'endswith', 'regex', 'intersects', 'in', 'pmatch'";
    pub(super) const NUMBER: &str = concat!(
        "expected a number value or a field with a valid transformer: ",
        "'val', 'tolower', 'toupper', 'b64', 'basename', 'len', 'join', 'concat', 'getopt'"
    );
    pub(super) const STRING: &str = concat!(
        "expected a string value or a field with a valid transformer: ",
        "'val', 'tolower', 'toupper', 'b64', 'basename', 'len', 'join', 'concat', 'getopt'"
    );
    pub(super) const STRING_ITEM: &str = "expected a string value";
    pub(super) const LIST_OR_IDENTIFIER: &str = "expected a list or an identifier";
    pub(super) const LIST: &str = concat!(
        "expected a list, an identifier, or a field with a valid transformer: ",
        "'val', 'tolower', 'toupper', 'b64', 'basename', 'len', 'join', 'concat', 'getopt'"
    );
    pub(super) const VAL_FIELD: &str = "expected a field within 'val' transformer";
}

/// libsinsp's refusal of a text: its message and where its cursor stopped,
/// byte for byte (`parser::parse`'s `sinsp_exception` in libsinsp). The message is
/// written when it is read ([`Refusal::message`]): a parse alone allocates
/// none.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Refusal {
    said: Said,
    /// libsinsp's cursor: the byte offset where it stopped.
    pub(crate) offset: usize,
}

/// What libsinsp's message says.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Said {
    Words(&'static str),
    /// `unexpected token after '<last>', expecting 'or', 'and'`.
    Unexpected(Last),
    /// What `unescape_str` says of the quoted string at the range.
    Escape(TextRange),
}

impl Refusal {
    /// libsinsp's message, for the text `source` this refusal is of.
    pub(crate) fn message(&self, source: &str) -> String {
        match self.said {
            Said::Words(words) => words.to_owned(),
            Said::Unexpected(last) => format!(
                "unexpected token after '{}', expecting 'or', 'and'",
                last.text(source)
            ),
            Said::Escape(range) => unescape_str(piece(source, range).as_bytes())
                .err()
                .unwrap_or_default(),
        }
    }
}

/// `source[range]`, a token's range: char boundaries.
fn piece(source: &str, range: TextRange) -> &str {
    source
        .get(std::ops::Range::<usize>::from(range))
        .unwrap_or_default()
}

/// A tree, its parse, and libsinsp's refusal of the text, if it refuses it.
pub(crate) type Parsed = (SyntaxNode, Parse, Option<Refusal>);

#[cfg(test)]
thread_local! {
    /// The trees built on this thread: the work count of an analysis.
    pub(crate) static TREE_PARSES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The parse of `source`, shared by the highlighting and the fields of one
/// text (one parse per text, epic #1219): the last parse on this thread is
/// kept.
pub(crate) fn parse_memo(source: &str) -> Rc<Parsed> {
    thread_local! {
        static LAST: LastParse<Parsed> = const { LastParse::new() };
    }
    LAST.with(|last| last.get(source, parse))
}

/// The toolkit's settings for Falco's grammar.
pub(crate) const GRAMMAR: Grammar = Grammar {
    eof: K::Eof.raw(),
    error: K::Error.raw(),
    trivia: K::set(&[K::Whitespace]),
    max_depth: MAX_DEPTH,
};

/// Parses `source`, a rule's condition: one that starts with `and` or `or`
/// is a tuning's fragment, which libsinsp reads after the tuned rule's.
pub(crate) fn parse(source: &str) -> Parsed {
    parse_with(source, true)
}

/// Parses `source` as a condition of its own: a macro's, an exception's.
pub(crate) fn parse_plain(source: &str) -> Parsed {
    parse_with(source, false)
}

/// Parses the field or transformer that starts `source`, as libsinsp's
/// formatter reads an output's `%` token (`parse_field_or_transformer`,
/// partially): what follows it is left unread, plain tokens of the root.
pub(crate) fn parse_operand(source: &str) -> Parsed {
    let input = input(source, GRAMMAR);
    let mut p = P::new(&input, false);
    let m = p.start();
    // `parse_field_or_transformer`'s own frame.
    p.frame(At::End);
    let at_start = start_of_current(&p) == 0;
    if at_start && at(&p, K::FieldName) {
        p.frame(At::TokenEnd);
        field(&mut p);
        p.leave();
    } else if at_start && at(&p, K::TransformerName) && !is_val(&p) {
        call(&mut p, Call::Check);
    } else {
        p.refuse(0, "unexpected token after '");
    }
    p.leave();
    while !p.at_eof() {
        p.tree.bump();
    }
    m.complete(&mut p, K::SourceFile.raw());
    let refusal = p.refusal.take();
    let parse = build(&input, p.tree.finish());
    (SyntaxNode::new_root(parse.green.clone()), parse, refusal)
}

fn parse_with(source: &str, fragments: bool) -> Parsed {
    #[cfg(test)]
    TREE_PARSES.set(TREE_PARSES.get() + 1);
    let input = input(source, GRAMMAR);
    let mut p = P::new(&input, fragments);
    source_file(&mut p);
    let refusal = p.refusal.take();
    let parse = build(&input, p.tree.finish());
    (SyntaxNode::new_root(parse.green.clone()), parse, refusal)
}

/// `source`'s tree and its errors as text, for snapshots.
#[must_use]
pub fn debug_parse(source: &str) -> String {
    let (root, parse, _) = parse(source);
    let mut out = debug_tree(&root, K::name);
    let errors = debug_errors(&parse.errors, |k| K::from_raw(k).name());
    if !errors.is_empty() {
        out.push_str("errors:\n");
        out.push_str(&errors);
    }
    out
}

/// Where libsinsp's cursor is as a frame of its descent starts.
#[derive(Clone, Copy)]
enum At {
    /// Past the blanks after the last token read.
    Cursor,
    /// At the end of the last token read.
    End,
    /// At the end of the current token, which the frame reads first.
    TokenEnd,
}

/// libsinsp's last token: a piece of the source, or a quoted string, which
/// libsinsp keeps unescaped.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Last {
    Plain(TextRange),
    Quoted(TextRange),
}

impl Last {
    /// The token's text, as libsinsp keeps it.
    fn text(self, source: &str) -> std::borrow::Cow<'_, str> {
        match self {
            Last::Plain(r) => piece(source, r).into(),
            Last::Quoted(r) => unescape_str(piece(source, r).as_bytes())
                .map(|b| String::from_utf8_lossy(&b).into_owned())
                .unwrap_or_default()
                .into(),
        }
    }
}

/// The grammar's parser, and what it follows of libsinsp's: the end of the
/// last token read (libsinsp's cursor before its blanks), its last token, the
/// depth of its descent, and the `(` open where a stray token is a missing
/// `)`. The first failure is the [`Refusal`].
struct P<'i> {
    tree: Parser<'i>,
    refusal: Option<Refusal>,
    last: Last,
    end: usize,
    depth: u32,
    groups: u32,
    /// Whether the last `or` chain ended with `or(...)`, after which
    /// libsinsp's `or` loop reads no `and`.
    or_paren: bool,
    /// Whether the text holds a vertical tab or a form feed, where
    /// libsinsp's cursor may stop short of a token.
    stops: bool,
    /// Whether a text that starts with `and` or `or` is a tuning's fragment.
    fragments: bool,
}

impl<'i> Deref for P<'i> {
    type Target = Parser<'i>;
    fn deref(&self) -> &Parser<'i> {
        &self.tree
    }
}

impl DerefMut for P<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.tree
    }
}

/// libsinsp's `lex_blank`: space, tab, backspace, carriage return, line feed.
fn libsinsp_blank(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | 8 | b'\r' | b'\n')
}

/// POSIX `[[:space:]]`, which libsinsp's regexes read.
fn posix_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 11 | 12 | b'\r')
}

impl<'i> P<'i> {
    fn new(input: &'i Input<'i>, fragments: bool) -> Self {
        P {
            tree: Parser::new(input),
            refusal: None,
            last: Last::Plain(TextRange::default()),
            end: 0,
            depth: 0,
            groups: 0,
            or_paren: false,
            stops: input.source().bytes().any(|b| matches!(b, 11 | 12)),
            fragments,
        }
    }

    fn bump(&mut self) {
        if let Some(r) = self.tree.current_range() {
            self.end = usize::from(r.end());
            self.last = Last::Plain(r);
        }
        self.tree.bump();
    }

    fn bump_as(&mut self, kind: K) {
        if let Some(r) = self.tree.current_range() {
            self.end = usize::from(r.end());
            self.last = Last::Plain(r);
        }
        self.tree.bump_as(kind.raw());
    }

    fn eat(&mut self, kind: K) -> bool {
        // `at` records what the parser looked for (the error's expected set).
        if !self.tree.at(kind.raw()) {
            return false;
        }
        self.bump();
        true
    }

    /// libsinsp's cursor once its blanks are read.
    fn cursor(&self) -> usize {
        let bytes = self.tree.source().as_bytes();
        let mut at = self.end;
        while bytes.get(at).copied().is_some_and(libsinsp_blank) {
            at += 1;
        }
        at
    }

    /// Where libsinsp's cursor stops before the current token (or the end):
    /// at a vertical tab or a form feed, which its `lex_blank` does not read.
    fn blocked(&self) -> Option<usize> {
        if !self.stops {
            return None;
        }
        let next = start_of_current(self);
        let here = self.cursor();
        (here < next).then_some(here)
    }

    /// Records `message` where libsinsp's cursor stops short of the current
    /// token: nothing lexes at a vertical tab or a form feed.
    fn gate(&mut self, message: &'static str) {
        if let Some(here) = self.blocked() {
            self.refuse(here, message);
        }
    }

    /// [`Self::gate`] for a token where the condition could be complete:
    /// libsinsp's `and` and `or` loops and its `)` or end.
    fn gate_stray(&mut self) {
        if self.blocked().is_some() {
            let end = self.end;
            self.stray(end);
        }
    }

    /// Records libsinsp's failure, unless it failed before.
    fn refuse(&mut self, offset: usize, words: &'static str) {
        self.refuse_saying(offset, Said::Words(words));
    }

    fn refuse_saying(&mut self, offset: usize, said: Said) {
        if self.refusal.is_none() {
            self.refusal = Some(Refusal { said, offset });
        }
    }

    /// A token where the condition is complete, at `at`: libsinsp reads on
    /// with `and` and `or` (a prefix of a word, then a blank or a `(`), then
    /// wants the `)` of the parentheses it is in, or the end of the text.
    fn stray(&mut self, at: usize) {
        if self.refusal.is_some() {
            return;
        }
        let bytes = self.tree.source().as_bytes();
        let mut at = at;
        while bytes.get(at).copied().is_some_and(libsinsp_blank) {
            at += 1;
        }
        let rest = bytes.get(at..).unwrap_or_default();
        if !self.or_paren && rest.starts_with(b"and") {
            self.refuse(at + 3, "expected blank or '(' after 'and'");
        } else if rest.starts_with(b"or") {
            self.refuse(at + 2, "expected blank or '(' after 'or'");
        } else if self.groups > 0 {
            self.refuse(at, says::CLOSE);
        } else {
            let last = self.last;
            self.refuse_saying(at, Said::Unexpected(last));
        }
    }

    /// Enters a frame of libsinsp's descent (`depth_guard`), its cursor
    /// `at`, found only where the frame fails.
    fn frame(&mut self, at: At) {
        self.depth += 1;
        if self.depth >= LIBSINSP_MAX_DEPTH {
            let here = match at {
                At::Cursor => self.cursor(),
                At::End => self.end,
                At::TokenEnd => usize::from(end_of_current(self)),
            };
            self.refuse(here, says::DEPTH);
        }
    }

    fn leave(&mut self) {
        self.depth -= 1;
    }

    /// A frame entered and left at once: libsinsp's attempt at a
    /// transformer (`try_parse_transformer_or_val`) where none stands.
    fn probe(&mut self) {
        self.frame(At::Cursor);
        self.leave();
    }

    /// Whether `b` (the byte after the current token) follows it.
    fn byte_after(&self, b: fn(u8) -> bool) -> bool {
        self.tree.current_range().is_some_and(|r| {
            self.tree
                .source()
                .as_bytes()
                .get(usize::from(r.end()))
                .copied()
                .is_some_and(b)
        })
    }
}

fn word(p: &Parser<'_>, text: &str) -> bool {
    p.nth(0) == K::Identifier.raw() && p.nth_text(0) == text
}

fn at(p: &Parser<'_>, kind: K) -> bool {
    p.nth(0) == kind.raw()
}

/// The start of the current token (the end of the text at its end).
fn start_of_current(p: &Parser<'_>) -> usize {
    p.current_range()
        .map_or(p.source().len(), |r| usize::from(r.start()))
}

/// A quoted string, when the current token is one. libsinsp unescapes it as
/// it lexes it and refuses an escape it cannot read (`unescape_str`), with
/// its cursor past the string: that string is an error in the tree.
fn quoted(p: &mut P<'_>) -> bool {
    if !p.tree.at(K::QuotedString.raw()) {
        return false;
    }
    let text = p.current_text();
    let range = p.current_range().unwrap_or_default();
    match text
        .contains('\\')
        .then(|| unescape_str(text.as_bytes()))
        .and_then(Result::err)
    {
        Some(message) => {
            p.refuse_saying(usize::from(range.end()), Said::Escape(range));
            p.end = usize::from(range.end());
            p.err_and_bump(message);
        }
        None => {
            p.bump();
            p.last = Last::Quoted(range);
        }
    }
    true
}

/// Whether the current token is `kind` and starts at `end`: libsinsp reads
/// `[` and the operator's second `=` only when nothing comes between.
fn adjacent(p: &Parser<'_>, end: TextSize, kind: K) -> bool {
    at(p, kind) && p.current_range().is_some_and(|r| r.start() == end)
}

/// The end of the current token, which the caller is about to consume.
fn end_of_current(p: &Parser<'_>) -> TextSize {
    p.current_range()
        .map_or_else(|| TextSize::from(0), |r| r.end())
}

/// What precedes a condition: nothing, or a tuning's leading `and` or `or`,
/// which libsinsp reads after the tuned rule's condition
/// (`tuned_rule_condition and ...`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Lead {
    None,
    And,
    Or,
}

fn source_file(p: &mut P<'_>) {
    let m = p.start();
    if p.source().is_empty() {
        p.refuse(0, says::EMPTY);
    }
    let fragment = p.fragments && crate::loader::leading_bool_op(p.source()).is_some();
    if fragment && (p.blocked().is_some() || !(word(p, "and") || word(p, "or"))) {
        // libsinsp reads the tuned rule's condition, then stops (at a space
        // its `lex_blank` does not read).
        let here = p.cursor();
        p.refuse(
            here,
            "unexpected token after 'tuned_rule_condition', expecting 'or', 'and'",
        );
    }
    if p.at_eof() {
        // Blanks alone: libsinsp's `parse_check` finds nothing.
        let here = p.cursor();
        p.refuse(here, says::CHECK);
    } else if fragment && (word(p, "and") || word(p, "or")) {
        // A tuning's condition is a fragment that starts with `and` or `or`
        // and a blank or a `(` (`check.rs`'s `leading_bool_op`); `and`
        // alone is a macro's name, as libsinsp reads it.
        let f = p.start();
        let lead = if word(p, "and") { Lead::And } else { Lead::Or };
        p.bump_as(if lead == Lead::And { K::AndKw } else { K::OrKw });
        expression(p, lead);
        f.complete(p, K::AppendFragment.raw());
    } else {
        expression(p, Lead::None);
    }
    // What follows a complete condition cannot continue it: skip a token, and
    // read on.
    if !p.at_eof() || p.blocked().is_some() {
        let end = p.end;
        p.stray(end);
    }
    while !p.at_eof() {
        p.err_and_bump(UNEXPECTED);
        if p.at_set(OPERAND_START) {
            expression(p, Lead::None);
        }
    }
    m.complete(p, K::SourceFile.raw());
}

/// `parse_or`; after `lead`, the condition goes on from libsinsp's loop of
/// that keyword.
fn expression(p: &mut P<'_>, lead: Lead) {
    p.frame(At::Cursor);
    let m = p.start();
    let mut paren = if lead == Lead::Or {
        after_keyword(p, "or", and_chain)
    } else {
        and_chain(p, lead);
        false
    };
    let mut operands = 1;
    while word(p, "or") {
        p.gate_stray();
        p.bump_as(K::OrKw);
        paren = after_keyword(p, "or", and_chain);
        operands += 1;
    }
    p.or_paren = paren;
    if operands > 1 {
        m.complete(p, K::OrExpression.raw());
    } else {
        m.abandon(p);
    }
    p.leave();
}

/// `parse_and`.
fn and_chain(p: &mut P<'_>, lead: Lead) {
    p.frame(At::Cursor);
    let m = p.start();
    if lead == Lead::And {
        let _ = after_keyword(p, "and", |p, _| unary(p));
    } else {
        unary(p);
    }
    let mut operands = 1;
    while word(p, "and") {
        p.gate_stray();
        p.bump_as(K::AndKw);
        let _ = after_keyword(p, "and", |p, _| unary(p));
        operands += 1;
    }
    if operands > 1 {
        m.complete(p, K::AndExpression.raw());
    } else {
        m.abandon(p);
    }
    p.leave();
}

/// The operand after `and` or `or`, which libsinsp reads with a blank after
/// the keyword, or a `(` right after it: then the parentheses alone
/// (`parse_embedded_remainder`), not what follows them: whether it did.
fn after_keyword(p: &mut P<'_>, kw: &str, operand: fn(&mut P<'_>, Lead)) -> bool {
    let bytes = p.source().as_bytes();
    let after = bytes.get(p.end).copied();
    if after.is_some_and(libsinsp_blank) {
        operand(p, Lead::None);
    } else if after == Some(b'(') {
        embedded(p);
        return true;
    } else {
        let here = p.end;
        p.refuse(
            here,
            if kw == "and" {
                "expected blank or '(' after 'and'"
            } else {
                "expected blank or '(' after 'or'"
            },
        );
        operand(p, Lead::None);
    }
    false
}

/// Whether the current token is the keyword `not`: libsinsp reads it with a
/// POSIX space or a `(` right after it, and as a macro's name otherwise (`a
/// and not` is `a and <the macro not>`).
fn not_keyword(p: &P<'_>) -> bool {
    word(p, "not") && (p.byte_after(posix_space) || paren_touches(p))
}

/// Whether a `(` touches the end of the current token.
fn paren_touches(p: &Parser<'_>) -> bool {
    p.nth(1) == K::LParen.raw()
        && p.current_range()
            .zip(p.nth_range(1))
            .is_some_and(|(this, next)| next.start() == this.end())
}

/// `parse_not`: `not` (any number) then a check, as one node; `not(` takes
/// the parentheses alone.
fn unary(p: &mut P<'_>) {
    p.frame(At::Cursor);
    p.gate(says::CHECK);
    if !not_keyword(p) {
        check(p);
        p.leave();
        return;
    }
    let m = p.start();
    let mut paren = false;
    let mut first = true;
    // `lex_not_blank` reads on where the last `not` and its spaces ended.
    while not_keyword(p) && (first || start_of_current(p) == p.end) {
        first = false;
        paren = paren_touches(p);
        p.bump_as(K::NotKw);
        if paren {
            break;
        }
        // `lex_not_blank` reads the POSIX spaces after `not`.
        let bytes = p.source().as_bytes();
        let mut end = p.end;
        while bytes.get(end).copied().is_some_and(posix_space) {
            end += 1;
        }
        p.end = end;
    }
    if paren {
        embedded(p);
    } else {
        check(p);
    }
    m.complete(p, K::NotExpression.raw());
    p.leave();
}

/// `parse_check`.
fn check(p: &mut P<'_>) {
    p.frame(At::Cursor);
    p.gate(says::CHECK);
    match p.nth(0) {
        k if k == K::LParen.raw() => embedded(p),
        _ if is_val(p) => {
            // libsinsp reads `val` as a macro's name: the `(` is a stray
            // token.
            let r = p.current_range().unwrap_or_default();
            let paren = usize::from(r.end()) - 1;
            p.last = Last::Plain(TextRange::new(r.start(), r.end() - TextSize::from(1)));
            p.end = paren;
            p.or_paren = false;
            p.stray(paren);
            comparison(p);
        }
        k if k == K::FieldName.raw() || k == K::TransformerName.raw() => comparison(p),
        // A name alone is a macro (`and` and `or` too, where no operator can
        // follow a check).
        k if k == K::Identifier.raw() => {
            let m = p.start();
            p.bump();
            m.complete(p, K::MacroReference.raw());
        }
        _ => {
            let here = p.cursor();
            p.refuse(here, says::CHECK);
            p.err_recover("expected a condition", const { K::set(&[K::RParen]) });
        }
    }
    p.leave();
}

/// `parse_embedded_remainder` at a `(`: the group, read as one node.
fn embedded(p: &mut P<'_>) {
    if !p.enter() {
        return;
    }
    let m = p.start();
    p.bump();
    p.frame(At::End);
    p.groups += 1;
    expression(p, Lead::None);
    close(p);
    p.groups -= 1;
    p.leave();
    m.complete(p, K::ParenthesizedExpression.raw());
    p.exit();
}

/// `)`; anything else before it is one error node.
fn close(p: &mut P<'_>) {
    p.gate_stray();
    if p.eat(K::RParen) {
        return;
    }
    if p.at_eof() {
        let here = p.cursor();
        p.refuse(here, says::CLOSE);
    } else {
        let end = p.end;
        p.stray(end);
        p.err_until(UNEXPECTED, const { K::set(&[K::RParen]) });
        if p.eat(K::RParen) {
            return;
        }
    }
    p.error("missing `)`");
}

/// A field or a transformer, an operator, and its value: libsinsp's
/// `parse_field_remainder` or `parse_field_or_transformer_remainder`, then
/// `parse_condition`.
fn comparison(p: &mut P<'_>) {
    let m = p.start();
    if at(p, K::FieldName) {
        // `parse_field_remainder`, once the name is read.
        p.frame(At::TokenEnd);
        field(p);
        p.leave();
    } else if is_val(p) {
        p.err_and_bump(VAL_ONLY_RIGHT);
    } else {
        call(p, Call::Check);
    }
    p.frame(At::End);
    match operator(p) {
        Operator::Unary => {}
        Operator::Compare(end) => value(p, end),
        Operator::Number => {
            p.frame(At::End);
            number_value(p);
            p.leave();
        }
        Operator::List => {
            p.frame(At::End);
            list_value(p, true);
            p.leave();
        }
        Operator::Missing => {
            let here = p.cursor();
            p.refuse(here, says::OPERATOR);
            p.error("expected an operator");
        }
    }
    p.leave();
    m.complete(p, K::Comparison.raw());
}

const VAL_ONLY_RIGHT: &str = "`val(` takes a field on the right of an operator only";

/// `val(`, which libsinsp reads on the right of an operator only.
fn is_val(p: &Parser<'_>) -> bool {
    at(p, K::TransformerName) && p.nth_text(0) == "val("
}

/// `name`, with its `[argument]` when the `[` follows at once.
fn field(p: &mut P<'_>) {
    let m = p.start();
    let end = end_of_current(p);
    p.bump();
    if adjacent(p, end, K::LBracket) {
        field_argument(p);
    }
    m.complete(p, K::Field.raw());
}

/// `[` and an argument, a quoted string or a bare string, and `]`, with no
/// blank between them: libsinsp's `parse_optional_field_arg` lexes each
/// where the last ended.
fn field_argument(p: &mut P<'_>) {
    let m = p.start();
    let mut end = end_of_current(p);
    p.bump();
    // libsinsp's bare argument holds backspaces, which are no POSIX space.
    let mut leading = usize::from(end);
    while p.source().as_bytes().get(leading) == Some(&8) {
        leading += 1;
    }
    let leading = TextSize::try_from(leading).unwrap_or(end);
    if touches(p, end) && at(p, K::QuotedString) {
        end = end_of_current(p);
        quoted(p);
    } else {
        let value = p.start();
        match (touches(p, end) || (leading > end && touches(p, leading)))
            .then(|| glue_to(p, ARGUMENT_STOP))
            .flatten()
        {
            Some(after) => {
                end = after;
                value.complete(p, K::ArgumentValue.raw());
            }
            None if leading > end => {
                // Backspaces alone.
                end = leading;
                p.end = usize::from(leading);
                value.complete(p, K::ArgumentValue.raw());
            }
            None => {
                value.abandon(p);
                let here = p.end;
                p.refuse(here, says::FIELD_ARGUMENT);
                p.error("expected a field argument");
            }
        }
    }
    if !(touches(p, end) && p.eat(K::RBracket)) {
        let here = p.end;
        p.refuse(here, says::CLOSE_ARGUMENT);
        p.error("missing `]`");
    }
    m.complete(p, K::FieldArgument.raw());
}

/// Whether the current token starts at `end`.
fn touches(p: &Parser<'_>, end: TextSize) -> bool {
    p.current_range().is_some_and(|r| r.start() == end)
}

/// A run of tokens that touch, none of them in `stop`: what libsinsp reads as
/// one bare string. `false` when there is none.
fn glue(p: &mut P<'_>, stop: TokenSet) -> bool {
    glue_to(p, stop).is_some()
}

/// [`glue`], and where the string ends; libsinsp's last token is the string.
fn glue_to(p: &mut P<'_>, stop: TokenSet) -> Option<TextSize> {
    let start = match p.current_range() {
        Some(r) if !stop.contains(p.nth(0)) => r.start(),
        _ => return None,
    };
    let mut end = start;
    while let Some(r) = p.current_range() {
        // libsinsp's bare strings hold backspaces, which are no POSIX space.
        let touching = r.start() == end || backspaces(p.source(), end, r.start());
        if !touching || stop.contains(p.nth(0)) {
            break;
        }
        end = r.end();
        p.bump();
    }
    let mut extent = usize::from(end);
    while p.source().as_bytes().get(extent) == Some(&8) {
        extent += 1;
    }
    let extent = TextSize::try_from(extent).unwrap_or(end);
    p.last = Last::Plain(TextRange::new(start, extent));
    p.end = usize::from(extent);
    Some(extent)
}

/// Whether `source[from..to]` is backspaces, at least one.
fn backspaces(source: &str, from: TextSize, to: TextSize) -> bool {
    source
        .as_bytes()
        .get(usize::from(from)..usize::from(to))
        .is_some_and(|gap| !gap.is_empty() && gap.iter().all(|b| *b == 8))
}

enum Operator {
    Unary,
    /// A string operator, which ends at the offset.
    Compare(TextSize),
    /// `<`, `<=`, `>` or `>=`.
    Number,
    List,
    Missing,
}

/// The operator after a field: `exists`, `=`, `==`, `!=`, `<`, `<=`, `>`,
/// `>=`, a string operator, or a list operator.
fn operator(p: &mut P<'_>) -> Operator {
    p.gate(says::OPERATOR);
    let kind = p.nth(0);
    if kind == K::Identifier.raw() {
        let (node, op) = match p.nth_text(0) {
            "exists" => (K::UnaryOperator, Operator::Unary),
            // libsinsp's `lex_operator_list` reads a word operator only with a
            // blank after it.
            w if COMPARISON_WORDS.contains(&w) => {
                if !blank_follows(p) {
                    return Operator::Missing;
                }
                (K::ComparisonOperator, Operator::Compare(end_of_current(p)))
            }
            w if LIST_WORDS.contains(&w) => (K::ListOperator, Operator::List),
            _ => return Operator::Missing,
        };
        let m = p.start();
        p.bump();
        m.complete(p, node.raw());
        return op;
    }
    // A symbol, with an `=` that touches it: `==`, `!=`, `<=`, `>=`.
    let text = p.nth_text(0);
    if kind != K::Eq.raw() && !(kind == K::Other.raw() && matches!(text, "<" | ">" | "!")) {
        return Operator::Missing;
    }
    let bang = text == "!";
    let number = matches!(text, "<" | ">");
    let touching = p
        .nth_range(1)
        .zip(p.current_range())
        .is_some_and(|(next, this)| next.start() == this.end() && p.nth(1) == K::Eq.raw());
    if bang && !touching {
        // A lone `!` is no operator.
        let m = p.start();
        let here = p.cursor();
        p.refuse(here, says::OPERATOR);
        p.tree.bump();
        m.complete(p, K::Error.raw());
        p.error("expected `!=`");
        return Operator::Missing;
    }
    let m = p.start();
    let mut end = end_of_current(p);
    p.bump();
    if touching {
        end = end_of_current(p);
        p.bump();
    }
    m.complete(p, K::ComparisonOperator.raw());
    if number {
        Operator::Number
    } else {
        Operator::Compare(end)
    }
}

/// A number operator's right side: one number or a transformer, which is all
/// libsinsp's `parse_num_value_or_transformer` lexes. What touches a number
/// is a stray token.
fn number_value(p: &mut P<'_>) {
    if p.blocked().is_some() {
        p.probe();
        p.gate(says::NUMBER);
    }
    if at(p, K::TransformerName) {
        call(p, Call::Value);
        return;
    }
    p.probe();
    p.gate(says::NUMBER);
    if at(p, K::Number) {
        let m = p.start();
        p.bump();
        m.complete(p, K::BareString.raw());
    } else {
        let here = p.cursor();
        p.refuse(here, says::NUMBER);
        p.error("expected a number value or a field with a valid transformer");
    }
}

/// Whether a blank (libsinsp's `lex_blank`) follows the current token.
fn blank_follows(p: &P<'_>) -> bool {
    p.byte_after(libsinsp_blank)
}

/// A string operator's right side, the operator ending at `op_end`: a value,
/// or a modifier and a list.
fn value(p: &mut P<'_>, op_end: TextSize) {
    let m = p.start();
    if modifier_follows(p, op_end) {
        p.bump();
        m.complete(p, K::OperatorModifier.raw());
        // `parse_list_value`, past the modifier and its blank.
        p.frame(At::Cursor);
        list_value(p, false);
        p.leave();
        return;
    }
    m.abandon(p);
    // `parse_str_value_or_transformer`.
    p.frame(At::Cursor);
    if p.blocked().is_some() {
        p.probe();
        p.gate(says::STRING);
    }
    if at_transformer(p) {
        call(p, Call::Value);
    } else if !{
        p.probe();
        p.gate(says::STRING);
        quoted(p)
    } {
        let m = p.start();
        if glue(p, VALUE_STOP) {
            m.complete(p, K::BareString.raw());
            if let Some(paren) = glued_transformer(p) {
                p.stray(paren);
            }
        } else {
            m.abandon(p);
            let here = p.cursor();
            p.refuse(here, says::STRING);
            p.error("expected a value");
        }
    }
    p.leave();
}

/// A transformer's name that touches the bare string just read (`<len(`
/// after a string operator): libsinsp's string goes on to its `(`, where it
/// stops. That `(`, with libsinsp's last token made the whole string.
fn glued_transformer(p: &mut P<'_>) -> Option<usize> {
    let r = p.current_range()?;
    if !at_transformer(p) || usize::from(r.start()) != p.end {
        return None;
    }
    let Last::Plain(glued) = p.last else {
        return None;
    };
    let paren = r.end() - TextSize::from(1);
    p.last = Last::Plain(TextRange::new(glued.start(), paren));
    p.or_paren = false;
    Some(usize::from(paren))
}

/// Whether the current token is a transformer's name.
fn at_transformer(p: &Parser<'_>) -> bool {
    at(p, K::TransformerName)
}

/// libsinsp's `lex_str_op_modifier`, `list_value_follows` and
/// `bool_keyword_follows`: the current token is a modifier when a blank
/// comes before and after it and a list or a list's name follows that is not
/// a boolean keyword. Anything else is a value, and a word after it ends the
/// condition (libsinsp: `unexpected token`).
fn modifier_follows(p: &P<'_>, op_end: TextSize) -> bool {
    let (Some(at_word), Some(next)) = (p.current_range(), p.nth_range(1)) else {
        return false;
    };
    let blank = |from: TextSize, to: TextSize| {
        p.source()
            .as_bytes()
            .get(usize::from(from)..usize::from(to))
            .is_some_and(|gap| !gap.is_empty() && gap.iter().copied().all(libsinsp_blank))
    };
    word_in(p, MODIFIERS)
        && blank(op_end, at_word.start())
        && blank(at_word.end(), next.start())
        && (p.nth(1) == K::LParen.raw()
            || (p.nth_text(1).starts_with(|c: char| c.is_ascii_alphabetic())
                && !bool_keyword(p.nth_text(1))))
}

fn word_in(p: &Parser<'_>, words: &[&str]) -> bool {
    p.nth(0) == K::Identifier.raw() && words.contains(&p.nth_text(0))
}

/// Whether `text` starts with `and`, `or` or `not` and no letter, digit or
/// underscore-free boundary follows (`bool_keyword_follows`: `not_a` counts).
fn bool_keyword(text: &str) -> bool {
    ["and", "or", "not"].iter().any(|kw| {
        text.strip_prefix(kw)
            .is_some_and(|rest| !rest.starts_with(|c: char| c.is_ascii_alphanumeric()))
    })
}

/// A list: `(a, b)`, or a list's name; after a list operator also a transformer.
fn list_value(p: &mut P<'_>, transformers: bool) {
    if p.blocked().is_some() {
        if transformers {
            p.probe();
        }
        p.gate(if transformers {
            says::LIST
        } else {
            says::LIST_OR_IDENTIFIER
        });
    }
    let kind = p.nth(0);
    if kind == K::LParen.raw() {
        value_list(p);
    } else if transformers && kind == K::TransformerName.raw() {
        call(p, Call::Value);
    } else if kind == K::Identifier.raw() {
        if transformers {
            p.probe();
        }
        let m = p.start();
        p.bump();
        m.complete(p, K::ListReference.raw());
    } else {
        if transformers {
            p.probe();
        }
        let here = p.cursor();
        match p.current_range() {
            // libsinsp's `lex_identifier` reads the name before a `.` or a
            // `(`: what follows it is a stray token.
            Some(r)
                if here == usize::from(r.start())
                    && p.current_text()
                        .starts_with(|c: char| c.is_ascii_alphabetic()) =>
            {
                let n = p
                    .current_text()
                    .bytes()
                    .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
                    .count();
                p.last = Last::Plain(TextRange::at(
                    r.start(),
                    TextSize::try_from(n).unwrap_or_default(),
                ));
                p.or_paren = false;
                p.stray(here + n);
            }
            _ => p.refuse(
                here,
                if transformers {
                    says::LIST
                } else {
                    says::LIST_OR_IDENTIFIER
                },
            ),
        }
        p.error("expected a list");
    }
}

/// `try_parse_list_expr`, at its `(`.
fn value_list(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    if !at(p, K::RParen) {
        // The first item's frame: where libsinsp's depth fails, it catches
        // that too, and wants the `)` there.
        let here = p.cursor();
        p.depth += 1;
        if p.depth >= LIBSINSP_MAX_DEPTH {
            p.refuse(here, says::CLOSE);
        }
        p.leave();
    }
    p.gate(says::CLOSE);
    if refused_first_item_closes(p) {
        // libsinsp's `try_parse_list_expr` catches the failure of the first
        // item, and `lex_quoted_str` has moved past the string before
        // `unescape_str` threw: the `)` that touches it closes an empty list.
        p.bump();
    } else if !at(p, K::RParen) {
        let mut first = true;
        loop {
            list_item(p, first);
            first = false;
            p.gate(says::CLOSE);
            if !p.eat(K::Comma) {
                break;
            }
        }
    }
    if !p.eat(K::RParen) {
        let here = p.cursor();
        p.refuse(here, says::CLOSE);
        p.error("missing `)`");
    }
    m.complete(p, K::ValueList.raw());
}

/// Whether the current token, a list's first item, is a quoted string whose
/// escapes libsinsp refuses, and a `)` touches it: no blank, as libsinsp lexes
/// none between its catch and the `)`.
fn refused_first_item_closes(p: &Parser<'_>) -> bool {
    at(p, K::QuotedString)
        && p.nth(1) == K::RParen.raw()
        && p.current_range()
            .zip(p.nth_range(1))
            .is_some_and(|(this, next)| next.start() == this.end())
        && unescape_str(p.current_text().as_bytes()).is_err()
}

/// A list's item (`parse_str_value_or_transformer(true)`). libsinsp catches
/// the failure of the first one, and wants the `)` where it stopped.
fn list_item(p: &mut P<'_>, first: bool) {
    let here = p.cursor();
    if first {
        list_item_rest(p, first, here);
    } else {
        p.frame(At::End);
        p.gate(says::STRING_ITEM);
        list_item_rest(p, first, here);
        p.leave();
    }
}

fn list_item_rest(p: &mut P<'_>, first: bool, here: usize) {
    if first && at(p, K::QuotedString) && unescape_str(p.current_text().as_bytes()).is_err() {
        let end = usize::from(end_of_current(p));
        p.refuse(end, says::CLOSE);
    }
    if quoted(p) {
        return;
    }
    let m = p.start();
    if glue(p, VALUE_STOP) {
        m.complete(p, K::BareString.raw());
        if let Some(paren) = glued_transformer(p) {
            p.refuse(paren, says::CLOSE);
        }
    } else {
        m.abandon(p);
        if at_transformer(p) {
            // libsinsp's bare string is the name, and its `(` is stray.
            let paren = usize::from(end_of_current(p)) - 1;
            p.refuse(paren, says::CLOSE);
        }
        p.refuse(
            here,
            if first {
                says::CLOSE
            } else {
                says::STRING_ITEM
            },
        );
        p.err_recover("expected a value", const { K::set(&[K::Comma, K::RParen]) });
    }
}

/// Where a transformer stands: libsinsp reads it with different frames
/// around it there.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Call {
    /// The left of an operator (`parse_check`).
    Check,
    /// The right of one (`try_parse_transformer_or_val`).
    Value,
    /// A transformer's argument (`parse_field_transformer_arg`).
    Argument,
    /// A transformer list's item (`parse_transformer_list_arg`).
    ListItem,
}

/// A transformer: `name(` arguments `)`, with an optional `[argument]`.
/// `val(` takes one field and makes a value transformer.
fn call(p: &mut P<'_>, place: Call) {
    if !at(p, K::TransformerName) {
        p.err_recover(
            "expected a transformer",
            const { K::set(&[K::Comma, K::RParen]) },
        );
        return;
    }
    if !p.enter() {
        return;
    }
    let value = p.nth_text(0) == "val(";
    if place == Call::Value {
        // `try_parse_transformer_or_val`.
        p.frame(At::Cursor);
    }
    let m = p.start();
    p.bump();
    if value {
        let here = p.cursor();
        p.gate(says::VAL_FIELD);
        if at(p, K::FieldName) {
            p.frame(At::TokenEnd);
            field(p);
            p.leave();
            p.gate(says::CLOSE_TRANSFORMER);
        } else {
            p.refuse(here, says::VAL_FIELD);
            p.error("expected a field");
        }
    } else {
        // `parse_field_or_transformer_remainder`, its blank read before it
        // but for an argument.
        p.frame(if place == Call::Argument {
            At::End
        } else {
            At::Cursor
        });
        let mut first = true;
        loop {
            // `parse_field_transformer_arg`.
            p.frame(if first { At::Cursor } else { At::End });
            first = false;
            p.gate(says::TRANSFORMER_ARGUMENT);
            transformer_argument(p);
            p.leave();
            p.gate(says::CLOSE_TRANSFORMER);
            if !p.eat(K::Comma) {
                break;
            }
        }
        p.leave();
    }
    let end = end_of_current(p);
    if p.eat(K::RParen) {
        if adjacent(p, end, K::LBracket) {
            field_argument(p);
        }
    } else {
        let here = p.cursor();
        p.refuse(here, says::CLOSE_TRANSFORMER);
        p.error("missing `)`");
    }
    if place == Call::Value {
        p.leave();
    }
    m.complete(
        p,
        if value {
            K::ValueTransformer
        } else {
            K::FieldTransformer
        }
        .raw(),
    );
    p.exit();
}

fn transformer_argument(p: &mut P<'_>) {
    match p.nth(0) {
        k if k == K::FieldName.raw() => {
            p.frame(At::TokenEnd);
            field(p);
            p.leave();
        }
        k if k == K::Number.raw() => p.bump(),
        k if k == K::QuotedString.raw() => drop(quoted(p)),
        k if k == K::LParen.raw() => transformer_list(p),
        _ if is_val(p) => {
            let here = p.cursor();
            p.refuse(here, says::TRANSFORMER_ARGUMENT);
            p.err_and_bump(VAL_ONLY_RIGHT);
        }
        k if k == K::TransformerName.raw() => call(p, Call::Argument),
        _ => {
            let here = p.cursor();
            p.refuse(here, says::TRANSFORMER_ARGUMENT);
            p.err_recover(
                "expected a transformer argument",
                const { K::set(&[K::Comma, K::RParen]) },
            );
        }
    }
}

/// `parse_transformer_list`, at its `(`.
fn transformer_list(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    p.gate(says::LIST_ARGUMENT);
    if !at(p, K::RParen) {
        loop {
            match p.nth(0) {
                k if k == K::FieldName.raw() => {
                    p.frame(At::TokenEnd);
                    field(p);
                    p.leave();
                }
                _ if is_val(p) => {
                    let here = p.cursor();
                    p.refuse(here, says::LIST_ARGUMENT);
                    p.err_and_bump(VAL_ONLY_RIGHT);
                }
                k if k == K::TransformerName.raw() => call(p, Call::ListItem),
                k if k == K::Number.raw() => p.bump(),
                k if k == K::QuotedString.raw() => drop(quoted(p)),
                _ => {
                    let here = p.cursor();
                    p.refuse(here, says::LIST_ARGUMENT);
                    p.err_recover(
                        "expected a list item",
                        const { K::set(&[K::Comma, K::RParen]) },
                    );
                }
            }
            p.gate(says::CLOSE_LIST);
            if !p.eat(K::Comma) {
                break;
            }
            p.gate(says::LIST_ARGUMENT);
        }
    }
    if !p.eat(K::RParen) {
        let here = p.cursor();
        p.refuse(here, says::CLOSE_LIST);
        p.error("missing `)`");
    }
    m.complete(p, K::TransformerList.raw());
}

// ---------------------------------------------------------------------------
// What the editor reads from the tree.

/// Whether `text` is all of `[+-]?[0-9]+([.][0-9]*)?([eE][+-][0-9]+)?` or
/// `0[xX][0-9a-fA-F]+`: the grammar's `number`.
pub(crate) fn is_number(text: &[u8]) -> bool {
    if let [b'0', b'x' | b'X', hex @ ..] = text
        && !hex.is_empty()
        && hex.iter().all(u8::is_ascii_hexdigit)
    {
        return true;
    }
    let digits = |s: &[u8]| s.iter().take_while(|b| b.is_ascii_digit()).count();
    let mut rest = text
        .strip_prefix(b"+")
        .or_else(|| text.strip_prefix(b"-"))
        .unwrap_or(text);
    let n = digits(rest);
    if n == 0 {
        return false;
    }
    rest = &rest[n..];
    if let Some(fraction) = rest.strip_prefix(b".") {
        rest = &fraction[digits(fraction)..];
    }
    if let [b'e' | b'E', b'+' | b'-', exponent @ ..] = rest {
        let n = digits(exponent);
        if n == 0 {
            return false;
        }
        rest = &exponent[n..];
    }
    rest.is_empty()
}

/// Whether the parser found a syntax error in `source`. Not the verdict of
/// the analysis (that is libsinsp's parser): whether the tree is clean.
#[must_use]
pub fn tree_has_error(source: &str) -> bool {
    !parse_memo(source).1.errors.is_empty()
}

/// Every field a condition mentions, in source order, once.
#[must_use]
pub fn tree_fields(source: &str) -> Vec<String> {
    field_names_of(&parse_memo(source).0)
}

fn field_names_of(root: &SyntaxNode) -> Vec<String> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for token in root
        .descendants_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .filter(|t| t.kind() == K::FieldName && t.parent().is_some_and(|p| p.kind() == K::Field))
    {
        let name = token.text().to_string();
        if seen.insert(name.clone()) {
            out.push(name);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{K, NodeOrToken, SyntaxNode, TextSize, is_number};
    use crate::assist::token_at;

    /// Found by review (#1404): the hovered token was found with rowan's
    /// `token_at_offset`, which recurses once per tree level. On a tree
    /// 50,000 levels deep (built by hand: the parser stops near 2,050) that
    /// overflows a 1 MB stack; the loop does not.
    #[test]
    fn the_hovered_token_is_found_in_a_loop() {
        let found = std::thread::Builder::new()
            .stack_size(1 << 20)
            .spawn(|| {
                // `GreenNode::new`, not the builder: its cache hashes a node
                // by recursion.
                let mut green = rowan::GreenNode::new(
                    K::ParenthesizedExpression.raw(),
                    [NodeOrToken::Token(rowan::GreenToken::new(
                        K::Identifier.raw(),
                        "m",
                    ))],
                );
                for _ in 1..50_000 {
                    green = rowan::GreenNode::new(
                        K::ParenthesizedExpression.raw(),
                        [NodeOrToken::Node(green)],
                    );
                }
                let root = SyntaxNode::new_root(green);
                let found = token_at(&root, TextSize::from(0)).map(|t| t.text().to_owned());
                let missing = token_at(&root, TextSize::from(1));
                // Dropping a tree this deep recurses too (rowan's `Arc`s): leak it.
                std::mem::forget(root);
                (found, missing.is_none())
            })
            .map(|t| t.join());
        assert!(matches!(found, Ok(Ok((Some(ref m), true))) if m == "m"));
    }

    #[test]
    fn the_token_after_a_boundary_is_the_hovered_one() {
        // As `token_at_offset(..).right_biased()`: where `a.b` ends and `=`
        // starts, the `=`.
        let root = super::parse_memo("a.b=c").0.clone();
        let at = |o: u32| token_at(&root, TextSize::from(o)).map(|t| t.text().to_owned());
        assert_eq!(at(3).as_deref(), Some("="));
        assert_eq!(at(0).as_deref(), Some("a.b"));
        assert_eq!(at(5), None);
    }

    /// The grammar's `number`, byte for byte: what its regex accepts and what
    /// it does not.
    #[test]
    fn numbers_are_the_grammars() {
        for yes in [
            "0", "+1", "-12", "1.", "1.5", "-1.5e+3", "2E-1", "0x1F", "0XaB",
        ] {
            assert!(is_number(yes.as_bytes()), "{yes}");
        }
        for no in [
            "", "+", "-", ".5", "1e5", "1e+", "1.5.", "0x", "0xg", "1x", "1 ", "1e+3x", "x1",
        ] {
            assert!(!is_number(no.as_bytes()), "{no}");
        }
    }
}

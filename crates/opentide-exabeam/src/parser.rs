//! The Exabeam Query Language's grammar: the one parse of a query, into a
//! lossless rowan tree on [`opentide_parse`] (#1612).
//!
//! Exabeam publishes no grammar and no parser. The reference checker of
//! opentidehq/specifications' exabeam-1.0 reads a query character by
//! character, and its verdict on every conformance query is recorded
//! (`crates/testdata/conformance/exabeam/reference.json`). This grammar reads
//! a query as that checker does, step for step: the tree's first error is the
//! checker's, with its message and offset ([`Parsed::error`]), and the tree's
//! tokens are the checker's tokens. The checks ([`crate::check`]) and the
//! highlighting ([`crate::highlight`]) read the tree.
//!
//! Where a token ends depends on what the grammar expects there (`a-b:c` is a
//! field and its value, `a-b` alone free text; `[1"x TO 2]` has the bound
//! `1"x`), so the grammar reads each token from the text with the scanners of
//! [`crate::lexer`], where it expects one, and records it as a lexeme and an
//! event; [`opentide_parse::build`] replays them into the tree. The blanks
//! between tokens are trivia.
//!
//! The checker stops at its first error. So does the grammar: the rest of the
//! text goes into one error node, cut into the context-free lexer's pieces
//! ([`crate::lexer::lex`]), which the highlighting still reads. A query that
//! starts with `/` is not read at all (`exabeam_leading_slash`): its text is
//! an error node with no error.
//!
//! A run of `AND` (or `OR`) is one flat node, so a 20,000-term chain is not
//! 20,000 levels deep. Groups and `NOT`s nest at most
//! [`MAX_DEPTH`] levels, and a `FOREACH` holds no other.

use crate::lexer::{
    bare_end, cidr_at, field_end, hyphen_word_end, ident_end, is_number, lex, range_to_end,
    runs_on, span, starts_with_in, starts_with_operator, statement_alias, string_end, tail,
    trailing_limit,
};
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use crate::tiling::{Recorded, Tiling};
use opentide_parse::{
    ErrorKind, Event, Grammar, LastParse, Parse, TokenSet, build, debug_errors, debug_tree,
};
use std::rc::Rc;

/// Groups and `NOT`s nested deeper than this are a parse error,
/// so a query cannot exhaust the stack. The reference checker's own recursion
/// limit falls near 200 levels.
pub(crate) const MAX_DEPTH: usize = 200;

/// The clause keywords, in the order a statement takes them.
pub(crate) const CLAUSES: [&str; 7] = [
    "SELECT", "FROM", "WHERE", "AS", "GROUP-BY", "ORDER-BY", "LIMIT",
];
/// Every clause keyword ends a statement's filter (exabeam-1.0: `WHERE a:"b"
/// SELECT c` is `exabeam_clause_order`, not free text).
const STOP: [&str; 8] = [
    "SELECT", "FROM", "WHERE", "AS", "GROUP-BY", "ORDER-BY", "LIMIT", "FOREACH",
];
/// Filter operators: never free text nor a value (exabeam-1.0: a missing operand).
const OPERATOR_WORDS: [&str; 5] = ["AND", "OR", "NOT", "TO", "IN"];
/// The operators that name no field and no function either.
const BOOLEANS: [&str; 3] = ["AND", "OR", "NOT"];

/// Whether `word` is one of `words`, in any case.
fn is_one_of(word: &str, words: &[&str]) -> bool {
    words.iter().any(|w| word.eq_ignore_ascii_case(w))
}

/// The tree's kinds for the toolkit: its end, its error node and its trivia.
#[expect(
    clippy::cast_possible_truncation,
    reason = "MAX_DEPTH is 200: it fits a u32"
)]
pub(crate) const GRAMMAR: Grammar = Grammar {
    eof: K::Eof.raw(),
    error: K::Error.raw(),
    trivia: K::set(&[K::Whitespace]),
    max_depth: MAX_DEPTH as u32,
};

/// The first error: what the reference checker says, and the byte offset it
/// says it at.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ParseError {
    pub(crate) message: String,
    pub(crate) pos: usize,
}

type Read<T> = Result<T, ParseError>;

fn fail<T>(message: impl Into<String>, pos: usize) -> Read<T> {
    Err(ParseError {
        message: message.into(),
        pos,
    })
}

/// An operator `word` at `pos`, where a term should be.
fn missing_operand<T>(word: &str, pos: usize) -> Read<T> {
    fail(
        format!("`{word}` is an operator, not a term: an operand is missing"),
        pos,
    )
}

/// A query's tree, its parse and its first error.
pub(crate) struct Parsed {
    pub(crate) root: SyntaxNode,
    pub(crate) parse: Parse,
    pub(crate) error: Option<ParseError>,
}

/// The parse of `source`, shared by the queries on one text: the last parse
/// on this thread is kept.
pub(crate) fn parse_memo(source: &str) -> Rc<Parsed> {
    thread_local! {
        static LAST: LastParse<Parsed> = const { LastParse::new() };
    }
    LAST.with(|last| last.get(source, parse))
}

#[cfg(test)]
thread_local! {
    /// The parses on this thread: [`parses`].
    static PARSES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many texts were parsed on this thread (a work count, ADR 0014 §7).
#[cfg(test)]
pub(crate) fn parses() -> usize {
    PARSES.get()
}

/// Parses `source`.
pub(crate) fn parse(source: &str) -> Parsed {
    #[cfg(test)]
    PARSES.set(PARSES.get() + 1);
    let mut r = Reader::new(source);
    r.start(Some(K::SourceFile));
    let error = r.top().err();
    if let Some(err) = &error {
        r.events.push(Event::Error {
            kind: ErrorKind::Syntax,
            message: err.message.clone(),
            expected: TokenSet::EMPTY,
            says_expected: false,
        });
        r.unread();
    }
    while let Some(&(_, kind)) = r.open.last() {
        match kind {
            Some(kind) => r.complete(kind),
            None => r.abandon(),
        }
    }
    let input = crate::tiling::input(r.tiles, GRAMMAR);
    let parse = build(&input, r.events);
    Parsed {
        root: SyntaxNode::new_root(parse.green.clone()),
        parse,
        error,
    }
}

/// `source`'s tree and its errors as text, for snapshots.
#[must_use]
pub fn debug_parse(source: &str) -> String {
    let parsed = parse(source);
    let mut out = debug_tree(&parsed.root, K::name);
    let errors = debug_errors(&parsed.parse.errors, |k| K::from_raw(k).name());
    if let Some(err) = &parsed.error {
        out.push_str("errors:\n");
        out.push_str(&format!("{}: {}\n", err.pos, err.message));
    } else if !errors.is_empty() {
        out.push_str("errors:\n");
        out.push_str(&errors);
    }
    out
}

/// Whether the tree has an error in `source`: the parse error the analysis
/// reports, under the `search` profile.
#[must_use]
pub fn tree_has_error(source: &str) -> bool {
    !parse_memo(source).parse.errors.is_empty()
}

/// The tree of `source` when it parses without an error, `None` otherwise: a broken tree's parts
/// are not certain. For `opentide-analysis`'s backtest classification, which reads the tree and
/// never the text. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn syntax_tree(source: &str) -> Option<SyntaxNode> {
    let parsed = parse_memo(source);
    parsed.parse.errors.is_empty().then(|| parsed.root.clone())
}

/// The kind of a punctuation character's token.
fn punctuation(ch: char) -> K {
    match ch {
        '(' => K::LParen,
        ')' => K::RParen,
        '[' => K::LBracket,
        ']' => K::RBracket,
        '{' => K::LBrace,
        '}' => K::RBrace,
        ',' => K::Comma,
        '|' => K::Pipe,
        _ => K::Other,
    }
}

/// The kind of a field operator's token.
fn operator(op: &str) -> K {
    match op {
        "==" => K::EqEq,
        "<=" => K::LtEq,
        ">=" => K::GtEq,
        ":" => K::Colon,
        "=" => K::Eq,
        "<" => K::Lt,
        _ => K::Gt,
    }
}

/// A word at the cursor: text, start, end.
type Word<'a> = (&'a str, usize, usize);

/// The grammar's cursor over the text, and what it records.
struct Reader<'a> {
    text: &'a str,
    pos: usize,
    depth: usize,
    events: Vec<Event>,
    /// The lexemes recorded, and how far they cover the text: a tiling
    /// (`crate::tiling`, proved).
    tiles: Tiling<'a>,
    /// Each open node's start event, and its kind; `None` for a node that
    /// is one only if it gets a second operand (an `OR` or `AND` chain).
    open: Vec<(usize, Option<K>)>,
}

impl<'a> Reader<'a> {
    fn new(text: &'a str) -> Self {
        Reader {
            text,
            pos: 0,
            depth: 0,
            events: Vec::new(),
            tiles: Tiling::new(text, K::Whitespace.raw(), K::Error.raw()),
            open: Vec::new(),
        }
    }

    // -- the tree -------------------------------------------------------------

    fn start(&mut self, kind: Option<K>) {
        self.open.push((self.events.len(), kind));
        self.events.push(Event::Start {
            kind: kind.unwrap_or(K::Error).raw(),
            forward_parent: None,
        });
    }

    /// Closes the innermost open node as `kind`.
    fn complete(&mut self, kind: K) {
        if let Some((at, _)) = self.open.pop() {
            if let Some(Event::Start { kind: k, .. }) = self.events.get_mut(at) {
                *k = kind.raw();
            }
            self.events.push(Event::Finish);
        }
    }

    /// Makes the innermost open node one of `kind`: an `AND` or `OR` chain
    /// once it has its second operand, so an error inside it is inside it.
    fn commit(&mut self, kind: K) {
        if let Some(last) = self.open.last_mut() {
            last.1 = Some(kind);
        }
    }

    /// Drops the innermost open node: its tokens go to its parent.
    fn abandon(&mut self) {
        if let Some((at, _)) = self.open.pop()
            && let Some(event) = self.events.get_mut(at)
        {
            *event = Event::Tombstone;
        }
    }

    /// A token of `kind` over `start..end`, after the blanks before it. One
    /// that starts before the end of the last is an error token from there,
    /// and one inside what is already read is none (`Tiling::token`): the
    /// lexemes never overlap. `Tiling::token` records the blanks itself
    /// unless it records nothing, so they are recorded here only then: one
    /// call per token on the common path (#3225's throughput).
    fn token(&mut self, kind: K, start: usize, end: usize) {
        // Only blanks lie between the covered end and `start` (debug builds); a
        // `start` before the covered end reads as no gap.
        debug_assert!(
            self.text
                .get(self.tiles.covered()..start)
                .is_none_or(|gap| gap.chars().all(char::is_whitespace)),
            "only blanks between tokens: {:?}",
            self.text.get(self.tiles.covered()..start)
        );
        let recorded = match self.tiles.token(kind.raw(), start, end) {
            Recorded::Token => kind,
            Recorded::Error => K::Error,
            Recorded::Nothing => {
                self.tiles.gap(start);
                return;
            }
        };
        self.events.push(Event::Token {
            kind: recorded.raw(),
        });
    }

    /// The text from the last token on, in an error node, cut into the
    /// context-free lexer's pieces.
    fn unread(&mut self) {
        self.start(Some(K::Error));
        let from = self.tiles.covered();
        for piece in lex(tail(self.text, from)) {
            let kind = K::from_raw(piece.kind);
            let (start, end) = (
                from + usize::from(piece.range.start()),
                from + usize::from(piece.range.end()),
            );
            if kind == K::Whitespace {
                // The lexer's blanks, a byte-order mark first among them.
                self.tiles.gap(end);
            } else {
                self.token(kind, start, end);
            }
        }
        self.pos = self.text.len();
        self.complete(K::Error);
    }

    /// A name over `start..end`, in a node of `kind`.
    fn name(&mut self, kind: K, start: usize, end: usize) {
        self.start(Some(kind));
        self.token(K::Word, start, end);
        self.complete(kind);
        self.pos = end;
    }

    // -- low level ------------------------------------------------------------

    fn rest(&self) -> &'a str {
        tail(self.text, self.pos.min(self.text.len()))
    }

    fn ws(&mut self) {
        let rest = self.rest();
        let trimmed = rest.trim_start_matches(char::is_whitespace);
        self.pos += rest.len() - trimmed.len();
    }

    fn peek(&mut self) -> Option<char> {
        self.ws();
        self.rest().chars().next()
    }

    fn at_end(&mut self) -> bool {
        self.ws();
        self.pos >= self.text.len()
    }

    /// The identifier-like word at the cursor (`GROUP-BY` and `ORDER-BY` are
    /// one word).
    fn word_at(&mut self) -> Option<Word<'a>> {
        self.ws();
        let end =
            hyphen_word_end(self.text, self.pos).or_else(|| ident_end(self.text, self.pos))?;
        Some((span(self.text, self.pos, end), self.pos, end))
    }

    /// A field name at the cursor, `-` included (`c-uri`); GROUP-BY and
    /// ORDER-BY stay keywords.
    fn column_at(&mut self) -> Option<Word<'a>> {
        self.ws();
        if hyphen_word_end(self.text, self.pos).is_some() {
            return None;
        }
        let end = field_end(self.text, self.pos)?;
        let name = span(self.text, self.pos, end);
        (!is_one_of(name, &BOOLEANS)).then_some((name, self.pos, end))
    }

    fn keyword_at(&mut self, words: &[&str]) -> Option<Word<'a>> {
        let w = self.word_at()?;
        (is_one_of(w.0, words) && !tail(self.text, w.2).starts_with(runs_on)).then_some(w)
    }

    fn take_keyword(&mut self, words: &[&str]) -> Option<Word<'a>> {
        let w = self.keyword_at(words)?;
        self.token(K::Keyword, w.1, w.2);
        self.pos = w.2;
        Some(w)
    }

    fn expect(&mut self, ch: char) -> Read<usize> {
        self.ws();
        if !self.rest().starts_with(ch) {
            return fail(format!("expected `{ch}`"), self.pos);
        }
        let start = self.pos;
        self.token(punctuation(ch), start, start + ch.len_utf8());
        self.pos += ch.len_utf8();
        Ok(start)
    }

    /// A quoted string at the cursor.
    fn string(&mut self) -> Read<()> {
        self.ws();
        let start = self.pos;
        let Some(end) = string_end(self.text, start) else {
            return fail("unterminated string", start);
        };
        self.token(K::String, start, end);
        self.pos = end;
        Ok(())
    }

    fn deeper(&mut self) -> Read<()> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return fail(format!("nesting deeper than {MAX_DEPTH} levels"), self.pos);
        }
        Ok(())
    }

    // -- entry ----------------------------------------------------------------

    fn top(&mut self) -> Read<()> {
        if self.at_end() {
            // An empty search queries every log; an empty sequence query is
            // the `rule` profile's error (`crate::check`).
            return Ok(());
        }
        if self.rest().starts_with('/') {
            self.unread();
            return Ok(());
        }
        if self.looks_advanced() {
            self.advanced()?;
        } else {
            self.start(Some(K::Filter));
            self.or_expr(&[])?;
            self.complete(K::Filter);
        }
        if !self.at_end() {
            let c = self.rest().chars().next().unwrap_or(' ');
            return fail(format!("unexpected `{c}`"), self.pos);
        }
        Ok(())
    }

    /// The advanced form: it opens with SELECT, WHERE, FROM, or FOREACH, or
    /// has a pipe, a GROUP-BY, an ORDER-BY, a statement `AS name`, or a
    /// trailing `LIMIT <n>` outside strings and brackets, each a whole word.
    fn looks_advanced(&mut self) -> bool {
        if self
            .keyword_at(&["SELECT", "WHERE", "FROM", "FOREACH"])
            .is_some()
        {
            return true;
        }
        let text = self.text;
        let mut depth: i64 = 0;
        let mut previous: Option<char> = None;
        let mut i = 0;
        while let Some(ch) = tail(text, i).chars().next() {
            if ch == '"' || ch == '\'' {
                // An unterminated string is an error: nothing after it is read.
                let Some(end) = string_end(text, i) else {
                    return false;
                };
                previous = Some(ch);
                i = end;
                continue;
            }
            match ch {
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                '|' if depth == 0 => return true,
                _ if depth == 0
                    && previous.is_none_or(|p| {
                        !(p.is_alphanumeric() || p == '_' || p == '.' || p == '-')
                    })
                    && (hyphen_word_end(text, i).is_some()
                        || trailing_limit(tail(text, i))
                        || (i > 0 && statement_alias(tail(text, i)))) =>
                {
                    return true;
                }
                _ => {}
            }
            previous = Some(ch);
            i += ch.len_utf8();
        }
        false
    }

    // -- filter ---------------------------------------------------------------

    fn at_stop(&mut self, stop: &[&str]) -> bool {
        if self.at_end() {
            return true;
        }
        if matches!(self.peek(), Some(')' | ']' | '|')) {
            return true;
        }
        !stop.is_empty() && self.keyword_at(stop).is_some()
    }

    fn or_expr(&mut self, stop: &[&str]) -> Read<()> {
        self.start(None);
        self.and_expr(stop)?;
        let mut chained = false;
        while self.take_keyword(&["OR"]).is_some() {
            self.commit(K::OrExpression);
            self.and_expr(stop)?;
            chained = true;
        }
        if chained {
            self.complete(K::OrExpression);
        } else {
            self.abandon();
        }
        Ok(())
    }

    /// Terms joined by `AND`, or side by side.
    fn and_expr(&mut self, stop: &[&str]) -> Read<()> {
        self.start(None);
        self.unary(stop)?;
        let mut chained = false;
        loop {
            if self.take_keyword(&["AND"]).is_some() {
                self.commit(K::AndExpression);
                self.unary(stop)?;
            } else if self.at_stop(stop) || self.keyword_at(&["OR"]).is_some() {
                break;
            } else {
                self.commit(K::AndExpression);
                self.unary(stop)?;
            }
            chained = true;
        }
        if chained {
            self.complete(K::AndExpression);
        } else {
            self.abandon();
        }
        Ok(())
    }

    /// `NOT` then a term, one node a `NOT`.
    fn unary(&mut self, stop: &[&str]) -> Read<()> {
        self.deeper()?;
        if self.keyword_at(&["NOT"]).is_some() {
            self.start(Some(K::NotExpression));
            self.take_keyword(&["NOT"]);
            self.unary(stop)?;
            self.complete(K::NotExpression);
        } else {
            self.primary(stop)?;
        }
        self.depth -= 1;
        Ok(())
    }

    fn primary(&mut self, stop: &[&str]) -> Read<()> {
        if self.peek() == Some('(') {
            self.start(Some(K::Group));
            self.expect('(')?;
            self.or_expr(&[])?;
            self.expect(')')?;
            self.complete(K::Group);
            return Ok(());
        }
        self.term(stop)
    }

    /// One term: a word of `stop` is none, for it starts the next clause.
    fn term(&mut self, stop: &[&str]) -> Read<()> {
        if self.at_end() {
            return fail("expected a term", self.pos);
        }
        let ch = self.rest().chars().next().unwrap_or(' ');
        if ch == '"' || ch == '\'' {
            self.start(Some(K::FreeText));
            self.string()?;
            self.complete(K::FreeText);
            return Ok(());
        }
        if ch == '*' && bare_end(self.text, self.pos + 1).is_none() {
            self.start(Some(K::FreeText));
            self.token(K::Star, self.pos, self.pos + 1);
            self.pos += 1;
            self.complete(K::FreeText);
            return Ok(());
        }
        if let Some((word, start, _)) = self.keyword_at(&BOOLEANS) {
            return missing_operand(word, start);
        }
        if let Some(end) = field_end(self.text, self.pos) {
            let start = self.pos;
            let after = tail(self.text, end).trim_start();
            if after.starts_with('(') && !span(self.text, start, end).contains('-') {
                return self.call(start, end);
            }
            if starts_with_operator(after) {
                return self.field_term(start, end, stop);
            }
            if starts_with_in(after) {
                return self.context_term(start, end);
            }
        }
        // Free text: a bare word.
        let Some(end) = bare_end(self.text, self.pos) else {
            return fail(format!("unexpected `{ch}`"), self.pos);
        };
        let word = span(self.text, self.pos, end);
        if is_one_of(word, &OPERATOR_WORDS) {
            return missing_operand(word, self.pos);
        }
        if is_one_of(word, stop) {
            return fail(
                format!("`{word}` starts a clause: an operand is missing before it"),
                self.pos,
            );
        }
        self.start(Some(K::FreeText));
        self.token(K::Word, self.pos, end);
        self.pos = end;
        self.complete(K::FreeText);
        Ok(())
    }

    fn field_term(&mut self, s: usize, e: usize, stop: &[&str]) -> Read<()> {
        self.start(Some(K::FieldTerm));
        self.name(K::FieldName, s, e);
        self.ws();
        let rest = self.rest();
        if rest.starts_with("!=") {
            self.token(K::NotEqual, self.pos, self.pos + 2);
            self.pos += 2;
            self.value(stop)?;
            self.complete(K::FieldTerm);
            return Ok(());
        }
        let mut op: &str = ["==", "<=", ">="]
            .into_iter()
            .find(|op| rest.starts_with(op))
            .unwrap_or_else(|| crate::lexer::first_char(rest));
        self.token(operator(op), self.pos, self.pos + op.len());
        self.pos += op.len();
        if op == ":" || op == "=" {
            self.ws();
            let rest = self.rest();
            if let Some(two) = ["<=", ">="].into_iter().find(|op| rest.starts_with(op)) {
                op = two;
            } else if let Some(one) = ["<", ">"].into_iter().find(|op| rest.starts_with(op)) {
                op = one;
            }
            if op != ":" && op != "=" {
                self.token(operator(op), self.pos, self.pos + op.len());
                self.pos += op.len();
            }
        }
        if matches!(op, "<" | ">" | "<=" | ">=") {
            self.scalar(true)?;
        } else {
            self.value(stop)?;
        }
        self.complete(K::FieldTerm);
        Ok(())
    }

    fn context_term(&mut self, s: usize, e: usize) -> Read<()> {
        self.start(Some(K::ContextTerm));
        self.name(K::FieldName, s, e);
        self.take_keyword(&["IN"]);
        if !matches!(self.peek(), Some('"' | '\'')) {
            return fail("IN takes a context table name in double quotes", self.pos);
        }
        self.start(Some(K::ContextTable));
        self.string()?;
        self.complete(K::ContextTable);
        if self.peek() == Some('.') {
            self.token(K::Dot, self.pos, self.pos + 1);
            self.pos += 1;
            if !matches!(self.peek(), Some('"' | '\'')) {
                return fail("a context table column is a quoted name", self.pos);
            }
            self.start(Some(K::ContextTable));
            self.string()?;
            self.complete(K::ContextTable);
        }
        self.complete(K::ContextTerm);
        Ok(())
    }

    /// A field term's value after `:`, `=`, `==` or `!=`: a bare word of `stop`
    /// is none, for it starts the next clause.
    fn value(&mut self, stop: &[&str]) -> Read<()> {
        self.ws();
        match self.rest().chars().next() {
            Some('(') => return self.list_value(),
            Some('[' | '{') => return self.range_value(),
            _ => {}
        }
        if let Some((name, s, e)) = self.column_at()
            && !name.contains('-')
            && tail(self.text, e).trim_start().starts_with('(')
        {
            return self.call(s, e);
        }
        if let Some(end) = bare_end(self.text, self.pos) {
            let word = span(self.text, self.pos, end);
            if is_one_of(word, stop) {
                return fail(
                    format!("`{word}` starts a clause: a value is missing before it"),
                    self.pos,
                );
            }
        }
        self.scalar(false)
    }

    /// A quoted or bare value; after a comparison, a number.
    fn scalar(&mut self, comparison: bool) -> Read<()> {
        self.ws();
        if self.rest().starts_with(['"', '\'']) {
            return self.string();
        }
        let Some(end) = bare_end(self.text, self.pos) else {
            return fail("expected a value", self.pos);
        };
        let start = self.pos;
        let word = span(self.text, start, end);
        if is_one_of(word, &OPERATOR_WORDS) {
            return fail(
                format!(
                    "`{word}` is an operator, not a value: put it in double quotes to search for it"
                ),
                start,
            );
        }
        if let Some(name) = word.strip_prefix('@')
            && (field_end(self.text, start + 1) != Some(end) || is_one_of(name, &BOOLEANS))
        {
            return fail("`@` takes the name of a field", start);
        }
        if comparison && !word.starts_with('@') && !is_number(word) {
            return fail("a comparison takes a number", start);
        }
        self.token(K::Word, start, end);
        self.pos = end;
        Ok(())
    }

    fn list_value(&mut self) -> Read<()> {
        self.start(Some(K::List));
        self.expect('(')?;
        loop {
            self.scalar(false)?;
            if self.peek() == Some(',') {
                self.expect(',')?;
                continue;
            }
            break;
        }
        self.expect(')')?;
        self.complete(K::List);
        Ok(())
    }

    fn range_value(&mut self) -> Read<()> {
        self.ws();
        let open = self.rest().chars().next().unwrap_or('[');
        self.start(Some(K::Range));
        self.expect(open)?;
        if open == '['
            && let Some((net_start, net_end)) = cidr_at(self.text, self.pos)
        {
            self.token(K::Word, net_start, net_end);
            self.pos = net_end;
            self.expect(']')?;
            self.complete(K::Range);
            return Ok(());
        }
        self.bound()?;
        self.ws();
        let Some(end) = range_to_end(self.text, self.pos) else {
            return fail("a range is [low TO high]", self.pos);
        };
        self.token(K::Keyword, self.pos, end);
        self.pos = end;
        self.bound()?;
        self.ws();
        let Some(close @ (']' | '}')) = self.rest().chars().next() else {
            return fail("a range closes with ] or }", self.pos);
        };
        self.expect(close)?;
        self.complete(K::Range);
        Ok(())
    }

    fn bound(&mut self) -> Read<()> {
        self.ws();
        if self.rest().starts_with(['"', '\'']) {
            return self.string();
        }
        let start = self.pos;
        let mut end = start;
        for (i, c) in self.rest().char_indices() {
            if c.is_whitespace() || c == ']' || c == '}' {
                break;
            }
            end = start + i + c.len_utf8();
        }
        if end == start {
            return fail("expected a range bound", self.pos);
        }
        self.token(K::Word, start, end);
        self.pos = end;
        Ok(())
    }

    /// A filter function's call: its name over `s..e`, then `(` arguments `)`.
    fn call(&mut self, s: usize, e: usize) -> Read<()> {
        self.start(Some(K::Call));
        self.token(K::Word, s, e);
        self.pos = e;
        self.expect('(')?;
        while self.peek() != Some(')') {
            if self.at_end() {
                return fail("unclosed function call", self.pos);
            }
            if matches!(self.peek(), Some('"' | '\'')) {
                self.string()?;
            } else {
                let Some(end) = bare_end(self.text, self.pos) else {
                    return fail("expected a function argument", self.pos);
                };
                self.token(K::Word, self.pos, end);
                self.pos = end;
            }
            if self.peek() == Some(',') {
                self.expect(',')?;
                if self.peek() == Some(')') {
                    return fail("expected a function argument", self.pos);
                }
            }
        }
        self.expect(')')?;
        self.complete(K::Call);
        Ok(())
    }

    // -- advanced (Search only) -------------------------------------------------

    fn advanced(&mut self) -> Read<()> {
        self.statement()?;
        while self.peek() == Some('|') {
            self.expect('|')?;
            self.statement()?;
        }
        Ok(())
    }

    fn statement(&mut self) -> Read<()> {
        if self.keyword_at(&["FOREACH"]).is_some() {
            return self.foreach();
        }
        self.start(Some(K::Statement));
        if self.at_end() || matches!(self.peek(), Some('|' | ']')) {
            return fail("an empty statement: a pipe joins two statements", self.pos);
        }
        let mut seen: Vec<&'static str> = Vec::new();
        while !self.at_end() && !matches!(self.peek(), Some('|' | ']')) {
            let Some(kw) = self.keyword_at(&CLAUSES) else {
                if seen.is_empty() || seen.last() == Some(&"FROM") {
                    // A bare filter is an implicit WHERE.
                    self.start(Some(K::Filter));
                    self.or_expr(&STOP)?;
                    self.complete(K::Filter);
                    seen.push("WHERE");
                    continue;
                }
                return fail("expected a clause", self.pos);
            };
            let word = CLAUSES
                .iter()
                .copied()
                .find(|c| kw.0.eq_ignore_ascii_case(c))
                .unwrap_or(CLAUSES[0]);
            seen.push(word);
            let kind = match word {
                "SELECT" => K::SelectClause,
                "FROM" => K::FromClause,
                "WHERE" => K::WhereClause,
                "AS" => K::AsClause,
                "GROUP-BY" => K::GroupByClause,
                "ORDER-BY" => K::OrderByClause,
                _ => K::LimitClause,
            };
            self.start(Some(kind));
            self.take_keyword(&[word]);
            match word {
                "SELECT" => self.select_list()?,
                "FROM" | "AS" => self.alias(K::TableName)?,
                "WHERE" => {
                    self.start(Some(K::Filter));
                    self.or_expr(&STOP)?;
                    self.complete(K::Filter);
                }
                "GROUP-BY" => self.name_list(false)?,
                "ORDER-BY" => self.name_list(true)?,
                _ => self.limit()?,
            }
            self.complete(kind);
        }
        self.complete(K::Statement);
        Ok(())
    }

    fn limit(&mut self) -> Read<()> {
        self.ws();
        let start = self.pos;
        let digits = self.rest().bytes().take_while(u8::is_ascii_digit).count();
        let value = span(self.text, start, start + digits);
        if digits == 0 || value.bytes().all(|b| b == b'0') {
            return fail("LIMIT takes a positive integer", self.pos);
        }
        self.token(K::Word, start, start + digits);
        self.pos = start + digits;
        Ok(())
    }

    fn foreach(&mut self) -> Read<()> {
        self.start(Some(K::ForeachStatement));
        self.take_keyword(&["FOREACH"]);
        let Some((_, s, e)) = self.column_at() else {
            return fail("FOREACH names a field", self.pos);
        };
        self.name(K::FieldName, s, e);
        self.expect('[')?;
        if self.keyword_at(&["FOREACH"]).is_some() {
            return fail("a FOREACH sub-query holds no FOREACH", self.pos);
        }
        self.statement()?;
        self.expect(']')?;
        if self.keyword_at(&["LIMIT"]).is_some() {
            self.start(Some(K::LimitClause));
            self.take_keyword(&["LIMIT"]);
            self.limit()?;
            self.complete(K::LimitClause);
        }
        self.complete(K::ForeachStatement);
        Ok(())
    }

    /// The columns of `SELECT`, each `*`, a field or an aggregation, then `AS
    /// name`.
    fn select_list(&mut self) -> Read<()> {
        self.take_keyword(&["DISTINCT"]);
        loop {
            self.ws();
            self.start(Some(K::Column));
            if self.rest().starts_with('*') {
                self.token(K::Star, self.pos, self.pos + 1);
                self.pos += 1;
            } else {
                let Some((name, s, e)) = self.column_at() else {
                    return fail("expected a column", self.pos);
                };
                if tail(self.text, e).trim_start().starts_with('(') {
                    self.select_call(name, s, e)?;
                } else {
                    self.name(K::FieldName, s, e);
                }
            }
            if self.take_keyword(&["AS"]).is_some() {
                self.alias(K::Alias)?;
            }
            self.complete(K::Column);
            if self.peek() == Some(',') {
                self.expect(',')?;
                continue;
            }
            return Ok(());
        }
    }

    fn select_call(&mut self, name: &str, s: usize, e: usize) -> Read<()> {
        self.start(Some(K::Aggregate));
        self.token(K::Word, s, e);
        self.pos = e;
        if name.eq_ignore_ascii_case("RGX_EXTRACT") {
            self.expect('(')?;
            while self.peek() != Some(')') {
                if matches!(self.peek(), Some('"' | '\'')) {
                    self.string()?;
                } else {
                    let Some((_, fs, fe)) = self.column_at() else {
                        return fail("expected a field or a pattern", self.pos);
                    };
                    self.name(K::FieldName, fs, fe);
                }
                if self.peek() != Some(',') {
                    break;
                }
                self.expect(',')?;
                if self.peek() == Some(')') {
                    return fail("expected a field or a pattern", self.pos);
                }
            }
            self.expect(')')?;
            self.complete(K::Aggregate);
            return Ok(());
        }
        self.expect('(')?;
        self.ws();
        if self.rest().starts_with('*') {
            self.token(K::Star, self.pos, self.pos + 1);
            self.pos += 1;
        } else {
            let Some((_, fs, fe)) = self.column_at() else {
                return fail("an aggregation takes one field", self.pos);
            };
            self.name(K::FieldName, fs, fe);
        }
        if self.peek() == Some(',') {
            // More than one field: the reference checker passes over the rest
            // to the `)`, a character at a time, strings or not.
            while self.peek() != Some(')') && !self.at_end() {
                let start = self.pos;
                let mut end = start;
                for (i, c) in self.rest().char_indices() {
                    if c.is_whitespace() || c == ')' {
                        break;
                    }
                    end = start + i + c.len_utf8();
                }
                self.token(K::Skipped, start, end);
                self.pos = end;
            }
        }
        self.expect(')')?;
        self.complete(K::Aggregate);
        Ok(())
    }

    /// A name after `AS` or `FROM`, in a node of `kind`.
    fn alias(&mut self, kind: K) -> Read<()> {
        self.ws();
        let start = self.pos;
        let Some(end) = ident_end(self.text, start).filter(|&end| {
            !span(self.text, start, end).contains('.') && !tail(self.text, end).starts_with(runs_on)
        }) else {
            return fail("expected a name: letters, digits and `_`", start);
        };
        self.name(kind, start, end);
        Ok(())
    }

    fn name_list(&mut self, order_by: bool) -> Read<()> {
        loop {
            let Some((_, s, e)) = self.column_at() else {
                return fail("expected a column", self.pos);
            };
            self.name(K::FieldName, s, e);
            if order_by {
                self.take_keyword(&["ASC", "DESC"]);
            }
            if self.peek() == Some(',') {
                self.expect(',')?;
                continue;
            }
            return Ok(());
        }
    }
}

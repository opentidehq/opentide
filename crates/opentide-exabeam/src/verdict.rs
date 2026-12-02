//! The verdict parser this crate checked with until #1612: a recursive-descent
//! parser over the text that follows the reference checker of
//! opentidehq/specifications step for step, reporting every code as it reads.
//! The checks now read the tree ([`crate::check`](mod@crate::check)); this parser stays, as it
//! was, as the reference of `tests/one_walk.rs`, which holds the walk's findings
//! and tokens to its own, until it goes. Not part of the API.

use crate::catalog::{Catalog, FieldKind, ValueField};
use crate::check::{
    AGGREGATES, Bound, Checked, FieldUse, Finding, MAX_CONTEXT_TABLES, MAX_PIPES, MAX_RGX_EXTRACT,
    Profile, Token, ValueUse, cidr_version, datetime_ms, epoch_ms, filter_function, foreign_hint,
    is_epoch_ms, is_reserved, is_time_field, one_case, parse_ip, re2_refusal, unescape, unescaped,
    unknown_value_message,
};
use crate::codes;
use crate::lexer::{
    bare_end, cidr_at, field_end, first_char, hyphen_word_end, ident_end, is_number, span,
    starts_with_in, starts_with_operator, statement_alias, strip_prefix_ignore_case, tail,
    trailing_limit,
};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::net::IpAddr;

#[cfg(test)]
thread_local! {
    /// The texts this parser read on this thread: [`reads`].
    static READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many texts this parser read on this thread: none in an analysis.
#[cfg(test)]
pub(crate) fn reads() -> usize {
    READS.get()
}

/// Nested groups and `NOT`s deeper than this are a parse error, so a query
/// cannot exhaust the stack. The reference checker's own recursion limit
/// falls near 200 levels.
const MAX_DEPTH: usize = 200;

const CLAUSES: [&str; 7] = [
    "SELECT", "FROM", "WHERE", "AS", "GROUP-BY", "ORDER-BY", "LIMIT",
];

/// Every clause keyword ends a statement's filter (exabeam-1.0: `WHERE a:"b"
/// SELECT c` is `exabeam_clause_order`, not free text).
const STOP: [&str; 8] = [
    "SELECT", "FROM", "WHERE", "AS", "GROUP-BY", "ORDER-BY", "LIMIT", "FOREACH",
];

/// Filter operators: never a term (exabeam-1.0: a missing operand).
const OPERATOR_WORDS: [&str; 5] = ["AND", "OR", "NOT", "TO", "IN"];

struct ParseError {
    message: String,
    pos: usize,
}

type Parsed<T> = Result<T, ParseError>;

fn fail<T>(message: impl Into<String>, pos: usize) -> Parsed<T> {
    Err(ParseError {
        message: message.into(),
        pos,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Or,
    And,
    Not,
    Group,
    Term,
    Text,
    Context,
}

#[derive(Debug, Clone)]
struct Node {
    kind: Kind,
    children: Vec<Node>,
    start: usize,
    end: usize,
}

impl Node {
    fn leaf(kind: Kind, start: usize, end: usize) -> Self {
        Node {
            kind,
            children: Vec::new(),
            start,
            end,
        }
    }
}

/// What one advanced statement selects and uses, for the pipe guardrail.
#[derive(Debug, Default)]
struct Statement {
    foreach: bool,
    star: bool,
    has_select: bool,
    select: BTreeSet<String>,
    fields: BTreeSet<String>,
}

/// A word at the cursor: text, start, end.
type Word<'a> = (&'a str, usize, usize);

/// A selected column: its name (the function's for an aggregation), whether
/// it is aggregated, its span.
type Column<'a> = (&'a str, bool, usize, usize);

/// What `SELECT` lists: the span of `*` if there is one, and the columns.
type SelectList<'a> = (Option<(usize, usize)>, Vec<Column<'a>>);

struct Parser<'a> {
    text: &'a str,
    profile: Profile,
    pos: usize,
    out: Checked,
    context_tables: Vec<(usize, usize)>,
    rgx_extract: usize,
    in_foreach: usize,
    depth: usize,
    fields: Vec<FieldUse>,
    values: Vec<ValueUse>,
    aliases: Vec<(String, usize)>,
}

impl<'a> Parser<'a> {
    fn new(text: &'a str, profile: Profile) -> Self {
        Parser {
            text,
            profile,
            pos: 0,
            out: Checked::default(),
            context_tables: Vec::new(),
            rgx_extract: 0,
            in_foreach: 0,
            depth: 0,
            fields: Vec::new(),
            values: Vec::new(),
            aliases: Vec::new(),
        }
    }

    // -- low level ------------------------------------------------------------

    /// The end of a range that starts at `start`: at least one character.
    fn at_least_one(&self, start: usize, end: usize) -> usize {
        if end > start {
            return end;
        }
        let next = tail(self.text, start.min(self.text.len()))
            .chars()
            .next()
            .map_or(1, char::len_utf8);
        start + next
    }

    fn diag(&mut self, code: &'static str, message: impl Into<String>, start: usize, end: usize) {
        let end = self.at_least_one(start, end);
        self.out.findings.push(Finding {
            code,
            message: message.into(),
            start,
            end,
        });
    }

    fn tok(&mut self, start: usize, end: usize, capture: &'static str) {
        self.out.tokens.push(Token {
            start,
            end,
            capture,
        });
    }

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

    fn char_at(&self, at: usize) -> Option<char> {
        self.text.get(at..).and_then(|s| s.chars().next())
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
        Some((span(self.text, self.pos, end), self.pos, end))
    }

    fn keyword_at(&mut self, words: &[&str]) -> Option<Word<'a>> {
        let w = self.word_at()?;
        if !words.contains(&w.0.to_uppercase().as_str()) {
            return None;
        }
        match self.char_at(w.2) {
            Some(c) if c.is_alphanumeric() || c == '_' || c == '.' => None,
            _ => Some(w),
        }
    }

    fn take_keyword(&mut self, words: &[&str], clause: bool) -> Option<Word<'a>> {
        let w = self.keyword_at(words)?;
        if clause && !one_case(w.0) {
            self.diag(
                codes::EXABEAM_KEYWORD_CASE,
                format!("`{}`: clause keywords are all upper or all lower case", w.0),
                w.1,
                w.2,
            );
        }
        self.tok(w.1, w.2, "keyword");
        self.pos = w.2;
        Some(w)
    }

    fn expect(&mut self, ch: char, capture: &'static str) -> Parsed<usize> {
        self.ws();
        if !self.rest().starts_with(ch) {
            return fail(format!("expected `{ch}`"), self.pos);
        }
        let start = self.pos;
        self.tok(start, start + ch.len_utf8(), capture);
        self.pos += ch.len_utf8();
        Ok(start)
    }

    /// A quoted string at the cursor: its raw body (escapes kept), start, end.
    fn string(&mut self) -> Parsed<(&'a str, usize, usize)> {
        self.ws();
        let start = self.pos;
        let mut chars = self.rest().char_indices();
        let quote = chars.next().map_or('"', |(_, quote)| quote);
        while let Some((i, c)) = chars.next() {
            if c == '\\' {
                chars.next();
                continue;
            }
            if c == quote {
                let end = start + i + 1;
                self.pos = end;
                self.tok(start, end, "string");
                // Inside the one-byte quotes.
                return Ok((span(self.text, start + 1, end - 1), start, end));
            }
        }
        fail("unterminated string", start)
    }

    fn note_field(&mut self, name: &str, start: usize, end: usize) {
        self.fields.push(FieldUse {
            name: name.to_string(),
            start,
            end,
        });
    }

    /// A plain value of `field` (`raw` as written between its quotes, or a
    /// bare word), for `exabeam_unknown_value`. Only `activity_type`,
    /// `subject` and `outcome` have catalogue values; a wildcard, a value
    /// between slashes (a legacy regular expression), `null` and an empty
    /// value are never checked.
    fn note_value(&mut self, field: &str, raw: &str, start: usize, end: usize) {
        let Some(value_field) = ValueField::of(field) else {
            return;
        };
        if unescaped(raw, |c| c == '*' || c == '?') {
            return;
        }
        let value = unescape(raw);
        if value.is_empty()
            || value.eq_ignore_ascii_case("null")
            || (value.chars().count() > 2 && value.starts_with('/') && value.ends_with('/'))
        {
            return;
        }
        self.values.push(ValueUse {
            field: value_field,
            name: field.to_string(),
            value,
            start,
            end,
        });
    }

    // -- entry ----------------------------------------------------------------

    fn parse(mut self) -> Checked {
        if let Err(err) = self.top() {
            // At the end of the text: the empty span right after its last
            // character, not past the blanks after it (#1431 follow-up).
            // (An empty query has no last character: it keeps its one.)
            if !self.text.trim().is_empty()
                && self
                    .text
                    .get(err.pos..)
                    .is_some_and(|rest| rest.trim().is_empty())
            {
                let pos = err.pos.min(self.text.trim_end().len());
                self.out.findings.push(Finding {
                    code: codes::EXABEAM_PARSE_ERROR,
                    message: err.message,
                    start: pos,
                    end: pos,
                });
            } else {
                // One character from the error, never part of one (`diag`).
                self.diag(codes::EXABEAM_PARSE_ERROR, err.message, err.pos, err.pos);
            }
        }
        self.check_context_tables();
        self.out.context_tables.clone_from(&self.context_tables);
        let first_alias = self.first_aliases();
        self.check_fields(&first_alias);
        self.check_values(&first_alias);
        self.out.tokens.sort_by_key(|t| (t.start, t.end));
        self.out
    }

    fn top(&mut self) -> Parsed<()> {
        if self.at_end() {
            if self.profile == Profile::Search {
                return Ok(()); // an empty search queries every log
            }
            return fail("a sequence query cannot be empty", 0);
        }
        if self.rest().starts_with('/') {
            let start = self.pos;
            self.diag(
                codes::EXABEAM_LEADING_SLASH,
                "a query cannot start with `/`",
                start,
                start + 1,
            );
            self.fields.clear();
            return Ok(());
        }
        if self.looks_advanced() {
            self.out.advanced = true;
            if self.profile == Profile::Rule {
                let start = self.word_at().map_or(self.pos, |w| w.1);
                self.diag(
                    codes::EXABEAM_ADVANCED_IN_RULE,
                    "a correlation rule sequence query is a filter: SELECT, WHERE, pipes, and the other advanced operators are Search only",
                    start,
                    self.text.len(),
                );
                return Ok(());
            }
            self.advanced()?;
        } else {
            let tree = self.filter(&[])?;
            self.check_tree(&tree, false);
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
        let mut chars = text.char_indices();
        while let Some((i, ch)) = chars.next() {
            if ch == '"' || ch == '\'' {
                // Skip the string; a backslash skips the next character.
                let mut last = ch;
                while let Some((_, c)) = chars.next() {
                    last = c;
                    if c == '\\' {
                        if let Some((_, escaped)) = chars.next() {
                            last = escaped;
                        }
                        continue;
                    }
                    if c == ch {
                        break;
                    }
                }
                previous = Some(last);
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
        }
        false
    }

    // -- filter ---------------------------------------------------------------

    fn filter(&mut self, stop: &[&str]) -> Parsed<Node> {
        self.or_expr(stop)
    }

    fn at_stop(&mut self, stop: &[&str]) -> bool {
        if self.at_end() {
            return true;
        }
        if matches!(self.peek(), Some(')' | ']' | '|')) {
            return true;
        }
        !stop.is_empty() && self.keyword_at(stop).is_some()
    }

    fn or_expr(&mut self, stop: &[&str]) -> Parsed<Node> {
        let start = self.pos;
        let mut branches = vec![self.and_expr(stop)?];
        while self.take_keyword(&["OR"], false).is_some() {
            branches.push(self.and_expr(stop)?);
        }
        if branches.len() == 1
            && let Some(branch) = branches.pop()
        {
            return Ok(branch);
        }
        if branches.iter().any(|b| b.kind == Kind::And) {
            self.diag(
                codes::EXABEAM_MIXED_BOOLEAN,
                "AND and OR at one level: AND binds tighter, but Exabeam does not document it; add parentheses",
                start,
                self.pos,
            );
        }
        Ok(Node {
            kind: Kind::Or,
            children: branches,
            start,
            end: self.pos,
        })
    }

    fn and_expr(&mut self, stop: &[&str]) -> Parsed<Node> {
        let start = self.pos;
        let mut items = vec![self.unary(false)?];
        loop {
            if self.take_keyword(&["AND"], false).is_some() {
                items.push(self.unary(false)?);
                continue;
            }
            if self.at_stop(stop) || self.keyword_at(&["OR"]).is_some() {
                break;
            }
            let here = self.pos;
            if self.keyword_at(&["NOT"]).is_some() {
                self.diag(
                    codes::EXABEAM_IMPLICIT_OPERATOR,
                    "NOT without AND or OR: Exabeam calls it invalid; write AND NOT or OR NOT",
                    here,
                    here + 3,
                );
                items.push(self.unary(false)?);
                continue;
            }
            let next = self.unary(false)?;
            let previous = items.last().map(|n| n.kind);
            if !(previous == Some(Kind::Text) && next.kind == Kind::Text) {
                self.diag(
                    codes::EXABEAM_IMPLICIT_AND,
                    "two terms with no operator are read as AND: write AND",
                    here,
                    next.end,
                );
            }
            items.push(next);
        }
        if items.len() == 1
            && let Some(item) = items.pop()
        {
            return Ok(item);
        }
        Ok(Node {
            kind: Kind::And,
            children: items,
            start,
            end: self.pos,
        })
    }

    fn deeper(&mut self) -> Parsed<()> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return fail(format!("nesting deeper than {MAX_DEPTH} levels"), self.pos);
        }
        Ok(())
    }

    fn unary(&mut self, negated: bool) -> Parsed<Node> {
        let start = self.pos;
        self.deeper()?;
        let node = if self.take_keyword(&["NOT"], false).is_some() {
            let inner = self.unary(true)?;
            Node {
                kind: Kind::Not,
                children: vec![inner],
                start,
                end: self.pos,
            }
        } else {
            self.primary(negated)?
        };
        self.depth -= 1;
        Ok(node)
    }

    fn primary(&mut self, negated: bool) -> Parsed<Node> {
        self.ws();
        let start = self.pos;
        if self.peek() == Some('(') {
            self.expect('(', "punctuation.bracket")?;
            let inner = self.or_expr(&[])?;
            self.expect(')', "punctuation.bracket")?;
            let single = matches!(
                inner.kind,
                Kind::Term | Kind::Text | Kind::Context | Kind::Not | Kind::Group
            );
            if single && !negated {
                self.diag(
                    codes::EXABEAM_SINGLE_GROUP,
                    "parentheses around a single expression: Exabeam's guide calls it an error; drop them",
                    start,
                    self.pos,
                );
            }
            return Ok(Node {
                kind: Kind::Group,
                children: vec![inner],
                start,
                end: self.pos,
            });
        }
        self.term()
    }

    fn term(&mut self) -> Parsed<Node> {
        self.ws();
        let start = self.pos;
        if self.at_end() {
            return fail("expected a term", self.pos);
        }
        let ch = self.rest().chars().next().unwrap_or(' ');
        if ch == '"' || ch == '\'' {
            let (body, s, e) = self.string()?;
            self.check_phrase(body, s, e);
            return Ok(Node::leaf(Kind::Text, s, e));
        }
        if ch == '*'
            && self
                .char_at(self.pos + 1)
                .is_none_or(|c| c.is_whitespace() || c == ')')
        {
            self.diag(
                codes::EXABEAM_BARE_WILDCARD,
                "`*` alone is not a query",
                self.pos,
                self.pos + 1,
            );
            self.tok(self.pos, self.pos + 1, "error");
            self.pos += 1;
            return Ok(Node::leaf(Kind::Term, start, self.pos));
        }
        if let Some(end) = field_end(self.text, self.pos) {
            let name = span(self.text, self.pos, end);
            let after = tail(self.text, end).trim_start();
            if name.contains('-') && starts_with_operator(after) {
                return self.field_term(name, self.pos, end);
            }
            if name.contains('-')
                && starts_with_in(after)
                && strip_prefix_ignore_case(after, "in")
                    .is_some_and(|rest| rest.trim_start().starts_with(['"', '\'']))
            {
                return self.context_term(name, self.pos, end);
            }
        }
        if let Some((name, s, e)) = self.word_at() {
            let after = tail(self.text, e).trim_start();
            if after.starts_with('(') {
                return self.call(name, s, e);
            }
            if starts_with_operator(after) {
                return self.field_term(name, s, e);
            }
            if starts_with_in(after) {
                return self.context_term(name, s, e);
            }
        }
        // Free text: a bare word.
        let Some(end) = bare_end(self.text, self.pos) else {
            return fail(format!("unexpected `{ch}`"), self.pos);
        };
        let word = span(self.text, self.pos, end);
        if OPERATOR_WORDS
            .iter()
            .any(|op| word.eq_ignore_ascii_case(op))
        {
            return fail(
                format!("`{word}` is an operator, not a term: an operand is missing"),
                self.pos,
            );
        }
        if !word
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '*' | '?'))
        {
            self.diag(
                codes::EXABEAM_FREE_TEXT_SPECIAL,
                format!("free text `{word}` has special characters: put it in double quotes"),
                self.pos,
                end,
            );
        }
        self.tok(self.pos, end, "string");
        self.pos = end;
        Ok(Node::leaf(Kind::Text, start, self.pos))
    }

    fn field_term(&mut self, name: &'a str, s: usize, e: usize) -> Parsed<Node> {
        self.tok(s, e, "property");
        self.note_field(name, s, e);
        self.pos = e;
        self.ws();
        let op_start = self.pos;
        let rest = self.rest();
        if rest.starts_with("!=") {
            self.diag(
                codes::EXABEAM_NOT_EQUAL,
                format!("there is no `!=` in a filter: write NOT {name}:value"),
                op_start,
                op_start + 2,
            );
            self.tok(op_start, op_start + 2, "error");
            self.pos += 2;
            self.value(name)?;
            return Ok(Node::leaf(Kind::Term, s, self.pos));
        }
        let mut op: &str = ["==", "<=", ">="]
            .into_iter()
            .find(|op| rest.starts_with(op))
            .unwrap_or_else(|| first_char(rest));
        self.tok(self.pos, self.pos + op.len(), "operator");
        self.pos += op.len();
        if op == ":" || op == "=" {
            self.ws();
            let rest = self.rest();
            if let Some(two) = ["<=", ">="].into_iter().find(|op| rest.starts_with(op)) {
                op = two;
                self.tok(self.pos, self.pos + 2, "operator");
                self.pos += 2;
            } else if let Some(one) = ["<", ">"].into_iter().find(|op| rest.starts_with(op)) {
                op = one;
                self.tok(self.pos, self.pos + 1, "operator");
                self.pos += 1;
            }
        }
        if matches!(op, "<" | ">" | "<=" | ">=") {
            self.scalar(name, true)?;
        } else {
            self.value(name)?;
        }
        Ok(Node::leaf(Kind::Term, s, self.pos))
    }

    fn context_term(&mut self, name: &'a str, s: usize, e: usize) -> Parsed<Node> {
        self.tok(s, e, "property");
        self.note_field(name, s, e);
        self.pos = e;
        self.take_keyword(&["IN"], false);
        if !matches!(self.peek(), Some('"' | '\'')) {
            return fail("IN takes a context table name in double quotes", self.pos);
        }
        let (_, _, table_end) = self.string()?;
        self.retag_last("type");
        let mut end = table_end;
        if self.rest().starts_with('.') {
            self.tok(self.pos, self.pos + 1, "punctuation.delimiter");
            self.pos += 1;
            if !self.rest().starts_with(['"', '\'']) {
                return fail("a context table column is a quoted name", self.pos);
            }
            let (_, _, column_end) = self.string()?;
            self.retag_last("type");
            end = column_end;
        }
        self.context_tables.push((s, end));
        Ok(Node::leaf(Kind::Context, s, end))
    }

    fn retag_last(&mut self, capture: &'static str) {
        if let Some(last) = self.out.tokens.last_mut() {
            last.capture = capture;
        }
    }

    fn value(&mut self, field: &'a str) -> Parsed<()> {
        self.ws();
        match self.rest().chars().next() {
            Some('"' | '\'') => {
                let (body, s, e) = self.string()?;
                if is_time_field(field) {
                    self.diag(
                        codes::EXABEAM_TIME_EXACT,
                        format!(
                            "{field} takes a range, not an exact value: write {field}:[low TO high]"
                        ),
                        s,
                        e,
                    );
                }
                self.check_phrase(body, s, e);
                self.note_value(field, body, s, e);
                return Ok(());
            }
            Some('(') => return self.list_value(field),
            Some('[' | '{') => return self.range_value(field),
            _ => {}
        }
        if let Some((name, s, e)) = self.word_at()
            && tail(self.text, e).trim_start().starts_with('(')
        {
            self.call(name, s, e)?;
            return Ok(());
        }
        if is_time_field(field)
            && let Some(end) = bare_end(self.text, self.pos)
            && !span(self.text, self.pos, end).eq_ignore_ascii_case("null")
        {
            let start = self.pos;
            let word = span(self.text, start, end);
            self.diag(
                codes::EXABEAM_TIME_EXACT,
                format!("{field} takes a range, not an exact value: write {field}:[low TO high]"),
                start,
                end,
            );
            self.tok(
                start,
                end,
                if is_number(word) {
                    "number"
                } else {
                    "constant"
                },
            );
            self.pos = end;
            return Ok(());
        }
        self.scalar(field, false)
    }

    fn scalar(&mut self, field: &'a str, comparison: bool) -> Parsed<()> {
        self.ws();
        if self.rest().starts_with(['"', '\'']) {
            let (body, s, e) = self.string()?;
            if comparison && !is_number(&unescape(body)) {
                self.diag(
                    codes::EXABEAM_PARSE_ERROR,
                    "a comparison takes a number",
                    s,
                    e,
                );
            }
            return Ok(());
        }
        let Some(end) = bare_end(self.text, self.pos) else {
            return fail("expected a value", self.pos);
        };
        let start = self.pos;
        let word = span(self.text, start, end);
        self.pos = end;
        let capture = self.bare_capture(word, field, start, end, comparison)?;
        self.tok(start, end, capture);
        Ok(())
    }

    fn bare_capture(
        &mut self,
        word: &str,
        field: &str,
        s: usize,
        e: usize,
        comparison: bool,
    ) -> Parsed<&'static str> {
        if word.starts_with('@') {
            if self.in_foreach == 0 {
                self.diag(
                    codes::EXABEAM_FOREACH_REFERENCE,
                    format!("{word} refers to a FOREACH value outside FOREACH"),
                    s,
                    e,
                );
            }
            return Ok("variable");
        }
        if is_number(word) {
            if !comparison
                && Catalog::cached()
                    .field(field)
                    .is_some_and(|f| f.kind() == FieldKind::String)
            {
                self.diag(
                    codes::EXABEAM_STRING_FIELD_NUMBER,
                    format!(
                        "{field} is a string field: Exabeam matches it with a quoted value, \"{word}\""
                    ),
                    s,
                    e,
                );
            }
            return Ok("number");
        }
        if comparison {
            return fail("a comparison takes a number", s);
        }
        let lower = word.to_lowercase();
        if lower == "true" || lower == "false" {
            self.note_value(field, word, s, e);
            return Ok("boolean");
        }
        if lower == "null" || parse_ip(word).is_some() {
            return Ok("constant");
        }
        self.diag(
            codes::EXABEAM_UNQUOTED_VALUE,
            format!("`{word}` is not quoted: Exabeam documents string values in double quotes"),
            s,
            e,
        );
        self.note_value(field, word, s, e);
        Ok("string")
    }

    fn list_value(&mut self, field: &'a str) -> Parsed<()> {
        self.expect('(', "punctuation.bracket")?;
        loop {
            self.ws();
            if self.rest().starts_with(['"', '\'']) {
                let (body, s, e) = self.string()?;
                self.check_phrase(body, s, e);
                self.note_value(field, body, s, e);
            } else {
                self.scalar(field, false)?;
            }
            if self.peek() == Some(',') {
                self.expect(',', "punctuation.delimiter")?;
                continue;
            }
            break;
        }
        self.expect(')', "punctuation.bracket")?;
        Ok(())
    }

    fn range_value(&mut self, field: &str) -> Parsed<()> {
        self.ws();
        let open = self.rest().chars().next().unwrap_or('[');
        let start = self.pos;
        self.expect(open, "punctuation.bracket")?;
        if open == '['
            && let Some((net_start, net_end)) = cidr_at(self.text, self.pos)
        {
            self.tok(net_start, net_end, "constant");
            let net = span(self.text, net_start, net_end);
            match cidr_version(net) {
                None => self.diag(
                    codes::EXABEAM_RANGE,
                    format!("`{net}` is not a CIDR network"),
                    net_start,
                    net_end,
                ),
                Some(6) => self.diag(
                    codes::EXABEAM_IPV6_RANGE,
                    "CIDR is IPv4 only in Exabeam Search",
                    net_start,
                    net_end,
                ),
                Some(_) => {}
            }
            self.pos = net_end;
            self.expect(']', "punctuation.bracket")?;
            return Ok(());
        }
        let (lo, lo_s, _) = self.bound()?;
        if self.take_keyword(&["TO"], false).is_none() {
            return fail("a range is [low TO high]", self.pos);
        }
        let (hi, _, hi_e) = self.bound()?;
        self.ws();
        let Some(close @ (']' | '}')) = self.rest().chars().next() else {
            return fail("a range closes with ] or }", self.pos);
        };
        self.expect(close, "punctuation.bracket")?;
        if (open == '[') != (close == ']') {
            self.diag(
                codes::EXABEAM_RANGE,
                "a range opens and closes with the same kind of bracket",
                start,
                self.pos,
            );
        }
        self.check_range(&lo, &hi, lo_s, hi_e, is_time_field(field));
        Ok(())
    }

    fn bound(&mut self) -> Parsed<(String, usize, usize)> {
        self.ws();
        if self.rest().starts_with(['"', '\'']) {
            let (body, s, e) = self.string()?;
            return Ok((unescape(body), s, e));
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
        let word = span(self.text, start, end);
        self.pos = end;
        let capture = if word != "*" && is_number(word) {
            "number"
        } else {
            "constant"
        };
        self.tok(start, end, capture);
        Ok((word.to_string(), start, end))
    }

    fn check_range(&mut self, lo: &str, hi: &str, s: usize, e: usize, time_field: bool) {
        let mut kinds: Vec<Bound> = Vec::new();
        for b in [lo, hi] {
            let kind = if b == "*" {
                Bound::Open
            } else if time_field && is_epoch_ms(b) {
                Bound::Datetime(epoch_ms(b))
            } else if is_number(b) {
                Bound::Number(b.parse::<f64>().unwrap_or(f64::NAN))
            } else if let Some(ms) = datetime_ms(b) {
                Bound::Datetime(ms)
            } else if let Some(ip) = parse_ip(b) {
                Bound::Ip(ip)
            } else {
                self.diag(
                    codes::EXABEAM_RANGE,
                    format!("`{b}` is not a number, IPv4 address, datetime, or *"),
                    s,
                    e,
                );
                return;
            };
            kinds.push(kind);
        }
        let closed: Vec<&Bound> = kinds.iter().filter(|k| !matches!(k, Bound::Open)).collect();
        if closed.is_empty() {
            self.diag(
                codes::EXABEAM_RANGE,
                "a range needs at least one bound",
                s,
                e,
            );
            return;
        }
        let first = std::mem::discriminant(closed[0]);
        if closed.iter().any(|k| std::mem::discriminant(*k) != first) {
            self.diag(
                codes::EXABEAM_RANGE,
                "the bounds are of different kinds: both numbers, IPv4 addresses, or datetimes",
                s,
                e,
            );
            return;
        }
        if closed.iter().any(|k| matches!(k, Bound::Ip(IpAddr::V6(_)))) {
            self.diag(
                codes::EXABEAM_IPV6_RANGE,
                "IP ranges are IPv4 only in Exabeam Search",
                s,
                e,
            );
            return;
        }
        if closed.len() == 2 {
            let greater = match (closed[0], closed[1]) {
                (Bound::Number(a), Bound::Number(b)) => a > b,
                (Bound::Datetime(a), Bound::Datetime(b)) => a > b,
                (Bound::Ip(a), Bound::Ip(b)) => a > b,
                _ => false,
            };
            if greater {
                self.diag(
                    codes::EXABEAM_RANGE,
                    "the low bound is greater than the high bound",
                    s,
                    e,
                );
            }
        }
    }

    fn call(&mut self, name: &'a str, s: usize, e: usize) -> Parsed<Node> {
        let upper = name.to_uppercase();
        let function = filter_function(&upper);
        self.pos = e;
        match function {
            None => {
                self.tok(s, e, "error");
                let message = match foreign_hint(&upper) {
                    Some(hint) => format!("{name}() is not an Exabeam filter function: {hint}"),
                    None => {
                        format!("{name}() is not an Exabeam filter function (RGX, RGXi, WLD, WLDi)")
                    }
                };
                self.diag(codes::EXABEAM_UNKNOWN_FUNCTION, message, s, e);
            }
            Some(_) => self.tok(s, e, "function.builtin"),
        }
        self.expect('(', "punctuation.bracket")?;
        let mut args: Vec<(&'a str, usize, usize)> = Vec::new();
        while self.peek() != Some(')') {
            if self.at_end() {
                return fail("unclosed function call", self.pos);
            }
            if matches!(self.peek(), Some('"' | '\'')) {
                args.push(self.string()?);
            } else {
                let Some(end) = bare_end(self.text, self.pos) else {
                    return fail("expected a function argument", self.pos);
                };
                let start = self.pos;
                self.tok(start, end, "error");
                self.pos = end;
                args.push((span(self.text, start, end), start, end));
                if function.is_some() {
                    self.diag(
                        codes::EXABEAM_FUNCTION_ARITY,
                        format!("{name}() takes one double-quoted pattern"),
                        start,
                        end,
                    );
                }
            }
            if self.peek() == Some(',') {
                self.expect(',', "punctuation.delimiter")?;
            }
        }
        self.expect(')', "punctuation.bracket")?;
        if function.is_some() && args.len() != 1 {
            self.diag(
                codes::EXABEAM_FUNCTION_ARITY,
                format!("{name}() takes exactly one pattern"),
                s,
                self.pos,
            );
        }
        if function == Some(true)
            && let [(body, start, end)] = args.as_slice()
            && let Some(why) = re2_refusal(&unescape(body))
        {
            self.diag(
                codes::EXABEAM_REGEX,
                format!("invalid RE2 pattern: {why}"),
                *start,
                *end,
            );
        }
        Ok(Node::leaf(Kind::Term, s, self.pos))
    }

    fn check_phrase(&mut self, body: &str, s: usize, e: usize) {
        let value = unescape(body);
        if value.chars().count() > 2 && value.starts_with('/') && value.ends_with('/') {
            self.diag(
                codes::EXABEAM_LEGACY_REGEX,
                "a value between slashes may be read as a regular expression: write RGX(\"…\") for a pattern, or drop the slashes for a path",
                s,
                e,
            );
            return;
        }
        let inner = value.trim_matches('`');
        if unescaped(inner, |c| c == '*' || c == '?') && unescaped(body.trim(), char::is_whitespace)
        {
            self.diag(
                codes::EXABEAM_WILDCARD_IN_PHRASE,
                "wildcards do not work inside a quoted phrase",
                s,
                e,
            );
        }
    }

    fn check_tree(&mut self, node: &Node, under_or: bool) {
        // Iterative: a long chain of ORs is wide, not deep, but groups nest.
        let mut stack = vec![(node, under_or)];
        while let Some((node, under_or)) = stack.pop() {
            if node.kind == Kind::Context && under_or {
                self.diag(
                    codes::EXABEAM_CONTEXT_TABLE_OR,
                    "a context table lookup is combined with AND or AND NOT only",
                    node.start,
                    node.end,
                );
            }
            let child_or = under_or || (node.kind == Kind::Or && node.children.len() > 1);
            for child in node.children.iter().rev() {
                stack.push((child, child_or));
            }
        }
    }

    fn check_context_tables(&mut self) {
        if let Some(&(s, e)) = self.context_tables.get(MAX_CONTEXT_TABLES) {
            self.diag(
                codes::EXABEAM_CONTEXT_TABLE_LIMIT,
                format!("at most {MAX_CONTEXT_TABLES} context table lookups per query"),
                s,
                e,
            );
        }
    }

    /// Where each `AS` name is first defined, by its lower-case name.
    fn first_aliases(&self) -> HashMap<String, usize> {
        let mut first_alias: HashMap<String, usize> = HashMap::new();
        for (alias, at) in &self.aliases {
            let at_min = first_alias.entry(alias.to_lowercase()).or_insert(*at);
            *at_min = (*at_min).min(*at);
        }
        first_alias
    }

    /// `exabeam_unknown_field`: every field the query names, once the whole
    /// query is read. `c_` and `m_` fields, and `AS` names defined earlier,
    /// are known.
    fn check_fields(&mut self, first_alias: &HashMap<String, usize>) {
        let catalog = Catalog::cached();
        let uses = std::mem::take(&mut self.fields);
        // Each unknown name's suggestion, computed once per name: a long
        // query repeats them.
        let mut verdicts: HashMap<String, Option<Option<String>>> = HashMap::new();
        for f in uses {
            let lower = f.name.to_lowercase();
            if first_alias.get(&lower).is_some_and(|at| *at < f.start) {
                continue;
            }
            let verdict = verdicts.entry(lower).or_insert_with(|| {
                (!catalog.knows(&f.name)).then(|| catalog.suggest(&f.name).map(str::to_string))
            });
            let Some(suggestion) = verdict.clone() else {
                continue;
            };
            let message = match suggestion {
                Some(near) => format!(
                    "`{}` is not a field of Exabeam's Common Information Model; did you mean `{near}`? A tenant's parsers may still define it",
                    f.name
                ),
                None => format!(
                    "`{}` is not a field of Exabeam's Common Information Model; a tenant's parsers or custom fields (`c_`) may still define it",
                    f.name
                ),
            };
            self.diag(codes::EXABEAM_UNKNOWN_FIELD, message, f.start, f.end);
        }
    }

    /// `exabeam_unknown_value`: an `activity_type`, `subject` or `outcome`
    /// value the CIM does not list, compared without regard to case. A field
    /// that is an `AS` name defined earlier is not the CIM's.
    fn check_values(&mut self, first_alias: &HashMap<String, usize>) {
        let catalog = Catalog::cached();
        let uses = std::mem::take(&mut self.values);
        let mut messages: HashMap<(ValueField, String), Option<String>> = HashMap::new();
        for v in uses {
            if first_alias
                .get(&v.name.to_lowercase())
                .is_some_and(|at| *at < v.start)
            {
                continue;
            }
            let message = messages
                .entry((v.field, v.value.clone()))
                .or_insert_with(|| {
                    (!catalog.knows_value(v.field, &v.value))
                        .then(|| unknown_value_message(catalog, v.field, &v.value))
                })
                .clone();
            if let Some(message) = message {
                self.diag(codes::EXABEAM_UNKNOWN_VALUE, message, v.start, v.end);
            }
        }
    }

    // -- advanced (Search only) -------------------------------------------------

    fn advanced(&mut self) -> Parsed<()> {
        let mut pipes = 0;
        if let Some((_, s, e)) = self.keyword_at(&["FOREACH"]) {
            self.diag(
                codes::EXABEAM_FOREACH_POSITION,
                "FOREACH runs on the result of a preceding query: put a query and | before it",
                s,
                e,
            );
        }
        let mut previous = self.statement()?;
        while self.peek() == Some('|') {
            let ps = self.pos;
            self.expect('|', "operator.pipe")?;
            pipes += 1;
            if pipes == MAX_PIPES + 1 {
                self.diag(
                    codes::EXABEAM_PIPE_LIMIT,
                    format!("at most {MAX_PIPES} pipes"),
                    ps,
                    ps + 1,
                );
            }
            let current = self.statement()?;
            if !current.foreach {
                if !previous.has_select || previous.select.is_empty() {
                    self.diag(
                        codes::EXABEAM_PIPE_MISUSE,
                        "the query before a pipe has no SELECT: write one query with AND or WHERE",
                        ps,
                        ps + 1,
                    );
                } else if !previous.star && current.fields.is_disjoint(&previous.select) {
                    self.diag(
                        codes::EXABEAM_PIPE_MISUSE,
                        "the query after a pipe uses no column the query before it selects: write one query with AND or WHERE",
                        ps,
                        ps + 1,
                    );
                }
            }
            previous = current;
        }
        Ok(())
    }

    fn statement(&mut self) -> Parsed<Statement> {
        let tokens_before = self.out.tokens.len();
        if self.keyword_at(&["FOREACH"]).is_some() {
            let mut info = self.foreach()?;
            info.foreach = true;
            return Ok(info);
        }
        let mut seen: Vec<&'static str> = Vec::new();
        let mut select_items: Vec<Column<'a>> = Vec::new();
        let mut select_star: Option<(usize, usize)> = None;
        let mut group_by: Vec<&'a str> = Vec::new();
        let mut first = true;
        if self.at_end() || matches!(self.peek(), Some('|' | ']')) {
            return fail("an empty statement: a pipe joins two statements", self.pos);
        }
        while !self.at_end() && !matches!(self.peek(), Some('|' | ']')) {
            let Some(kw) = self.keyword_at(&CLAUSES) else {
                if first || seen.last() == Some(&"FROM") {
                    // A bare filter is an implicit WHERE.
                    let tree = self.filter(&STOP)?;
                    self.check_tree(&tree, false);
                    seen.push("WHERE");
                    first = false;
                    continue;
                }
                return fail("expected a clause", self.pos);
            };
            let upper = kw.0.to_uppercase();
            let word = CLAUSES
                .iter()
                .copied()
                .find(|c| *c == upper)
                .unwrap_or(CLAUSES[0]);
            let index = |w: &str| CLAUSES.iter().position(|c| *c == w).unwrap_or(0);
            if let Some(last) = seen.last()
                && index(word) < index(last)
            {
                self.diag(
                    codes::EXABEAM_CLAUSE_ORDER,
                    format!("{word} comes before {last}: [SELECT] [FROM] [WHERE] [AS] [GROUP-BY] [ORDER-BY] [LIMIT]"),
                    kw.1,
                    kw.2,
                );
            }
            if seen.contains(&word) {
                self.diag(
                    codes::EXABEAM_CLAUSE_ORDER,
                    format!("{word} appears twice"),
                    kw.1,
                    kw.2,
                );
            }
            seen.push(word);
            first = false;
            self.take_keyword(&[word], true);
            match word {
                "SELECT" => {
                    let (star, items) = self.select_list()?;
                    select_star = star;
                    select_items = items;
                }
                "FROM" | "AS" => self.alias("type")?,
                "WHERE" => {
                    let tree = self.filter(&STOP)?;
                    self.check_tree(&tree, false);
                }
                "GROUP-BY" => group_by = self.name_list(false)?,
                "ORDER-BY" => {
                    self.name_list(true)?;
                }
                _ => self.limit()?,
            }
        }
        if self.in_foreach > 0 && seen.iter().any(|w| matches!(*w, "GROUP-BY" | "ORDER-BY")) {
            // The character before the cursor, whole (a `]` or a multi-byte one).
            let at = span(self.text, 0, self.pos)
                .char_indices()
                .last()
                .map_or(0, |(i, _)| i);
            self.diag(
                codes::EXABEAM_FOREACH_CLAUSE,
                "a FOREACH sub-query has no GROUP-BY or ORDER-BY",
                at,
                self.pos,
            );
        }
        if !group_by.is_empty() {
            if let Some((s, e)) = select_star {
                self.diag(
                    codes::EXABEAM_GROUP_BY_SELECT_STAR,
                    "GROUP-BY does not combine with SELECT *",
                    s,
                    e,
                );
            }
            let grouped: HashSet<String> = group_by.iter().map(|g| g.to_lowercase()).collect();
            for (column, aggregated, s, e) in select_items.clone() {
                if !aggregated && !grouped.contains(&column.to_lowercase()) {
                    self.diag(
                        codes::EXABEAM_GROUP_BY_COLUMN,
                        format!("{column} is selected but neither grouped nor aggregated"),
                        s,
                        e,
                    );
                }
            }
        }
        let text = self.text;
        let new = &self.out.tokens[tokens_before..];
        let mut info = Statement {
            star: select_star.is_some(),
            ..Statement::default()
        };
        info.fields = new
            .iter()
            .filter(|t| matches!(t.capture, "property" | "type"))
            .map(|t| span(text, t.start, t.end).to_lowercase())
            .collect();
        if seen.contains(&"SELECT") {
            info.has_select = true;
            info.select = select_items
                .iter()
                .map(|(c, ..)| c.to_lowercase())
                .chain(
                    new.iter()
                        .filter(|t| t.capture == "variable")
                        .map(|t| span(text, t.start, t.end).to_lowercase()),
                )
                .collect();
            if select_star.is_some() {
                info.select.insert("*".into());
            }
        }
        Ok(info)
    }

    fn limit(&mut self) -> Parsed<()> {
        self.ws();
        let start = self.pos;
        let digits = self.rest().bytes().take_while(u8::is_ascii_digit).count();
        let value = span(self.text, start, start + digits);
        if digits == 0 || value.bytes().all(|b| b == b'0') {
            return fail("LIMIT takes a positive integer", self.pos);
        }
        self.tok(start, start + digits, "number");
        self.pos = start + digits;
        Ok(())
    }

    fn foreach(&mut self) -> Parsed<Statement> {
        // A FOREACH in a FOREACH's body nests as a group does: the same
        // limit keeps the stack (#1612).
        self.deeper()?;
        self.take_keyword(&["FOREACH"], true);
        let Some((name, s, e)) = self.column_at() else {
            return fail("FOREACH names a field", self.pos);
        };
        self.tok(s, e, "property");
        self.note_field(name, s, e);
        self.pos = e;
        self.expect('[', "punctuation.bracket")?;
        self.in_foreach += 1;
        let inner = self.statement()?;
        self.in_foreach -= 1;
        self.expect(']', "punctuation.bracket")?;
        if self.take_keyword(&["LIMIT"], true).is_some() {
            self.limit()?;
        }
        self.depth -= 1;
        Ok(inner)
    }

    /// The columns of `SELECT`: the span of `*` if there is one, and each
    /// other column with whether it is aggregated.
    fn select_list(&mut self) -> Parsed<SelectList<'a>> {
        let mut star = None;
        let mut items = Vec::new();
        self.take_keyword(&["DISTINCT"], true);
        loop {
            self.ws();
            if self.rest().starts_with('*') {
                self.tok(self.pos, self.pos + 1, "operator");
                star = Some((self.pos, self.pos + 1));
                self.pos += 1;
            } else {
                let Some((name, s, e)) = self.column_at() else {
                    return fail("expected a column", self.pos);
                };
                if tail(self.text, e).trim_start().starts_with('(') {
                    self.select_call(name, s, e)?;
                    items.push((name, true, s, e));
                } else {
                    self.tok(s, e, "property");
                    self.note_field(name, s, e);
                    self.pos = e;
                    items.push((name, false, s, e));
                }
            }
            if self.take_keyword(&["AS"], true).is_some() {
                self.alias("variable")?;
            }
            if self.peek() == Some(',') {
                self.expect(',', "punctuation.delimiter")?;
                continue;
            }
            return Ok((star, items));
        }
    }

    fn select_call(&mut self, name: &'a str, s: usize, e: usize) -> Parsed<()> {
        let upper = name.to_uppercase();
        self.pos = e;
        if upper == "RGX_EXTRACT" {
            self.rgx_extract += 1;
            if self.rgx_extract == MAX_RGX_EXTRACT + 1 {
                self.diag(
                    codes::EXABEAM_RGX_EXTRACT_LIMIT,
                    format!("at most {MAX_RGX_EXTRACT} RGX_EXTRACT per query"),
                    s,
                    e,
                );
            }
            if !one_case(name) {
                self.diag(
                    codes::EXABEAM_KEYWORD_CASE,
                    format!("`{name}`: write RGX_EXTRACT or rgx_extract"),
                    s,
                    e,
                );
            }
            self.tok(s, e, "function.builtin");
            self.expect('(', "punctuation.bracket")?;
            let mut args = 0;
            let mut pattern: Option<(&'a str, usize, usize)> = None;
            while self.peek() != Some(')') {
                if matches!(self.peek(), Some('"' | '\'')) {
                    pattern = Some(self.string()?);
                } else {
                    let Some((field, fs, fe)) = self.column_at() else {
                        return fail("expected a field or a pattern", self.pos);
                    };
                    self.tok(fs, fe, "property");
                    self.note_field(field, fs, fe);
                    self.pos = fe;
                }
                args += 1;
                if self.peek() == Some(',') {
                    self.expect(',', "punctuation.delimiter")?;
                }
            }
            self.expect(')', "punctuation.bracket")?;
            match pattern {
                Some((body, ps, pe)) if args == 1 || args == 2 => {
                    if let Some(why) = re2_refusal(&unescape(body)) {
                        self.diag(
                            codes::EXABEAM_REGEX,
                            format!("invalid RE2 pattern: {why}"),
                            ps,
                            pe,
                        );
                    }
                }
                _ => self.diag(
                    codes::EXABEAM_FUNCTION_ARITY,
                    "RGX_EXTRACT takes an optional field and a double-quoted pattern: RGX_EXTRACT([field,] \"pattern\")",
                    s,
                    self.pos,
                ),
            }
            return Ok(());
        }
        let aggregate = AGGREGATES.contains(&upper.as_str());
        if aggregate && !one_case(name) {
            self.diag(
                codes::EXABEAM_KEYWORD_CASE,
                format!("`{name}`: write {upper} or {}", upper.to_lowercase()),
                s,
                e,
            );
        }
        if aggregate {
            self.tok(s, e, "function.builtin");
        } else {
            self.tok(s, e, "error");
            let message = match foreign_hint(&upper) {
                Some(hint) => format!(
                    "{name}() is not an Exabeam aggregation (COUNT, MIN, MAX, SUM, AVG, RGX_EXTRACT): {hint}"
                ),
                None => format!(
                    "{name}() is not an Exabeam aggregation (COUNT, MIN, MAX, SUM, AVG, RGX_EXTRACT)"
                ),
            };
            self.diag(codes::EXABEAM_UNKNOWN_FUNCTION, message, s, e);
        }
        self.expect('(', "punctuation.bracket")?;
        self.ws();
        if self.rest().starts_with('*') {
            if upper != "COUNT" {
                self.diag(
                    codes::EXABEAM_FUNCTION_ARITY,
                    format!("{name}(*): only COUNT takes *"),
                    self.pos,
                    self.pos + 1,
                );
            }
            self.tok(self.pos, self.pos + 1, "operator");
            self.pos += 1;
        } else {
            let Some((field, fs, fe)) = self.column_at() else {
                return fail("an aggregation takes one field", self.pos);
            };
            self.tok(fs, fe, "property");
            self.note_field(field, fs, fe);
            self.pos = fe;
        }
        if self.peek() == Some(',') {
            self.diag(
                codes::EXABEAM_FUNCTION_ARITY,
                format!("{name}() takes one field"),
                self.pos,
                self.pos + 1,
            );
            while self.peek() != Some(')') && !self.at_end() {
                self.pos += self.rest().chars().next().map_or(1, char::len_utf8);
            }
        }
        self.expect(')', "punctuation.bracket")?;
        Ok(())
    }

    fn alias(&mut self, capture: &'static str) -> Parsed<()> {
        let Some((name, s, e)) = self.word_at() else {
            return fail("expected a name", self.pos);
        };
        if is_reserved(name) {
            self.diag(
                codes::EXABEAM_RESERVED_ALIAS,
                format!("`{name}` is a reserved word"),
                s,
                e,
            );
        }
        self.tok(s, e, capture);
        self.aliases.push((name.to_string(), s));
        self.pos = e;
        Ok(())
    }

    fn name_list(&mut self, order_by: bool) -> Parsed<Vec<&'a str>> {
        let mut names = Vec::new();
        loop {
            let Some((name, s, e)) = self.column_at() else {
                return fail("expected a column", self.pos);
            };
            self.tok(s, e, "property");
            self.note_field(name, s, e);
            self.pos = e;
            names.push(name);
            if order_by {
                self.take_keyword(&["ASC", "DESC"], true);
            }
            if self.peek() == Some(',') {
                self.expect(',', "punctuation.delimiter")?;
                continue;
            }
            return Ok(names);
        }
    }
}

/// Check `text` under `profile`: every finding and the highlight tokens.
pub fn check(text: &str, profile: Profile) -> Checked {
    #[cfg(test)]
    READS.set(READS.get() + 1);
    Parser::new(text, profile).parse()
}

/// The first error of the verdict parser under the `search` profile, before
/// the analysis places it: its message and offset. What `tests/tree_verdicts.rs`
/// holds the tree's error to. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_reference_error(text: &str) -> Option<(String, usize)> {
    Parser::new(text, Profile::Search)
        .top()
        .err()
        .map(|e| (e.message, e.pos))
}

//! KQL as Elasticsearch's own parser reads it: the query inside ES|QL's `KQL("…")` (#4475).
//!
//! Verus: out of scope (rule 5): mirrors Elasticsearch's KQL grammar, which moves with the vendor
//!
//! Elasticsearch does not run Kibana's grammar there. It has its own, `KqlBase.g4` (read at
//! elastic/elasticsearch v9.2.0; `tests/elasticsearch_verdicts.rs` holds this module to the
//! verdicts of a live 9.2.0 and 8.19.8), and the two differ in what they accept and in what an
//! accepted query means:
//!
//! - **Precedence.** `and` and `or` bind equally and group to the right, so
//!   `a:1 and b:2 or c:3` is `a:1 and (b:2 or c:3)`. In a value list they group to the left:
//!   `a:(1 or 2 and 3)` is `a:((1 or 2) and 3)`. The tree has that shape.
//! - **Keywords.** `not(a:1)` needs no space, `not not a:1` is a query, and an `and`, `or` or
//!   `not` where no operator fits is text (`a:1 and`, `a:(1 or not)`).
//! - **Characters.** U+3000 is white space and a no-break space is not; `\ ` is an escaped
//!   space; a field name is one word.
//! - **Quoted strings.** The lexer takes the longest string: a `"` with a `\` before it closes
//!   one only when no other `"` does, even after `\\`. A `\u` needs four hex digits, and
//!   surrogates are refused.
//! - **Nested queries.** `field:{ … }` takes no value without a field.
//!
//! The tree has the kinds of Kibana's (`syntax.rs`), so the checks, the highlight and the
//! ECS checks read both.

use crate::AnalyzeResult;
use crate::check::{Reader, node_span, range};
use crate::parser::{
    MAX_DEPTH, MISSING_BRACE, MISSING_PAREN, MISSING_VALUE, Parsed, RANGE_OPS, UNEXPECTED, at,
    close,
};
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use opentide_core::{ByteSpan, Diagnostic, LineIndex, Severity, codes};
use opentide_parse::{
    Grammar, Input, LastParse, Lexeme, Marker, Parser, TokenSet, build, push_lexeme, tile,
};
use std::rc::Rc;

/// The parser's message for a value with no field in a nested query.
pub(crate) const NESTED_VALUE: &str =
    "a nested query `field:{ ... }` needs a field for every value (`name:value`)";

/// Parses a query as Elasticsearch's KQL parser reads it, checks it, and highlights it.
///
/// `lucene_parses` is the Lucene grammar's verdict on a text, as for [`crate::analyze`].
pub fn analyze(source: &str, lucene_parses: fn(&str) -> bool) -> AnalyzeResult {
    crate::check::analyze(source, lucene_parses, Reader::Elasticsearch)
}

/// [`crate::ecs_diagnostics`] of the query as Elasticsearch reads it.
pub fn ecs_diagnostics(source: &str) -> Vec<Diagnostic> {
    crate::ecs::diagnostics(&parse_memo(source), source)
}

/// Whether Elasticsearch's KQL grammar accepts `source`: no syntax error.
#[must_use]
pub fn parses(source: &str) -> bool {
    parse(source).1.errors.is_empty()
}

/// The parts of `source` that Elasticsearch 8.19 does not read as 9.2 does, when it parses:
/// a value list that holds more than one value, a `not` or a list (`a:(1 or 2)`), which it
/// rejects or searches as text, and a `not` with words on both sides in a value
/// (`a:foo not bar`), which it rejects. Elasticsearch 9.0.7, 9.1.4 and 9.2.0 are the first
/// releases with today's grammar; 8.19 never got it.
#[must_use]
pub fn newer_grammar(source: &str) -> Vec<(NewerForm, ByteSpan)> {
    let parsed = parse_memo(source);
    let (root, parse) = &*parsed;
    if !parse.errors.is_empty() {
        return Vec::new();
    }
    let mut found = Vec::new();
    // The end of the outermost list reported: the lists inside it are the same finding.
    let mut reported = 0;
    for node in root.descendants() {
        let form = match node.kind() {
            K::ValueList
                if node
                    .children()
                    .any(|c| matches!(c.kind(), K::OrList | K::AndList | K::ValueList)) =>
            {
                NewerForm::ValueList
            }
            K::NotList => NewerForm::NotValue,
            K::UnquotedLiteral if inner_not(&node) => NewerForm::InnerNot,
            _ => continue,
        };
        let span = node_span(node.text_range());
        if span.start >= reported {
            reported = span.end;
            found.push((form, span));
        }
    }
    found
}

/// A form of [`newer_grammar`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NewerForm {
    /// `field:(a or b)`, `field:((a))`.
    ValueList,
    /// `field:not a`, `field:(not a)`: 8.19 searches for the text `not a`, or rejects what it
    /// cannot read as text.
    NotValue,
    /// `field:a not b`.
    InnerNot,
}

/// Whether a value has a `not` with a word after it that is not its first word.
fn inner_not(literal: &SyntaxNode) -> bool {
    let mut words = literal
        .children_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
        .filter(|t| t.kind() == K::Word)
        .skip(1)
        .peekable();
    while let Some(word) = words.next() {
        if word.text().eq_ignore_ascii_case("not") && words.peek().is_some() {
            return true;
        }
    }
    false
}

/// The tree of `source` and its errors as indented text, for the snapshot tests. Not API.
#[doc(hidden)]
#[must_use]
pub fn debug_parse(source: &str) -> String {
    let (root, parse) = parse(source);
    crate::parser::debug_parsed(&root, &parse)
}

// ---- Checks -----------------------------------------------------------------

/// `kuery_mixed_operators`: `and` and `or` side by side where Elasticsearch's grouping is not
/// Kibana's: an `or` after an `and` (`a and b or c`), and in a value list an `and` after an
/// `or`. `a or b and c` means the same to both and is left alone. One finding per run of
/// clauses, at the first operator the two group differently.
pub(crate) fn mixed_operators(
    chains: &[SyntaxNode],
    source: &str,
    lines: &LineIndex<'_>,
) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    // The chains nested in a run of clauses share its end, those nested in a value list its
    // start, and the walk hands the outermost over first. A group inside has bounds of its own.
    let mut reported: Option<usize> = None;
    let mut reported_list: Option<usize> = None;
    for chain in chains {
        let bounds = node_span(chain.text_range());
        let (inner, op, grouped, kibana) = match chain.kind() {
            // `a and (b or c)`: the `or` chain is the last operand.
            K::AndQuery => {
                let Some(inner) = chain.last_child().filter(|c| c.kind() == K::OrQuery) else {
                    continue;
                };
                if reported == Some(bounds.end) {
                    continue;
                }
                reported = Some(bounds.end);
                (inner, K::OrKw, "`a and (b or c)`", "`(a and b) or c`")
            }
            // `(a or b) and c`: the `or` chain is the first operand.
            K::AndList => {
                let Some(inner) = chain.first_child().filter(|c| c.kind() == K::OrList) else {
                    continue;
                };
                if reported_list == Some(bounds.start) {
                    continue;
                }
                reported_list = Some(bounds.start);
                (inner, K::AndKw, "`(a or b) and c`", "`a or (b and c)`")
            }
            _ => continue,
        };
        let operator = if op == K::OrKw { &inner } else { chain }
            .children_with_tokens()
            .find(|e| e.kind() == op);
        let Some(operator) = operator else {
            continue;
        };
        let written = if op == K::OrKw {
            "`a and b or c`"
        } else {
            "`a or b and c`"
        };
        let word = crate::check::text(operator.text_range(), source);
        out.push(Diagnostic::warning(
            codes::KUERY_MIXED_OPERATORS,
            format!(
                "Elasticsearch gives `and` and `or` the same precedence here, so {written} is read as {grouped} (Kibana reads {kibana}); add parentheses around the clauses this `{word}` should join"
            ),
            range(lines, node_span(operator.text_range())),
        ));
    }
    out
}

/// What Elasticsearch refuses in a quoted string, and whether it is a string that runs on past
/// the end its author gave it. When the query `parses` all the same, such a string is a warning.
pub(crate) fn quoted_string(
    token: &SyntaxToken,
    parses: bool,
    lines: &LineIndex<'_>,
) -> Option<(Diagnostic, bool)> {
    let text = token.text();
    let start = usize::from(token.text_range().start());
    let bytes = text.as_bytes();
    // Every offset is a `\` or the ASCII byte after it, so the spans are on char boundaries.
    for (i, next) in escapes(text) {
        // `"C:\\"` with a later quote: the pair is a backslash, and the `"` after it would
        // close the string for Kibana.
        if next == b'\\' && bytes.get(i + 2) == Some(&b'"') && i + 3 < bytes.len() {
            let severity = if parses {
                Severity::Warning
            } else {
                Severity::Error
            };
            let mut d = Diagnostic::error(
                    codes::KUERY_PARSE_ERROR,
                    "Elasticsearch reads the `\"` after a backslash as part of the string, even after `\\\\`, so this string runs on to a later quote; write the last backslash as `\\u005C`",
                    range(lines, ByteSpan::new(start + i, start + i + 2)),
                )
                .with_suggestion("\\u005C");
            d.severity = severity;
            return Some((d, !parses));
        }
        if next == b'u' {
            let code = text
                .get(i + 2..i + 6)
                .filter(|hex| hex.bytes().all(|b| b.is_ascii_hexdigit()))
                .and_then(|hex| u32::from_str_radix(hex, 16).ok());
            match code {
                None => {
                    return Some((
                        Diagnostic::error(
                            codes::KUERY_PARSE_ERROR,
                            "Elasticsearch rejects `\\u` without four hex digits after it; write `\\\\u` for a backslash and a `u`",
                            range(lines, ByteSpan::new(start + i, start + i + 2)),
                        )
                        .with_suggestion("\\\\u"),
                        false,
                    ));
                }
                Some(0xD800..=0xDFFF) => return Some((surrogate(lines, start + i), false)),
                Some(_) => {}
            }
        }
    }
    None
}

/// `\uD83D` in an unquoted value: a surrogate, which Elasticsearch refuses.
pub(crate) fn unquoted_surrogate(
    value: &str,
    start: usize,
    lines: &LineIndex<'_>,
) -> Option<Diagnostic> {
    // The lexer takes `\u` only with its four hex digits.
    let (i, _) = escapes(value).find(|&(i, next)| {
        next == b'u'
            && value
                .get(i + 2..i + 6)
                .and_then(|hex| u32::from_str_radix(hex, 16).ok())
                .is_some_and(|code| (0xD800..=0xDFFF).contains(&code))
    })?;
    Some(surrogate(lines, start + i))
}

/// The escapes of `text`, read as pairs from the start (`\\u` is a backslash and then a `u`):
/// the offset of each one's `\`, and the byte after it.
fn escapes(text: &str) -> impl Iterator<Item = (usize, u8)> + '_ {
    let mut bytes = text.bytes().enumerate();
    std::iter::from_fn(move || {
        let (at, _) = bytes.find(|&(_, b)| b == b'\\')?;
        let (_, next) = bytes.next()?;
        Some((at, next))
    })
}

/// The finding for the surrogate of the `\uXXXX` whose `\` is at byte `at`.
fn surrogate(lines: &LineIndex<'_>, at: usize) -> Diagnostic {
    Diagnostic::error(
        codes::KUERY_PARSE_ERROR,
        "Elasticsearch rejects a surrogate in a `\\uXXXX` escape; write the character itself",
        range(lines, ByteSpan::new(at, at + 6)),
    )
}

// ---- Lexer ------------------------------------------------------------------

/// `WHITESPACE`.
fn is_space(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\r' | '\u{3000}')
}

/// The lexemes of `source`.
fn lex(source: &str) -> Vec<Lexeme> {
    let mut out = Vec::new();
    let mut pos = 0;
    while let Some(rest) = source.get(pos..).filter(|r| !r.is_empty()) {
        let (kind, len) = token(rest);
        push_lexeme(&mut out, kind.raw(), pos, pos + len);
        pos += len;
    }
    tile(source, out, K::ErrorToken.raw())
}

/// The kind and the length, at least one character, of the token `rest` starts with.
fn token(rest: &str) -> (K, usize) {
    let Some(first) = rest.chars().next() else {
        return (K::ErrorToken, 1);
    };
    match first {
        ':' => (K::Colon, 1),
        '<' if rest.starts_with("<=") => (K::Lte, 2),
        '<' => (K::Lt, 1),
        '>' if rest.starts_with(">=") => (K::Gte, 2),
        '>' => (K::Gt, 1),
        '(' => (K::LParen, 1),
        ')' => (K::RParen, 1),
        '{' => (K::LBrace, 1),
        '}' => (K::RBrace, 1),
        '"' => quoted_len(rest).map_or((K::ErrorToken, 1), |len| (K::QuotedString, len)),
        c if is_space(c) => (
            K::Whitespace,
            rest.find(|c| !is_space(c)).unwrap_or(rest.len()),
        ),
        c => match word_len(rest) {
            0 => (K::ErrorToken, c.len_utf8()),
            len => (word_kind(rest.get(..len).unwrap_or("")), len),
        },
    }
}

fn word_kind(word: &str) -> K {
    if word.eq_ignore_ascii_case("or") {
        K::OrKw
    } else if word.eq_ignore_ascii_case("and") {
        K::AndKw
    } else if word.eq_ignore_ascii_case("not") {
        K::NotKw
    } else {
        K::Word
    }
}

/// The length of the quoted string at the start of `rest`: `'"' QUOTED_CHAR* '"'`, where
/// `QUOTED_CHAR` is `\"` or any character but `"`, a `\` included. The longest match ends at
/// the first `"` with no `\` before it, else at the last `"`. `None` when there is none:
/// then no `"` is left after this one, so no later scan reads the text again.
fn quoted_len(rest: &str) -> Option<usize> {
    let bytes = rest.as_bytes();
    let mut last = None;
    for (i, &b) in bytes.iter().enumerate().skip(1) {
        if b == b'"' {
            last = Some(i + 1);
            if bytes[i - 1] != b'\\' {
                break;
            }
        }
    }
    last
}

/// The length of the `UNQUOTED_LITERAL` or `WILDCARD` at the start of `rest`, 0 for none.
fn word_len(rest: &str) -> usize {
    let mut len = 0;
    while let Some(c) = rest.get(len..).and_then(|r| r.chars().next()) {
        if is_space(c) || matches!(c, '(' | ')' | ':' | '<' | '>' | '"' | '{' | '}') {
            break;
        }
        let unit = if c == '\\' {
            escape_len(rest.get(len + 1..).unwrap_or(""))
        } else {
            c.len_utf8()
        };
        if unit == 0 {
            break;
        }
        len += unit;
    }
    len
}

/// The length of the escape whose `\` stands before `after`, 0 when it is none.
fn escape_len(after: &str) -> usize {
    let bytes = after.as_bytes();
    match bytes.first() {
        Some(
            b't' | b'r' | b' ' | b'\\' | b'(' | b')' | b':' | b'<' | b'>' | b'"' | b'*' | b'{'
            | b'}',
        ) => return 2,
        Some(b'u' | b'U')
            if bytes
                .get(1..5)
                .is_some_and(|hex| hex.iter().all(u8::is_ascii_hexdigit)) =>
        {
            return 6;
        }
        _ => {}
    }
    for word in ["and", "or", "not"] {
        if after
            .get(..word.len())
            .is_some_and(|w| w.eq_ignore_ascii_case(word))
        {
            // The `\` alone: the keyword's letters are ordinary characters, which `word_len`
            // reads next.
            return 1;
        }
    }
    // The grammar ignores case: `\N`, `\R` and `\T` are escapes to it as well.
    if matches!(bytes.first(), Some(b'n' | b'N' | b'R' | b'T')) {
        2
    } else {
        0
    }
}

// ---- Grammar ----------------------------------------------------------------

/// The parse of `source`, kept for the last text on this thread as [`crate::parser`]'s is.
pub(crate) fn parse_memo(source: &str) -> Rc<Parsed> {
    thread_local! {
        static LAST: LastParse<Parsed> = const { LastParse::new() };
    }
    LAST.with(|last| last.get(source, parse))
}

pub(crate) fn parse(source: &str) -> Parsed {
    let grammar = Grammar {
        eof: K::Eof.raw(),
        error: K::Error.raw(),
        trivia: const { K::set(&[K::Whitespace]) },
        max_depth: MAX_DEPTH,
    };
    let input = Input::new(source, lex(source), grammar);
    let mut p = Parser::new(&input);
    let root = p.start();
    if !p.at_eof() {
        query(&mut p, false);
    }
    // As Kibana's grammar here: skip what cannot continue the query, and read on.
    at(&mut p, K::Eof);
    while !p.at_eof() {
        p.err_and_bump(UNEXPECTED);
        if p.at_set(STARTS) {
            query(&mut p, false);
        }
    }
    root.complete(&mut p, K::SourceFile.raw());
    let parse = build(&input, p.finish());
    (SyntaxNode::new_root(parse.green.clone()), parse)
}

/// What starts a clause.
const STARTS: TokenSet = K::set(&[
    K::LParen,
    K::QuotedString,
    K::Word,
    K::OrKw,
    K::AndKw,
    K::NotKw,
]);

/// `query` and, when `nested`, `nestedSubQuery`: clauses joined by `and` and `or`, which
/// group to the right. A run of one operator is one flat node, as Kibana's chains are.
fn query(p: &mut Parser<'_>, nested: bool) {
    let chain = p.start();
    clause(p, nested);
    chain_from(p, chain, nested);
}

/// The rest of the chain whose first clause `chain` holds: the operator after it, and at a
/// change of operator the chain that starts with the clause before the change.
fn chain_from(p: &mut Parser<'_>, chain: Marker, nested: bool) {
    let (op, kind) = match p.current() {
        k if k == K::OrKw.raw() => (K::OrKw, K::OrQuery),
        k if k == K::AndKw.raw() => (K::AndKw, K::AndQuery),
        _ => {
            // For an error's expected set.
            p.at_set(const { K::set(&[K::AndKw, K::OrKw]) });
            chain.abandon(p);
            return;
        }
    };
    loop {
        p.bump();
        let next = p.start();
        clause(p, nested);
        if at(p, op) {
            next.abandon(p);
            continue;
        }
        if p.at_set(const { K::set(&[K::AndKw, K::OrKw]) }) && p.enter() {
            chain_from(p, next, nested);
            p.exit();
        } else {
            next.abandon(p);
        }
        break;
    }
    chain.complete(p, kind.raw());
}

/// `simpleQuery` and, when `nested`, `nestedSimpleSubQuery`.
fn clause(p: &mut Parser<'_>, nested: bool) {
    if at(p, K::NotKw) && !not_is_text(p) {
        if !p.enter() {
            return;
        }
        let m = p.start();
        p.bump();
        clause(p, false);
        m.complete(p, K::NotQuery.raw());
        p.exit();
        return;
    }
    if at(p, K::LParen) {
        if !p.enter() {
            return;
        }
        let m = p.start();
        p.bump();
        query(p, nested);
        close(p, K::RParen, MISSING_PAREN);
        m.complete(p, K::Group.raw());
        p.exit();
        return;
    }
    skip_error_tokens(p);
    let after = p.nth(1);
    let is_field = matches!(p.current(), k if k == K::Word.raw() || k == K::QuotedString.raw())
        && (after == K::Colon.raw() || RANGE_OPS.contains(after));
    let outer = p.start();
    if !is_field {
        if nested && STARTS.contains(p.current()) && p.current_text() != "*" {
            p.error(NESTED_VALUE);
        }
        if literal(p) {
            outer.complete(p, K::ValueExpression.raw());
        } else {
            outer.abandon(p);
            p.error(MISSING_VALUE);
        }
        return;
    }
    let field = p.start();
    if p.current() == K::QuotedString.raw() {
        p.bump();
    } else {
        let word = p.start();
        p.bump();
        word.complete(p, K::UnquotedLiteral.raw());
    }
    field.complete(p, K::Field.raw());
    let colon = at(p, K::Colon);
    p.bump();
    if !colon {
        range_value(p);
        outer.complete(p, K::RangeExpression.raw());
    } else if at(p, K::LBrace) {
        if p.enter() {
            p.bump();
            query(p, true);
            close(p, K::RBrace, MISSING_BRACE);
            p.exit();
        }
        outer.complete(p, K::NestedQuery.raw());
    } else {
        value(p);
        outer.complete(p, K::FieldValueExpression.raw());
    }
}

/// `rangeQueryValue`: words, none of them a keyword, or a quoted string.
fn range_value(p: &mut Parser<'_>) {
    skip_error_tokens(p);
    if at(p, K::QuotedString) {
        p.bump();
        return;
    }
    if !at(p, K::Word) {
        p.error(MISSING_VALUE);
        return;
    }
    let m = p.start();
    while p.current() == K::Word.raw() {
        p.bump();
    }
    m.complete(p, K::UnquotedLiteral.raw());
}

/// `fieldQueryValue`: a literal, `not` and a value, or a list in parentheses.
fn value(p: &mut Parser<'_>) {
    if at(p, K::NotKw) && !not_is_text(p) {
        if !p.enter() {
            return;
        }
        let m = p.start();
        p.bump();
        value(p);
        m.complete(p, K::NotList.raw());
        p.exit();
    } else if at(p, K::LParen) {
        value_list(p);
    } else {
        skip_error_tokens(p);
        if !literal(p) {
            p.error(MISSING_VALUE);
        }
    }
}

/// `'(' booleanFieldQueryValue ')'`: values joined by `and` and `or`, which group to the
/// left. A run of one operator is one flat node.
fn value_list(p: &mut Parser<'_>) {
    if !p.enter() {
        return;
    }
    let list = p.start();
    p.bump();
    let mut chain = p.start();
    value(p);
    let mut joined: Option<(K, K)> = None;
    loop {
        let (op, kind) = match p.current() {
            k if k == K::OrKw.raw() => (K::OrKw, K::OrList),
            k if k == K::AndKw.raw() => (K::AndKw, K::AndList),
            _ => break,
        };
        // A change of operator closes the run so far, the first operand of the next.
        if let Some((before, kind_before)) = joined
            && before != op
        {
            let done = chain.complete(p, kind_before.raw());
            chain = done.precede(p);
        }
        joined = Some((op, kind));
        p.bump();
        value(p);
    }
    match joined {
        Some((_, kind)) => {
            chain.complete(p, kind.raw());
        }
        None => chain.abandon(p),
    }
    close(p, K::RParen, MISSING_PAREN);
    list.complete(p, K::ValueList.raw());
    p.exit();
}

/// A character no token takes is an error node; a value may follow it.
fn skip_error_tokens(p: &mut Parser<'_>) {
    while p.current() == K::ErrorToken.raw() {
        p.err_and_bump(UNEXPECTED);
    }
}

/// `fieldQueryValueLiteral`: a quoted string, or words with the keywords that are text there.
fn literal(p: &mut Parser<'_>) -> bool {
    p.at_set(const { K::set(&[K::Word, K::QuotedString]) });
    if p.current() == K::QuotedString.raw() {
        p.bump();
        return true;
    }
    if !p.at_set(const { K::set(&[K::Word, K::OrKw, K::AndKw, K::NotKw]) }) {
        return false;
    }
    let m = p.start();
    let alone = p.current() == K::NotKw.raw();
    p.bump_as(K::Word.raw());
    if !alone {
        // A further word continues the value; it is not worth naming in an expected set.
        while matches!(p.current(), k if k == K::Word.raw() || k == K::NotKw.raw()) {
            p.bump_as(K::Word.raw());
        }
        if joiner_is_text(p) {
            p.bump_as(K::Word.raw());
        }
    }
    m.complete(p, K::UnquotedLiteral.raw());
    true
}

/// How many joiners in a row [`joiners`] counts. From a longer run, a joiner is an operator and
/// the next one a value, two at a time, so the answers near its end are exact.
const JOINER_RUN: usize = 64;

/// The `and`s and `or`s in a row from the `n`th token on, and whether the clause ends there.
fn joiners(p: &Parser<'_>, n: usize) -> (usize, bool) {
    let joiner = |k| k == K::AndKw.raw() || k == K::OrKw.raw();
    let run = (0..JOINER_RUN)
        .take_while(|&i| joiner(p.nth(n + i)))
        .count();
    let next = p.nth(n + run);
    let ends = [K::Eof, K::RParen, K::RBrace]
        .iter()
        .any(|k| next == k.raw());
    (run, ends)
}

/// Whether the `and` or `or` after a value belongs to it. ANTLR tries that first and keeps it
/// when the rest still parses. A value may end with one joiner, or be one, so what counts is
/// the length of the run: `a:1 and` and `a:1 and or b:1` start with the value `1 and`, and
/// `a:1 and or` is `a:1` and the value `or`.
fn joiner_is_text(p: &Parser<'_>) -> bool {
    match joiners(p, 0) {
        (0 | JOINER_RUN, _) => false,
        (run, ends) => (run % 2 == 1) == ends,
    }
}

/// Whether a `not` is the text `not`: nothing it could negate follows. The joiners after it are
/// read as [`joiner_is_text`] says: `not or b:1` is `not`, or `b:1`; `not or or b:1` is what
/// has no `or`, or `b:1`.
fn not_is_text(p: &Parser<'_>) -> bool {
    match joiners(p, 1) {
        (0, ends) => ends,
        (run, ends) => !ends && run % 2 == 1,
    }
}

#[cfg(test)]
#[path = "elasticsearch_tests.rs"]
mod tests;

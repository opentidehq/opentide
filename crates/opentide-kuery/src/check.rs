//! The one walk over a Kibana KQL tree (ADR 0014 §5a) and the checks that
//! read what it gathers: the diagnostics, and each token's capture handed to
//! the highlight.

use crate::highlight::capture;
use crate::syntax::{SyntaxElement, SyntaxKind as K, SyntaxNode, SyntaxToken};
use crate::{AnalyzeResult, Kibana, cut, elasticsearch, parser};
use opentide_core::{ByteSpan, Diagnostic, LineIndex, Range, Severity, codes};
use opentide_highlight::{HighlightSpec, tokens_in};
use opentide_parse::TokenSet;
#[cfg(verus_keep_ghost)]
use opentide_spec::{ascii_alnum, backslashes_before, starts_escape};
use regex::Regex;
use rowan::{NodeOrToken, TextRange, TextSize};
use std::sync::OnceLock;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// The parser that runs a query: what the checks and their messages depend on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Reader {
    /// Kibana's, for a rule with `language: kuery`.
    Kibana(Kibana),
    /// Elasticsearch's, for ES|QL's `KQL()` ([`crate::elasticsearch`]).
    Elasticsearch,
}

impl Reader {
    fn name(self) -> &'static str {
        match self {
            Self::Kibana(_) => "Kibana",
            Self::Elasticsearch => "Elasticsearch",
        }
    }

    fn is_kibana(self) -> bool {
        matches!(self, Self::Kibana(_))
    }

    /// Whether a `not ` inside an unquoted value is text ([`Kibana::reads_embedded_not`]).
    fn reads_embedded_not(self) -> bool {
        match self {
            Self::Kibana(kibana) => kibana.reads_embedded_not(),
            Self::Elasticsearch => true,
        }
    }
}

/// [`crate::analyze`]: one walk, then the checks in its order, then the
/// highlight from the captures it gathered.
#[expect(
    clippy::expect_used,
    reason = "loads the HighlightSpec compiled in (highlights/spec.toml): a bad spec fails the tests, never a user's document"
)]
pub(crate) fn analyze(
    source: &str,
    lucene_parses: fn(&str) -> bool,
    reader: Reader,
) -> AnalyzeResult {
    let spec = HighlightSpec::shared().expect("highlight spec");
    // Kibana reads `or`, `and`, and `not` as keywords only with whitespace
    // after them; at the end of the query or before `)` they are value text.
    let parsed = match reader {
        Reader::Kibana(kibana) => parser::parse_memo_on(source, kibana.reads_embedded_not()),
        Reader::Elasticsearch => elasticsearch::parse_memo(source),
    };
    let (root, parse) = &*parsed;
    let lines = LineIndex::new(source);
    // Recovery builds fragments after a syntax error that Kibana never
    // reads: the advice about text and Lucene shapes is for what Kibana
    // parsed, so a node past the first error gets none.
    let first_error = parse.errors.iter().map(|e| e.gap.start()).min();
    // One walk over the tree (ADR 0014 §5a): it gathers the highlight, the
    // characters no token takes and the elements the checks read, which
    // run after it, in the walk's order, as they need every error token.
    let walked = walk(root, !reader.is_kibana());
    // The characters no token takes (a lone `\`), sorted: a node glued to
    // one (`process\-name`) is part of the same broken word.
    let error_tokens = ErrorSpans::new(walked.error_tokens);
    let error_starts_at = |at: TextSize| error_tokens.starts_at(at.into());
    let error_ends_at = |at: TextSize| error_tokens.ends_at(at.into());
    let glued_after = |node: &SyntaxNode| error_starts_at(node.text_range().end());
    let recovered = |node: &SyntaxNode| {
        first_error.is_some_and(|at| node.text_range().end() > at) || glued_after(node)
    };
    // Lucene shapes: reported on a clean parse. On a broken one they still
    // count toward `looks_like_lucene` (Lucene text breaks KQL), except in a
    // fragment glued to a character no token takes (`process\-name`: the
    // `-` follows a `\`, it is no prefix).
    let glued = |node: &SyntaxNode| error_ends_at(node.text_range().start());
    let mut lucene_signals = Vec::new();
    let mut diagnostics = Vec::new();
    if let Some(d) = parse_error(root, parse, source, &lines, &walked.error_nodes) {
        diagnostics.push(d);
    }
    for element in walked.checked {
        match element {
            NodeOrToken::Node(node) => match node.kind() {
                K::UnquotedLiteral => {
                    if !reader.reads_embedded_not() {
                        diagnostics.extend(embedded_not(&node, source, &lines));
                    }
                    if !glued(&node)
                        && let Some((d, sign)) = lucene_syntax(&node, source, &lines)
                    {
                        if first_error.is_none() {
                            diagnostics.push(d);
                        }
                        lucene_signals.push(sign);
                    }
                    if reader.is_kibana() {
                        diagnostics.extend(unquoted_escapes(&node, source, &lines));
                    } else {
                        // Elasticsearch reads `\not` as `not`.
                        let start = bounds(node.text_range()).0;
                        let value = text(node.text_range(), source);
                        diagnostics.extend(elasticsearch::unquoted_surrogate(value, start, &lines));
                    }
                    diagnostics.extend(question_mark(&node, source, &lines, reader));
                }
                K::NestedQuery => diagnostics.extend(exclusive_range(&node, source, &lines)),
                K::RangeExpression => diagnostics.extend(range_type(&node, source, &lines)),
                K::ValueExpression if !recovered(&node) => {
                    diagnostics.extend(free_text(&node, source, &lines, reader));
                }
                _ => {}
            },
            NodeOrToken::Token(token) => match token.kind() {
                K::OrKw | K::AndKw | K::NotKw if reader.is_kibana() => {
                    diagnostics.extend(keyword_spacing(&token, source, &lines));
                }
                K::QuotedString => {
                    let refused = (!reader.is_kibana())
                        .then(|| {
                            elasticsearch::quoted_string(&token, parse.errors.is_empty(), &lines)
                        })
                        .flatten();
                    match refused {
                        Some((d, runs_on)) => {
                            // A string that runs on to a later quote breaks what follows it:
                            // the parser's error there is this one.
                            if runs_on {
                                let at = (d.range.start.line, d.range.start.character);
                                diagnostics.retain(|e| {
                                    e.code != codes::KUERY_PARSE_ERROR
                                        || (e.range.start.line, e.range.start.character) < at
                                });
                            }
                            diagnostics.push(d);
                        }
                        None => diagnostics.extend(quoted_string(&token, &lines, reader)),
                    }
                }
                _ => {}
            },
        }
    }
    if !reader.is_kibana() && parse.errors.is_empty() {
        diagnostics.extend(elasticsearch::mixed_operators(
            &walked.chains,
            source,
            &lines,
        ));
    }
    let lucene_only = !parse.errors.is_empty() && lucene_parses(source);
    if let Some(d) = looks_like_lucene(lucene_only, source, &lines, &lucene_signals, reader) {
        diagnostics.push(d);
    }
    let tokens = tokens_in(spec, &lines, &walked.spans).unwrap_or_default();
    AnalyzeResult {
        diagnostics,
        tokens,
    }
}

/// The first syntax error, in words: what is missing or which rule was
/// broken. (Kibana's own text, `Expected AND, OR, or end of input but ":"
/// found.`, comes from its PEG parser's furthest failure.)
fn parse_error(
    root: &SyntaxNode,
    parse: &opentide_parse::Parse,
    source: &str,
    lines: &LineIndex<'_>,
    error_nodes: &[SyntaxNode],
) -> Option<Diagnostic> {
    let err = parse.errors.first()?;
    // The gap starts at a token's bound.
    let at = usize::from(err.gap.start());
    let before = cut(source, 0, at).trim_end();
    let (message, span) = match err.message.as_str() {
        parser::MISSING_PAREN => ("KQL syntax error: a `(` is never closed".into(), point(at)),
        parser::MISSING_BRACE => (
            "KQL syntax error: a nested query `field:{` is never closed".into(),
            point(at),
        ),
        // Nothing names what is missing (`)` at the start): the token there
        // is the error.
        parser::MISSING_VALUE
            if missing_after(before).ends_with("too early")
                && usize::from(err.gap.end()) < source.trim_end().len() =>
        {
            let next = root
                .token_at_offset(err.gap.end())
                .right_biased()
                .map_or(point(usize::from(err.gap.end())), |t| {
                    node_span(t.text_range())
                });
            (unexpected_message(source, next, err.expected), next)
        }
        parser::MISSING_VALUE => (missing_after(before), point(at)),
        other => {
            // An error node starts where the gap ends.
            let node = error_nodes
                .iter()
                .find(|n| n.text_range().start() >= err.gap.end());
            let span = node.map_or(point(usize::from(err.gap.end())), |n| {
                node_span(n.text_range())
            });
            let message = if other == parser::UNEXPECTED {
                unexpected_message(source, span, err.expected)
            } else {
                format!("KQL syntax error: {other}")
            };
            // An unclosed quote: from the quote to the end of the query.
            match unclosed_quote(source) {
                Some(at) if message.ends_with("quoted string is never closed") => {
                    (message, ByteSpan::new(at, source.len()))
                }
                _ => (message, span),
            }
        }
    };
    // At the end of the query: an empty span after its last token, not one
    // over the blanks that follow it.
    let span = if span.start >= source.trim_end().len() {
        ByteSpan::new(span.start, span.start)
    } else {
        span
    };
    Some(Diagnostic::error(
        codes::KUERY_PARSE_ERROR,
        message,
        range(lines, span),
    ))
}

/// Text that does not fit where it stands.
/// The expected set says what would fit there (Kibana's own message names
/// it too: `Expected AND, OR, or end of input but ":" found.`).
fn unexpected_message(source: &str, span: ByteSpan, expected: TokenSet) -> String {
    // The span starts at a token's bound.
    let before = cut(source, 0, span.start).trim_end();
    // An unclosed quote anywhere breaks the query; recovery reads past the
    // first error, and the quote is what to fix (tree-sitter's error ran to
    // the end of the text and said so).
    if unclosed_quote(source).is_some() {
        return "KQL syntax error: a quoted string is never closed".into();
    }
    let t = source.get(span.start..span.end).unwrap_or("");
    // `a:1 b:2`: KQL has no implicit `and`, so `1 b` is one value and the
    // second `:` is out of place.
    if let Some((value, op)) = implicit_and(source, span.start, span.end) {
        return format!(
            "KQL syntax error: KQL has no implicit `and`; `{value}` is read as one value, so the `{op}` after it is unexpected. Join the clauses with `and`"
        );
    }
    if t.trim().is_empty() || span.start >= source.trim_end().len() {
        return missing_after(before);
    }
    let expected = opentide_parse::describe_expected(expected, |k| K::from_raw(k).describe())
        .map_or_else(String::new, |names| format!("; expected {names}"));
    match t.split_whitespace().next() {
        Some(word) => format!("KQL syntax error near `{word}`{expected}"),
        None => "KQL syntax error".into(),
    }
}

/// `kuery_range_type` (hint): a range on a field ECS maps as a string type
/// compares text, not numbers (`"10" < "9"`). Fields outside ECS, or with a
/// numeric, date, or ip type, are left alone: the list is never closed.
fn range_type(node: &SyntaxNode, source: &str, lines: &LineIndex<'_>) -> Option<Diagnostic> {
    let field = child(node, K::Field)?;
    let (name, _) = crate::ecs::field_text(&field, source)?;
    let name = &*name;
    let ecs = opentide_ecs::field(name)?;
    if ecs.class() != opentide_ecs::TypeClass::Text {
        return None;
    }
    let mut d = Diagnostic::warning(
        codes::KUERY_RANGE_TYPE,
        format!(
            "ECS {} maps `{name}` as `{}`: a range compares it as text, so \"10\" sorts before \"9\"",
            opentide_ecs::version(),
            ecs.type_name
        ),
        range(lines, node_span(node.text_range())),
    );
    d.severity = opentide_core::Severity::Hint;
    Some(d)
}

/// Kibana's `UnquotedCharacter` stops at `!Keyword`, and `Keyword` includes
/// `'not'i Space` with no space required before it. `cannot run` therefore
/// ends the value at `can`, and the query fails. Kibana 9.6 reads the `not`
/// as text there (elastic/kibana#297585), so the check runs only for an
/// older or unknown Kibana ([`Kibana`], #3124); the grammar it follows is
/// `grammar.peggy` at elastic/kibana@1623175defbc.
#[expect(
    clippy::expect_used,
    reason = "a regex literal: an invalid pattern fails every test that reaches it"
)]
fn embedded_not(node: &SyntaxNode, source: &str, lines: &LineIndex<'_>) -> Option<Diagnostic> {
    static NOT_SPACE: OnceLock<Regex> = OnceLock::new();
    let re = NOT_SPACE.get_or_init(|| Regex::new(r"(?i)not[ \t\r\n\u{00A0}]").expect("regex"));
    let (start, mut end) = bounds(node.text_range());
    // The literal plus the whitespace Kibana reads after it, when more follows.
    // Kibana parses the text as given; a trailing `not ` fails too.
    let rest = source.get(end..).unwrap_or("");
    let ws = rest.len()
        - rest
            .trim_start_matches([' ', '\t', '\r', '\n', '\u{00A0}'])
            .len();
    if ws > 0 {
        end += rest.chars().next().map_or(0, char::len_utf8);
    }
    let window = source.get(start..end)?;
    // A `not` a backslash escapes is text; one after an escaped backslash
    // (`a\\not`) is not escaped (#3135).
    let m = re.find_iter(window).find(|m| !escaped(window, m.start()))?;
    let at = start + m.start();
    // `not` is ASCII (the regex's three letters), so `at..at + 3` is on char
    // boundaries.
    let word = source.get(at..at + 3)?;
    let (letter, code) = escaped_letter(word)?;
    let fix = format!("{code}{}", word.get(1..)?);
    Some(
        Diagnostic::error(
            codes::KUERY_PARSE_ERROR,
            format!(
                "Kibana before 9.6 ends an unquoted value at `not ` and rejects the query; write its `{letter}` as `{code}`, which reads as the same value"
            ),
            range(lines, ByteSpan::new(at, at + 3)),
        )
        .with_suggestion(fix),
    )
}

/// The first letter of `word` (`not`, `nOT`, any case) and that letter as a
/// Unicode escape: `n` and `\u006E`, or `N` and `\u004E`. Kibana decodes
/// the escape before it looks for a keyword or a `\n`
/// (`UnquotedCharacter`'s `EscapedUnicodeSequence` comes before `!Keyword`),
/// so `\u006Eot` is the same text, unquoted: still a `match`, a wildcard
/// still a wildcard. Quoting it would make the search a `match_phrase` and
/// a `*` literal (#2925). One function, so a message and its fix name the
/// same escape (#3179).
fn escaped_letter(word: &str) -> Option<(char, &'static str)> {
    match word.chars().next()? {
        'n' => Some(('n', "\\u006E")),
        'N' => Some(('N', "\\u004E")),
        _ => None,
    }
}

/// A kind of Lucene syntax KQL reads as text: what `looks_like_lucene` counts.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LuceneSign {
    Range,
    Exists,
    Prefix,
    AndOr,
    Regex,
    FuzzyOrBoost,
}

impl LuceneSign {
    /// How the `looks_like_lucene` warning names it.
    fn named(self) -> &'static str {
        match self {
            Self::Range => "ranges",
            Self::Exists => "`_exists_`",
            Self::Prefix => "`+`/`-` prefixes",
            Self::AndOr => "`&&`/`||`",
            Self::Regex => "a regular expression",
            Self::FuzzyOrBoost => "fuzzy or boost suffixes",
        }
    }
}

/// Lucene syntax KQL parses as literal text, so the rule silently matches
/// something else, and the kind of it found. Ranges, `_exists_`, and prefix
/// operators are warnings; regex and fuzzy/boost shapes are hints, because
/// paths and 8.3 names look alike.
fn lucene_syntax(
    node: &SyntaxNode,
    source: &str,
    lines: &LineIndex<'_>,
) -> Option<(Diagnostic, LuceneSign)> {
    let literal = text(node.text_range(), source);
    let in_field = node.parent().is_some_and(|p| p.kind() == K::Field);
    let span = node_span(node.text_range());
    let diagnostic = |severity: Severity, sign: LuceneSign, message: &str| {
        let mut d = Diagnostic::warning(codes::KUERY_LUCENE_SYNTAX, message, range(lines, span));
        d.severity = severity;
        Some((d, sign))
    };
    let trimmed = literal.trim();
    if in_field {
        if literal == "_exists_" {
            diagnostic(
                Severity::Warning,
                LuceneSign::Exists,
                "`_exists_:field` is Lucene; in KQL write `field:*`",
            )
        } else if literal.starts_with(['+', '-', '!']) {
            diagnostic(
                Severity::Warning,
                LuceneSign::Prefix,
                "`+`, `-`, and `!` prefixes are Lucene; KQL reads them as part of the field name. Use `not field:value`",
            )
        } else {
            None
        }
    } else if (trimmed.starts_with('[') || trimmed.starts_with('{')) && has_range_word(trimmed) {
        diagnostic(
            Severity::Warning,
            LuceneSign::Range,
            "`[a TO b]` is a Lucene range; KQL searches it as text. Use `field >= a and field <= b`",
        )
    } else if matches!(trimmed, "&&" | "||") {
        diagnostic(
            Severity::Warning,
            LuceneSign::AndOr,
            "`&&` and `||` are Lucene; KQL uses `and` and `or`",
        )
    } else if looks_like_regex(trimmed) {
        diagnostic(
            Severity::Hint,
            LuceneSign::Regex,
            "`/regex/` is Lucene; KQL has no regular expressions and searches it as text",
        )
    } else if fuzzy_or_boost(trimmed) {
        diagnostic(
            Severity::Hint,
            LuceneSign::FuzzyOrBoost,
            "`~` (fuzzy, proximity) and `^` (boost) are Lucene; KQL searches them as text",
        )
    } else {
        None
    }
}

/// Whether `text` has `TO` or `to` between two other words, whatever whitespace
/// divides them.
fn has_range_word(text: &str) -> bool {
    let mut words = text.split_whitespace().skip(1).peekable();
    while let Some(word) = words.next() {
        if matches!(word, "TO" | "to") && words.peek().is_some() {
            return true;
        }
    }
    false
}

/// Kibana's `Or` and `And` need whitespace on both sides and `Not` after it:
/// `not(a:1)` and `a:1 and(b:2)` are syntax errors.
fn keyword_spacing(token: &SyntaxToken, source: &str, lines: &LineIndex<'_>) -> Option<Diagnostic> {
    let (start, end) = bounds(token.text_range());
    let before = cut(source, 0, start).chars().next_back();
    let after = cut(source, end, source.len()).chars().next();
    let needs_before = token.kind() != K::NotKw;
    let missing =
        (needs_before && !before.is_some_and(is_kql_space)) || !after.is_some_and(is_kql_space);
    missing.then(|| {
        let word = token.text();
        let place = if needs_before { "around" } else { "after" };
        Diagnostic::error(
            codes::KUERY_PARSE_ERROR,
            format!("Kibana needs whitespace {place} `{word}`"),
            range(lines, node_span(token.text_range())),
        )
    })
}

/// `field:{1 TO 5}` is a Lucene exclusive range; Kibana reads a nested query.
fn exclusive_range(node: &SyntaxNode, source: &str, lines: &LineIndex<'_>) -> Option<Diagnostic> {
    // The nested query is the node after the field.
    let query = node.children().nth(1)?;
    let body = text(query.text_range(), source);
    (query.kind() == K::ValueExpression && has_range_word(body)).then(|| {
        Diagnostic::warning(
            codes::KUERY_LUCENE_SYNTAX,
            "`{a TO b}` is a Lucene range; Kibana reads `field:{ ... }` as a nested query. Use `field > a and field < b`",
            range(lines, node_span(node.text_range())),
        )
    })
}

/// Whether the character at byte `at` of `text` is escaped: Kibana reads
/// escapes as pairs from the start, so it is when an odd run of backslashes
/// ends just before it (`escaped_at`, proved). The one check that asks
/// (`embedded_not`) asks at the `n` of each `not`, and the runs before those
/// offsets do not overlap, so asking stays linear in the text.
fn escaped(text: &str, at: usize) -> bool {
    escaped_at(text.as_bytes(), at)
}

/// `\not` outside quotes, in any case after the `n` (`\nOT`, `\nOt`,
/// `\noT`, #3179): Kibana reads `\n` first, a newline, then the rest. The
/// fix writes the `n` as `\u006E`, which reads as `n`, so the value is the
/// text the author wrote (`\u006Eot` is `not`); a `\` that is the second
/// half of an escaped backslash (`\\not`) starts nothing (#3135).
fn unquoted_escapes(node: &SyntaxNode, source: &str, lines: &LineIndex<'_>) -> Vec<Diagnostic> {
    let (start, _) = bounds(node.text_range());
    let value = text(node.text_range(), source);
    // `newline_escapes` (proved): each `i` starts an escape `\n` that two
    // ASCII letters `ot` (any case) follow, so `i..i + 4` is inside the value
    // and on char boundaries.
    newline_escapes(value)
        .into_iter()
        .filter_map(|i| {
            let rest = value.get(i + 2..i + 4)?;
            let at = start + i;
            let (_, code) = escaped_letter("n")?;
            Some(
                Diagnostic::warning(
                    codes::KUERY_ESCAPE,
                    format!(
                        "Kibana reads `\\n{rest}` as a newline followed by `{rest}`; write `{code}{rest}`, which reads as `n{rest}`"
                    ),
                    range(lines, ByteSpan::new(at, at + 4)),
                )
                .with_suggestion(format!("{code}{rest}")),
            )
        })
        .collect()
}

/// Inside quotes Kibana turns `\t`, `\r`, and `\n` into control characters
/// (`"C:\temp"` searches a TAB), and `*` is a literal asterisk.
fn quoted_string(token: &SyntaxToken, lines: &LineIndex<'_>, reader: Reader) -> Vec<Diagnostic> {
    let t = token.text();
    let (start, _) = bounds(token.text_range());
    let mut out = Vec::new();
    // The body after the opening `"` (ASCII, so byte 1 is a char boundary).
    // `control_escape` (proved): the first `\` that starts an escape `\t`,
    // `\r` or `\n` with a letter or digit after it, and that escape's letter;
    // `i..i + 2` is the escape, inside the body and on char boundaries.
    if let Some((i, letter)) = control_escape(t.get(1..).unwrap_or("")) {
        let at = start + 1 + i;
        let next = char::from(letter);
        out.push(
            Diagnostic::warning(
                codes::KUERY_ESCAPE,
                format!(
                    "{} turns `\\{next}` inside quotes into a control character; write `\\\\{next}` for a backslash",
                    reader.name()
                ),
                range(lines, ByteSpan::new(at, at + 2)),
            )
            .with_suggestion(format!("\\\\{next}")),
        );
    }
    let inner = crate::ecs::quote_body(t);
    if inner.contains('*') && inner != "*" {
        let mut d = Diagnostic::warning(
            codes::KUERY_QUOTED_WILDCARD,
            "`*` inside quotes is a literal asterisk in KQL, not a wildcard; drop the quotes and escape spaces to match a pattern",
            range(lines, node_span(token.text_range())),
        );
        d.severity = opentide_core::Severity::Hint;
        out.push(d);
    }
    out
}

/// `?` is not a wildcard in KQL: `jo?n` searches the text `jo?n`.
fn question_mark(
    node: &SyntaxNode,
    source: &str,
    lines: &LineIndex<'_>,
    reader: Reader,
) -> Option<Diagnostic> {
    let t = text(node.text_range(), source);
    // Elasticsearch runs a keyword value with a `*` as a `wildcard` query, where `?` is one too.
    if !reader.is_kibana() && t.contains('*') {
        return None;
    }
    let i = t.find('?')?;
    // A URL query string (`/path?x=1`, `/api/secrets?limit*`) is a real
    // question mark: a path before it and none after it.
    let (path, query) = t.split_at(i);
    if t.contains('=') || t.contains("://") || (path.contains('/') && !query.contains('/')) {
        return None;
    }
    let at = bounds(node.text_range()).0 + i;
    let mut d = Diagnostic::warning(
        codes::KUERY_QUESTION_MARK,
        "`?` is a literal character in KQL, not a single-character wildcard; use `*` to match any characters",
        range(lines, ByteSpan::new(at, at + 1)),
    );
    d.severity = Severity::Hint;
    Some(d)
}

/// A value with no field. Kibana searches it in every field
/// (`index.query.default_field`), and after `f:a and` it is easy to read
/// `b` as part of `f`.
fn free_text(
    node: &SyntaxNode,
    source: &str,
    lines: &LineIndex<'_>,
    reader: Reader,
) -> Option<Diagnostic> {
    let who = reader.name();
    let value = text(node.text_range(), source);
    if value.trim() == "*" {
        return None;
    }
    // Inside a nested query the field context is the nested field.
    if node.ancestors().any(|n| n.kind() == K::NestedQuery) {
        return None;
    }
    // A chain is one flat node; the binary grammar's `left` of the second
    // operand is the first one, and of any later operand a whole chain.
    let parent = node.parent();
    let sibling_field = parent.as_ref().and_then(|parent| {
        if !matches!(parent.kind(), K::AndQuery | K::OrQuery) {
            return None;
        }
        let mut operands = parent.children();
        let left = operands.next()?;
        (operands.next().as_ref() == Some(node) && left.kind() == K::FieldValueExpression)
            .then_some(left)
    });
    let message = match (sibling_field, parent) {
        (Some(left), Some(parent)) => {
            let field = child(&left, K::Field).map_or("", |f| text(f.text_range(), source));
            let op = parent
                .children_with_tokens()
                .find(|e| matches!(e.kind(), K::AndKw | K::OrKw))
                .map_or_else(
                    || "and".into(),
                    |o| text(o.text_range(), source).to_ascii_lowercase(),
                );
            let first = field_value(&left).map_or("", |v| text(v.text_range(), source));
            format!(
                "`{value}` has no field, so {who} searches it in every field, not in `{field}`; to search `{field}` write `{field}:({first} {op} {value})`"
            )
        }
        _ => format!(
            "`{value}` has no field, so {who} searches it in every field (`index.query.default_field`); name the field (`field:{value}`)"
        ),
    };
    let mut d = Diagnostic::warning(
        codes::KUERY_FREE_TEXT,
        message,
        range(lines, node_span(node.text_range())),
    );
    d.severity = Severity::Hint;
    Some(d)
}

/// KQL text that reads like Lucene. One sign can be a coincidence; two
/// different kinds of Lucene syntax are a rule written for `language: lucene`.
fn looks_like_lucene(
    lucene_only: bool,
    source: &str,
    lines: &LineIndex<'_>,
    found: &[LuceneSign],
    reader: Reader,
) -> Option<Diagnostic> {
    let mut signals: Vec<&str> = Vec::new();
    let mut seen: Vec<LuceneSign> = Vec::new();
    for &sign in found {
        if !seen.contains(&sign) {
            seen.push(sign);
            signals.push(sign.named());
        }
    }
    // Kibana rejects the text, and the Lucene grammar accepts it.
    if lucene_only {
        signals.push("text only Lucene parses");
    }
    (signals.len() >= 2).then(|| {
        Diagnostic::warning(
            codes::KUERY_LOOKS_LIKE_LUCENE,
            format!(
                "this query reads like Lucene ({}); {}",
                signals.join(", "),
                if reader.is_kibana() {
                    "if it is an Elastic rule, set `language: lucene`"
                } else {
                    "`QSTR()` takes a Lucene query"
                }
            ),
            range(lines, ByteSpan::new(0, source.len())),
        )
    })
}

fn is_kql_space(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n' | '\u{00A0}')
}

/// A value with whitespace in it followed by `:`, `<`, or `>` near the
/// error: two clauses with no `and` between them.
fn implicit_and(source: &str, start: usize, end: usize) -> Option<(String, char)> {
    // Back up to the start of the clause the error is in.
    // `start` is a token's or an error's bound.
    let from = cut(source, 0, start)
        .rfind(['(', ')', ':', '<', '>', '"', '{', '}'])
        .map_or(0, |i| i + 1);
    let to = (end + 1).min(source.len());
    let region = source.get(from..to)?;
    let mut segment = String::new();
    let mut in_quotes = false;
    for c in region.chars() {
        match c {
            '"' => {
                in_quotes = !in_quotes;
                segment.clear();
            }
            _ if in_quotes => {}
            ':' | '<' | '>' => {
                let value = segment.trim();
                if value.contains(char::is_whitespace) {
                    return Some((value.to_string(), c));
                }
                segment.clear();
            }
            '(' | ')' | '=' => segment.clear(),
            // A brace is no part of a value (one of Kibana's special characters):
            // the error is the brace, not two clauses with no `and` (#3604).
            '{' | '}' => return None,
            _ => segment.push(c),
        }
    }
    None
}

/// What the query lacks when it ends after `before`.
fn missing_after(before: &str) -> String {
    // The last word, without the brackets glued before it (`(b:` names `b:`).
    let last = before
        .rsplit(|c: char| is_kql_space(c) || matches!(c, '(' | '{'))
        .next()
        .unwrap_or("");
    let lower = last.to_ascii_lowercase();
    if last.ends_with([':', '<', '>', '=']) {
        format!("KQL syntax error: a value is missing after `{last}`")
    } else if matches!(lower.as_str(), "or" | "and" | "not") {
        format!("KQL syntax error: a query is missing after `{last}`")
    } else {
        "KQL syntax error: the query ends too early".into()
    }
}

/// Byte offset of the first opening `"` the lexer leaves unclosed: read from
/// its lexemes (`lexer::unclosed_quote`), so it cannot disagree with them.
fn unclosed_quote(source: &str) -> Option<usize> {
    crate::lexer::unclosed_quote(source)
}

/// `/…/` with a regex metacharacter. A plain path such as
/// `/var/lib/tool/` is not one.
pub(crate) fn looks_like_regex(word: &str) -> bool {
    word.strip_prefix('/')
        .and_then(|rest| rest.strip_suffix('/'))
        .is_some_and(|inner| inner.contains(['^', '$', '+', '?', '|', '[', ']', '\\']))
}

fn fuzzy_or_boost(word: &str) -> bool {
    // `PROGRA~1` and paths are 8.3 short names, not fuzzy terms.
    if word.contains(['\\', '.', '/']) {
        return false;
    }
    if let Some((head, _)) = word.split_once('~')
        && head.len() <= 6
        && head
            .chars()
            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit())
    {
        return false;
    }
    let tail = |sep: char| {
        word.rsplit_once(sep).is_some_and(|(head, n)| {
            !head.is_empty()
                && !head.ends_with('\\')
                && (n.is_empty() || n.chars().all(|c| c.is_ascii_digit() || c == '.'))
        })
    };
    tail('~') || tail('^')
}

/// The first child node of `kind`.
fn child(node: &SyntaxNode, kind: K) -> Option<SyntaxNode> {
    node.children().find(|c| c.kind() == kind)
}

/// The value of a `field:value` node: a list node, or a literal (a node or
/// a quoted-string token), the first element after the `:`.
pub(crate) fn field_value(node: &SyntaxNode) -> Option<SyntaxElement> {
    node.children_with_tokens()
        .skip_while(|e| e.kind() != K::Colon)
        .skip(1)
        .find(|e| e.kind() != K::Whitespace)
}

fn bounds(r: TextRange) -> (usize, usize) {
    (usize::from(r.start()), usize::from(r.end()))
}

/// A range, never empty so editors can show it.
pub(crate) fn node_span(r: TextRange) -> ByteSpan {
    let (start, end) = bounds(r);
    ByteSpan::new(start, end.max(start + 1))
}

fn point(at: usize) -> ByteSpan {
    ByteSpan::new(at, at + 1)
}

/// The LSP range of `span`: a binary search in the line index, so a query
/// with thousands of diagnostics stays linear.
pub(crate) fn range(lines: &LineIndex<'_>, span: ByteSpan) -> Range {
    lines.range(span)
}

pub(crate) fn text(r: TextRange, source: &str) -> &str {
    source.get(std::ops::Range::<usize>::from(r)).unwrap_or("")
}

/// Whether byte `at` of `b` is escaped: Kibana reads escapes as pairs from
/// the start, so it is when an odd run of backslashes ends just before it
/// (`opentide_spec::backslashes_before`).
///
/// Proved: exactly `backslashes_before(b, at)` odd, for every `b` and `at`
/// (an `at` past the end is never escaped), and no index is out of bounds.
#[verus_spec(r => ensures r == (at <= b@.len() && backslashes_before(b@, at as int) % 2 == 1))]
pub(crate) fn escaped_at(b: &[u8], at: usize) -> bool {
    if at > b.len() {
        return false;
    }
    let mut i = at;
    let mut odd = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= at <= b@.len(),
            backslashes_before(b@, at as int) == backslashes_before(b@, i as int) + (at - i),
            odd == ((at - i) % 2 == 1),
        decreases i,
    ))]
    while i > 0 && b[i - 1] == b'\\' {
        i -= 1;
        odd = !odd;
    }
    odd
}

/// `u8::is_ascii_alphanumeric`, which Verus has no specification of.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus reads comparisons, not Range::contains"
)]
#[verus_spec(r => ensures r == ascii_alnum(c))]
fn is_alnum(c: u8) -> bool {
    (b'0' <= c && c <= b'9') || (b'A' <= c && c <= b'Z') || (b'a' <= c && c <= b'z')
}

/// The first control escape of a quoted string's body (the text after the
/// opening `"`), with its letter: `Some((i, c))` for the first `i` that
/// `control_escape_at` holds of, `c` the byte after its `\`; `None` when it
/// holds of none.
///
/// Proved (#2926): the warning's span `i..i + 2` is the `\` and its letter,
/// inside the body, both ends char boundaries, and the `\` starts an escape
/// (the second half of `\\` starts none); no index is out of bounds.
#[verus_spec(r =>
    ensures
        r matches Some((i, c)) ==> {
            &&& control_escape_at(body.spec_bytes(), i as int)
            &&& c == body.spec_bytes()[i + 1]
            &&& vstd::utf8::is_char_boundary(body.spec_bytes(), i as int)
            &&& vstd::utf8::is_char_boundary(body.spec_bytes(), i + 2)
            &&& forall|j: int| 0 <= j < i ==> !control_escape_at(body.spec_bytes(), j)
        },
        r is None ==> forall|j: int| !control_escape_at(body.spec_bytes(), j),
)]
pub(crate) fn control_escape(body: &str) -> Option<(usize, u8)> {
    let b = body.as_bytes();
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(body@);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b@ == body.spec_bytes(),
            vstd::utf8::valid_utf8(b@),
            i <= b@.len(),
            backslashes_before(b@, i as int) % 2 == 0,
            forall|j: int| 0 <= j < i ==> !control_escape_at(b@, j),
        decreases b@.len() - i,
    ))]
    while i < b.len() && b.len() - i >= 2 {
        if b[i] == b'\\' {
            let next = b[i + 1];
            if (next == b't' || next == b'r' || next == b'n')
                && b.len() - i > 2
                && is_alnum(b[i + 2])
            {
                proof! {
                    opentide_spec::lemma_ascii_char(b@, i as int);
                    opentide_spec::lemma_ascii_char(b@, i + 2);
                }
                return Some((i, next));
            }
            proof! {
                // The byte after the `\` is escaped; the one after the pair
                // ends a run of two more backslashes, or none.
                assert(backslashes_before(b@, i + 1) == backslashes_before(b@, i as int) + 1);
                assert(!control_escape_at(b@, i + 1));
                assert(backslashes_before(b@, i + 2) % 2 == 0);
            }
            i += 2;
        } else {
            proof! {
                assert(backslashes_before(b@, i + 1) == 0);
            }
            i += 1;
        }
    }
    None
}

/// Every `\n` warning of an unquoted value: the bytes `i` that
/// `newline_ot_at` holds of, in order, each once.
///
/// Proved (#2926): each warning's span `i..i + 4` is the escape `\n` and
/// the `ot` after it, inside the value, both ends char boundaries, and the
/// `\` starts an escape (`\\nOT` raises none, #3135); every such `i` is
/// there. One pass, reading each byte once; no index is out of bounds.
#[expect(
    clippy::needless_else,
    reason = "the proof block in the empty branch is the proof of that branch"
)]
#[verus_spec(r =>
    ensures
        forall|k: int|
            0 <= k < r@.len() ==> {
                &&& newline_ot_at(value.spec_bytes(), #[trigger] r@[k] as int)
                &&& vstd::utf8::is_char_boundary(value.spec_bytes(), r@[k] as int)
                &&& vstd::utf8::is_char_boundary(value.spec_bytes(), r@[k] + 4)
            },
        forall|k: int, l: int| 0 <= k < l < r@.len() ==> r@[k] < r@[l],
        forall|j: int| newline_ot_at(value.spec_bytes(), j) ==> r@.contains(j as usize),
)]
pub(crate) fn newline_escapes(value: &str) -> Vec<usize> {
    let b = value.as_bytes();
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(value@);
    }
    let mut r: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    // Whether byte `i` is escaped: an odd run of backslashes before it.
    let mut odd = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b@ == value.spec_bytes(),
            vstd::utf8::valid_utf8(b@),
            i <= b@.len(),
            odd == (backslashes_before(b@, i as int) % 2 == 1),
            forall|k: int|
                0 <= k < r@.len() ==> {
                    &&& newline_ot_at(b@, #[trigger] r@[k] as int)
                    &&& r@[k] < i
                    &&& vstd::utf8::is_char_boundary(b@, r@[k] as int)
                    &&& vstd::utf8::is_char_boundary(b@, r@[k] + 4)
                },
            forall|k: int, l: int| 0 <= k < l < r@.len() ==> r@[k] < r@[l],
            forall|j: int| 0 <= j < i && newline_ot_at(b@, j) ==> r@.contains(j as usize),
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        let slash = b[i] == b'\\';
        if slash
            && !odd
            && b.len() - i >= 4
            && b[i + 1] == b'n'
            && (b[i + 2] == b'o' || b[i + 2] == b'O')
            && (b[i + 3] == b't' || b[i + 3] == b'T')
        {
            proof! {
                opentide_spec::lemma_ascii_char(b@, i as int);
                opentide_spec::lemma_ascii_char(b@, i + 3);
            }
            proof_decl! { let ghost prev = r@; }
            r.push(i);
            proof! {
                assert forall|j: int| 0 <= j <= i && newline_ot_at(b@, j) implies r@.contains(
                    j as usize,
                ) by {
                    if j < i {
                        let k = choose|k: int| 0 <= k < prev.len() && prev[k] == j as usize;
                        assert(r@[k] == prev[k]);
                    } else {
                        assert(r@[prev.len() as int] == i);
                    }
                }
            }
        } else {
            proof! {
                assert(!newline_ot_at(b@, i as int));
            }
        }
        proof! {
            assert(slash ==> backslashes_before(b@, i + 1) == backslashes_before(b@, i as int) + 1);
            assert(!slash ==> backslashes_before(b@, i + 1) == 0);
        }
        odd = slash && !odd;
        i += 1;
    }
    r
}

/// The characters no token takes, as spans in document order: sorted and
/// disjoint (a type invariant), so their starts and their ends both rise
/// and one binary search finds each.
#[verus_verify]
pub(crate) struct ErrorSpans {
    spans: Vec<(u32, u32)>,
}

#[verus_verify]
impl ErrorSpans {
    /// The spans of `spans` up to the first that does not follow the one
    /// before it (empty, or starting before its end): the characters no
    /// token takes, in document order, always all follow.
    #[verus_spec(r =>
        ensures
            r@.len() <= spans@.len(),
            r@ == spans@.take(r@.len() as int),
            r@.len() < spans@.len() ==> {
                let k = r@.len() as int;
                spans@[k].0 > spans@[k].1 || (k > 0 && spans@[k - 1].1 > spans@[k].0)
            },
    )]
    pub(crate) fn new(spans: Vec<(u32, u32)>) -> Self {
        let mut spans = spans;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= spans@.len(),
                forall|i: int| 0 <= i < k ==> #[trigger] spans@[i].0 <= spans@[i].1,
                forall|i: int| 0 < i < k ==> spans@[i - 1].1 <= #[trigger] spans@[i].0,
            decreases spans@.len() - k,
        ))]
        while k < spans.len()
            && spans[k].0 <= spans[k].1
            && (k == 0 || spans[k - 1].1 <= spans[k].0)
        {
            k += 1;
        }
        proof_decl! { let ghost whole = spans@; }
        spans.truncate(k);
        proof! {
            assert(spans@ =~= whole.take(k as int));
            opentide_spec::lemma_sorted_disjoint_from_neighbours(nat_spans(spans@));
        }
        Self { spans }
    }

    /// The first span whose start (`by_end` false) or end is not below `at`.
    #[verus_spec(r =>
        ensures
            r <= self@.len(),
            forall|k: int|
                0 <= k < r ==> #[trigger] key(self@[k], by_end) < at,
            forall|k: int|
                r <= k < self@.len() ==> #[trigger] key(self@[k], by_end) >= at,
    )]
    fn lower_bound(&self, at: u32, by_end: bool) -> usize {
        proof! {
            use_type_invariant(self);
            lemma_rising(self.spans@);
        }
        let mut lo = 0;
        let mut hi = self.spans.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                lo <= hi <= self@.len(),
                self@ == self.spans@,
                forall|i: int, j: int|
                    0 <= i < j < self@.len() ==> #[trigger] self@[i].0 <= #[trigger] self@[j].0
                        && self@[i].1 <= self@[j].1,
                forall|k: int|
                    0 <= k < lo ==> #[trigger] key(self@[k], by_end) < at,
                forall|k: int|
                    hi <= k < self@.len() ==> #[trigger] key(self@[k], by_end) >= at,
            decreases hi - lo,
        ))]
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let probe = if by_end {
                self.spans[mid].1
            } else {
                self.spans[mid].0
            };
            proof! {
                assert(probe == key(self@[mid as int], by_end));
                assert forall|k: int| 0 <= k <= mid implies (#[trigger] key(self@[k], by_end)
                    <= probe) by {
                    if k < mid {
                        assert(self@[k].0 <= self@[mid as int].0);
                    }
                }
                assert forall|k: int| mid <= k < self@.len() implies (#[trigger] key(
                    self@[k],
                    by_end,
                ) >= probe) by {
                    if k > mid {
                        assert(self@[mid as int].0 <= self@[k].0);
                    }
                }
            }
            if probe < at {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }

    /// Whether a span starts at `at`.
    ///
    /// Proved (#2638): exactly when one does, by a binary search the
    /// invariant makes sound.
    #[verus_spec(r =>
        ensures
            r == exists|k: int| 0 <= k < self@.len() && #[trigger] self@[k].0 == at,
    )]
    pub(crate) fn starts_at(&self, at: u32) -> bool {
        let i = self.lower_bound(at, false);
        proof! {
            use_type_invariant(self);
            lemma_rising(self.spans@);
            if i < self@.len() && self@[i as int].0 == at {
                assert(self@[i as int].0 == at);
            }
            if exists|k: int| 0 <= k < self@.len() && #[trigger] self@[k].0 == at {
                let k = choose|k: int| 0 <= k < self@.len() && #[trigger] self@[k].0 == at;
                assert(key(self@[k], false) == at);
                if k > i {
                    assert(self@[i as int].0 <= self@[k].0);
                }
            }
            if i < self@.len() {
                assert(key(self@[i as int], false) == self@[i as int].0);
                assert(self@[i as int] == self.spans@[i as int]);
            }
        }
        i < self.spans.len() && self.spans[i].0 == at
    }

    /// Whether a span ends at `at`.
    ///
    /// Proved (#2638): exactly when one does.
    #[verus_spec(r =>
        ensures
            r == exists|k: int| 0 <= k < self@.len() && #[trigger] self@[k].1 == at,
    )]
    pub(crate) fn ends_at(&self, at: u32) -> bool {
        let i = self.lower_bound(at, true);
        proof! {
            use_type_invariant(self);
            lemma_rising(self.spans@);
            if i < self@.len() && self@[i as int].1 == at {
                assert(self@[i as int].1 == at);
            }
            if exists|k: int| 0 <= k < self@.len() && #[trigger] self@[k].1 == at {
                let k = choose|k: int| 0 <= k < self@.len() && #[trigger] self@[k].1 == at;
                assert(key(self@[k], true) == at);
                if k > i {
                    assert(self@[i as int].0 <= self@[k].0);
                    assert(self@[i as int].1 <= self@[k].1);
                }
            }
            if i < self@.len() {
                assert(key(self@[i as int], true) == self@[i as int].1);
                assert(self@[i as int] == self.spans@[i as int]);
            }
        }
        i < self.spans.len() && self.spans[i].1 == at
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// What `quoted_string` warns about at byte `i` of a quoted string's body:
/// an escape `\t`, `\r` or `\n`, which Kibana turns into a control
/// character, with a letter or digit right after it (`"C:\temp"`).
pub(crate) open spec fn control_escape_at(b: Seq<u8>, i: int) -> bool {
    &&& starts_escape(b, i)
    &&& i + 2 < b.len()
    &&& (b[i + 1] == 0x74u8 || b[i + 1] == 0x72u8 || b[i + 1] == 0x6eu8)
    &&& ascii_alnum(b[i + 2])
}

/// What the `\n` warning (`unquoted_escapes`) names at byte `i` of an
/// unquoted value: an escape `\n` with `ot` after it, in any case
/// (`\nOT`, `\noT`, #3179).
pub(crate) open spec fn newline_ot_at(b: Seq<u8>, i: int) -> bool {
    &&& starts_escape(b, i)
    &&& i + 4 <= b.len()
    &&& b[i + 1] == 0x6eu8
    &&& (b[i + 2] == 0x6fu8 || b[i + 2] == 0x4fu8)
    &&& (b[i + 3] == 0x74u8 || b[i + 3] == 0x54u8)
}

/// The two Unicode escapes the `not` fixes write read back as the letters
/// they stand for: `\u006E` is `n` and `\u004E` is `N` under `ecs`'s proved
/// unquoted decoder (`unq_value`), so `\u006Eot` is `not` and `\u004EOT` is
/// `NOT`, and neither reads a wildcard (#2926). The `\\t`, `\\r` and `\\n`
/// fix `quoted_string` writes reads back inside quotes (`quoted_value_from`)
/// as a backslash and the letter: what the author wrote.
pub(crate) proof fn lemma_letter_escapes()
    ensures
        crate::ecs::unq_value(seq![92u8, 117u8, 48u8, 48u8, 54u8, 69u8], 0, 0) == seq![110u8],
        crate::ecs::unq_value(seq![92u8, 117u8, 48u8, 48u8, 52u8, 69u8], 0, 0) == seq![78u8],
        !crate::ecs::unq_wild(seq![92u8, 117u8, 48u8, 48u8, 54u8, 69u8], 0, 0),
        !crate::ecs::unq_wild(seq![92u8, 117u8, 48u8, 48u8, 52u8, 69u8], 0, 0),
        crate::ecs::quoted_value_from(seq![92u8, 92u8, 116u8], 0) == seq![92u8, 116u8],
        crate::ecs::quoted_value_from(seq![92u8, 92u8, 114u8], 0) == seq![92u8, 114u8],
        crate::ecs::quoted_value_from(seq![92u8, 92u8, 110u8], 0) == seq![92u8, 110u8],
{
    let n = seq![92u8, 117u8, 48u8, 48u8, 54u8, 69u8];
    assert(n.subrange(2, 6) =~= seq![48u8, 48u8, 54u8, 69u8]);
    opentide_spec::lemma_encode_scalar('n');
    assert(vstd::utf8::encode_scalar(110u32) =~= seq![110u8]);
    assert(crate::ecs::unq_value(n, 6, 0) =~= Seq::<u8>::empty());
    assert(crate::ecs::unq_wild(n, 6, 0) == false);
    let upper = seq![92u8, 117u8, 48u8, 48u8, 52u8, 69u8];
    assert(upper.subrange(2, 6) =~= seq![48u8, 48u8, 52u8, 69u8]);
    opentide_spec::lemma_encode_scalar('N');
    assert(vstd::utf8::encode_scalar(78u32) =~= seq![78u8]);
    assert(crate::ecs::unq_value(upper, 6, 0) =~= Seq::<u8>::empty());
    assert(crate::ecs::unq_wild(upper, 6, 0) == false);
    lemma_letter_kept(116u8);
    lemma_letter_kept(114u8);
    lemma_letter_kept(110u8);
}

/// A doubled backslash and one of the letters `t`, `r` and `n` read back inside quotes as a
/// backslash and that letter.
proof fn lemma_letter_kept(letter: u8)
    requires
        letter == 116u8 || letter == 114u8 || letter == 110u8,
    ensures
        crate::ecs::quoted_value_from(seq![92u8, 92u8, letter], 0) == seq![92u8, letter],
{
    let q = seq![92u8, 92u8, letter];
    assert(crate::ecs::quoted_value_from(q, 3) =~= Seq::<u8>::empty());
    assert(crate::ecs::quoted_value_from(q, 2) =~= seq![letter]);
}

/// Spans as `opentide_spec::sorted_disjoint` reads them.
pub(crate) open spec fn nat_spans(spans: Seq<(u32, u32)>) -> Seq<(nat, nat)> {
    spans.map_values(|s: (u32, u32)| (s.0 as nat, s.1 as nat))
}

/// A span's start, or its end when `by_end`.
pub(crate) open spec fn key(span: (u32, u32), by_end: bool) -> u32 {
    if by_end {
        span.1
    } else {
        span.0
    }
}

/// Sorted disjoint spans: their starts rise, and so do their ends.
proof fn lemma_rising(spans: Seq<(u32, u32)>)
    requires
        opentide_spec::sorted_disjoint(nat_spans(spans)),
    ensures
        forall|i: int, j: int|
            0 <= i < j < spans.len() ==> #[trigger] spans[i].0 <= #[trigger] spans[j].0
                && spans[i].1 <= spans[j].1,
{
    let s = nat_spans(spans);
    assert forall|i: int, j: int| 0 <= i < j < spans.len() implies #[trigger] spans[i].0
        <= #[trigger] spans[j].0 && spans[i].1 <= spans[j].1 by {
        assert(s[i] == (spans[i].0 as nat, spans[i].1 as nat));
        assert(s[j] == (spans[j].0 as nat, spans[j].1 as nat));
        assert(s[i].0 <= s[i].1 && s[i].1 <= s[j].0 && s[j].0 <= s[j].1);
    }
}

impl ErrorSpans {
    /// The spans held, in order.
    pub(crate) closed spec fn view(self) -> Seq<(u32, u32)> {
        self.spans@
    }

    /// Every span ends where it may, and before the next starts.
    #[verifier::type_invariant]
    spec fn sorted(self) -> bool {
        opentide_spec::sorted_disjoint(nat_spans(self.spans@))
    }
}

} // verus!

/// What [`analyze`] reads of a tree, from one walk over it (ADR 0014 §5a).
struct Walked {
    /// Each token's highlight capture, in document order.
    spans: Vec<(ByteSpan, &'static str)>,
    /// The characters no token takes, in document order.
    error_tokens: Vec<(u32, u32)>,
    /// The error nodes, in preorder.
    error_nodes: Vec<SyntaxNode>,
    /// The nodes and tokens a check reads, in preorder.
    checked: Vec<SyntaxElement>,
    /// The runs of clauses and values that `and` joins, in preorder.
    chains: Vec<SyntaxNode>,
}

#[cfg(test)]
thread_local! {
    /// Elements [`walk`] visited on this thread.
    pub(crate) static VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Visits each element of `root` once, in preorder. `chains` are gathered when asked for: only
/// Elasticsearch's reading checks them.
fn walk(root: &SyntaxNode, chains: bool) -> Walked {
    let mut walked = Walked {
        spans: Vec::new(),
        error_tokens: Vec::new(),
        error_nodes: Vec::new(),
        checked: Vec::new(),
        chains: Vec::new(),
    };
    opentide_parse::walk_once(root, |element, _| {
        #[cfg(test)]
        VISITS.set(VISITS.get() + 1);
        match element {
            NodeOrToken::Node(node) => match node.kind() {
                K::UnquotedLiteral | K::NestedQuery | K::RangeExpression | K::ValueExpression => {
                    walked.checked.push(NodeOrToken::Node(node));
                }
                K::AndQuery | K::AndList if chains => walked.chains.push(node),
                K::Error => walked.error_nodes.push(node),
                _ => {}
            },
            NodeOrToken::Token(token) => {
                if let Some(capture) = capture(&token) {
                    let (start, end) = bounds(token.text_range());
                    walked.spans.push((ByteSpan::new(start, end), capture));
                }
                match token.kind() {
                    K::ErrorToken => {
                        let range = token.text_range();
                        walked
                            .error_tokens
                            .push((range.start().into(), range.end().into()));
                    }
                    K::OrKw | K::AndKw | K::NotKw | K::QuotedString => {
                        walked.checked.push(NodeOrToken::Token(token));
                    }
                    _ => {}
                }
            }
        }
    });
    walked
}

#[cfg(test)]
mod tests {
    /// Only Elasticsearch's reading checks mixed operators, so Kibana's gathers
    /// no runs of `and`.
    #[test]
    fn the_walk_gathers_and_chains_when_asked() {
        let root = crate::parser::parse_memo("a:1 and b:2").0.clone();
        assert_eq!(super::walk(&root, true).chains.len(), 1);
        assert_eq!(super::walk(&root, false).chains.len(), 0);
    }
}

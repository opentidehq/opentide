//! The one walk over a Lucene tree (ADR 0014 §5a, on [`walk_once`]) and the
//! checks it runs: the diagnostics, and each token's capture handed to the
//! highlight.

use crate::highlight::capture;
use crate::syntax::{self, SyntaxKind as K};
use crate::tree::{self, Node, Tree, walk_once};
use crate::{AnalyzeResult, Dialect, carbon_black, cut, graylog, graylog_schema, parser, regexp};
use opentide_core::{ByteSpan, Diagnostic, LineIndex, Range, Severity, codes};
use opentide_highlight::{HighlightSpec, HighlightToken, tokens_from_spans, tokens_in};
#[cfg(verus_keep_ghost)]
use opentide_spec::{ascii_alnum, backslashes_before, splice, starts_escape};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[expect(
    clippy::expect_used,
    reason = "loads the HighlightSpec compiled in (highlights/spec.toml): a bad spec fails the tests, never a user's document"
)]
// unproved(pending #5283)
pub(crate) fn analyze_with(source: &str, dialect: Dialect) -> AnalyzeResult {
    let spec = HighlightSpec::shared().expect("highlight spec");
    // Carbon Black deploy collapses newlines to spaces; same byte offsets.
    let joined;
    let text = if dialect == Dialect::CarbonBlack && source.contains(['\n', '\r']) {
        joined = source.replace(['\n', '\r'], " ");
        joined.as_str()
    } else {
        source
    };
    let tree = Tree::parse_in(text, dialect);
    let root = tree.root();
    let lines = LineIndex::new(text);
    let range = |span: ByteSpan| lines.range(span);
    let mut diagnostics = Vec::new();
    if let Some(err) = tree.errors.first() {
        let (message, mut span) = parse_error(&tree, err, text);
        // At the end of the query: an empty span after its last token, not
        // one over the blanks that follow it.
        if span.start >= text.trim_end().len() {
            span.end = span.start;
        }
        diagnostics.push(Diagnostic::error(
            codes::LUCENE_PARSE_ERROR,
            message,
            range(span),
        ));
    }
    let elastic = matches!(dialect, Dialect::Elastic | Dialect::Esql { .. });
    let graylog = dialect == Dialect::Graylog;
    let cx = Cx {
        source: text,
        lines: &lines,
    };
    // One walk runs the checks and gathers the highlight's tokens, when the
    // highlight reads this text (ADR 0014 §5a).
    let same_text = std::ptr::eq(text, source);
    let mut spans: Vec<(ByteSpan, &str)> = Vec::new();
    let mut highlight_token = |t: &rowan::SyntaxToken<syntax::Lucene>| {
        if same_text && let Some(capture) = capture(t) {
            let r = t.text_range();
            spans.push((
                ByteSpan::new(usize::from(r.start()), usize::from(r.end())),
                capture,
            ));
        }
    };
    let checks = |node: &Node, ancestors: &[Node]| match node.kind() {
        K::BooleanQuery => {
            lowercase_operators(node, cx, &mut diagnostics);
            mixed_operators(node, cx, &mut diagnostics);
            kuery_ranges(node, cx, dialect, &mut diagnostics);
            bare_terms(node, cx, dialect, &mut diagnostics);
            glued_regexps(node, cx, &mut diagnostics);
        }
        K::FieldName => {
            field_wildcard(node, cx, &mut diagnostics);
            dialect_field(node, cx, dialect, &mut diagnostics);
        }
        K::FieldQuery => range_operator(node, cx, dialect, &mut diagnostics),
        K::RangeQuery => {
            range_whitespace(node, cx, &mut diagnostics);
            if graylog {
                graylog::open_range(node, cx, &mut diagnostics);
                graylog::analyzed_field(node, ancestors, cx, &mut diagnostics);
            }
        }
        K::TermQuery if graylog => {
            graylog::leading_wildcard(node, cx, &mut diagnostics);
            graylog::analyzed_field(node, ancestors, cx, &mut diagnostics);
        }
        K::RegexpQuery if graylog => {
            graylog::analyzed_field(node, ancestors, cx, &mut diagnostics);
        }
        K::Term | K::WildcardTerm | K::Phrase | K::RangeTerm => escapes(node, cx, &mut diagnostics),
        K::Fuzzy => fuzziness(node, ancestors, cx, dialect, &mut diagnostics),
        K::Regexp => regexp_body(node, ancestors, cx, dialect, &mut diagnostics),
        _ => {}
    };
    walk_once(&root, checks, &mut highlight_token);
    if graylog {
        graylog::double_backslash(cx, &mut diagnostics);
    }
    if elastic && let Some(d) = looks_like_kuery(&tree, cx, dialect, &diagnostics) {
        diagnostics.push(d);
    }
    // The checks ran on the joined text, where every newline is a space:
    // move their ranges back onto the source's lines (same byte offsets), through the
    // joined text's line table: `position_to_offset` would scan it per finding (#2794).
    if !std::ptr::eq(text, source) {
        let source_lines = LineIndex::new(source);
        for d in &mut diagnostics {
            let start = lines.offset(d.range.start);
            let end = lines.offset(d.range.end);
            d.range = source_lines.range(ByteSpan::new(start, end));
        }
    }
    let tokens = if same_text {
        // `text` is `source`: its line table is `lines`.
        tokens_in(spec, &lines, &spans).unwrap_or_default()
    } else {
        highlight(spec, &Tree::parse_in(source, dialect).root, source)
    };
    AnalyzeResult {
        diagnostics,
        tokens,
    }
}

/// The first syntax error, in words, and its span.
fn parse_error(tree: &Tree, err: &opentide_parse::SyntaxError, source: &str) -> (String, ByteSpan) {
    // The gap starts at a token's bounds.
    let at = usize::from(err.gap.start());
    let (before, after) = (cut(source, 0, at), cut(source, at, source.len()));
    let point = |at: usize| ByteSpan::new(at, at + 1);
    // An unclosed `"` or `/` where the error stands is what to fix, whatever
    // the parser missed because of it (`message:"failed login`).
    let next = after
        .char_indices()
        .find(|(_, c)| !c.is_whitespace())
        .map(|(i, _)| at + i);
    if let Some(unclosed) = next.and_then(|next| unclosed_at(tree, source, next)) {
        return unclosed;
    }
    let missing = |what: &str| (format!("Lucene syntax error: missing `{what}`"), point(at));
    match err.message.as_str() {
        parser::MISSING_PAREN => return missing(")"),
        parser::MISSING_TO => return missing("TO"),
        parser::MISSING_CLOSE => {
            // The bracket that would close the range: `]` for `[`, else `}`.
            let open = before.rfind(['[', '{']).map(|i| source.as_bytes().get(i));
            return missing(if open == Some(Some(&b'[')) { "]" } else { "}" });
        }
        parser::MISSING_BOUND => {
            return (
                "Lucene syntax error: a range bound is missing (`[a TO b]`; `*` for an open end)"
                    .into(),
                point(at),
            );
        }
        parser::MISSING_CLAUSE => {
            let last = before
                .trim_end()
                .rsplit(char::is_whitespace)
                .next()
                .unwrap_or("");
            // `foo:AND`: an operator where a value belongs.
            let word = after.split_whitespace().next().unwrap_or("");
            if let Some(op) = ["AND", "OR", "NOT"]
                .into_iter()
                .find(|op| word.trim_end_matches(')') == *op)
            {
                let start = at + after.find(op).unwrap_or(0);
                return (
                    format!(
                        "Lucene syntax error: `{op}` is an operator, so a clause is missing after `{last}`; quote it (`\"{op}\"`) to search the word"
                    ),
                    ByteSpan::new(start, start + op.len()),
                );
            }
            let message = if last.is_empty() {
                "Lucene syntax error: a clause is missing".to_string()
            } else {
                format!("Lucene syntax error: a clause is missing after `{last}`")
            };
            return (message, point(at));
        }
        _ => {}
    }
    // An unexpected token: the error node that starts where the gap ends.
    let end = usize::from(err.gap.end());
    let node = tree
        .root
        .descendants()
        .find(|n| n.kind() == K::Error && usize::from(n.text_range().start()) >= end);
    let span = node.map_or(point(end), |n| {
        let r = n.text_range();
        ByteSpan::new(usize::from(r.start()), usize::from(r.end()))
    });
    // The nesting limit: the parser's own words, never the query it stopped on
    // (the error node holds the rest of it).
    if let opentide_parse::ErrorKind::TooDeep { .. } = err.kind {
        return (format!("Lucene syntax error: {}", err.message), span);
    }
    if let Some(unclosed) = unclosed_at(tree, source, span.start) {
        return unclosed;
    }
    let t = source.get(span.start..span.end).unwrap_or("");
    let message = match t.split_whitespace().next() {
        Some(first) => format!("Lucene syntax error near `{first}`"),
        None => "Lucene syntax error".into(),
    };
    (message, span)
}

/// The message for a `"` or `/` at byte `at` that the lexer could not close
/// (an error token there), and its span: from it to the end of the query.
fn unclosed_at(tree: &Tree, source: &str, at: usize) -> Option<(String, ByteSpan)> {
    let offset = rowan::TextSize::from(u32::try_from(at).ok()?);
    let token = tree.root.token_at_offset(offset).right_biased()?;
    if token.kind() != K::ErrorToken {
        return None;
    }
    // The error token is a byte at `at` (one `"` or `/`), so `at < source.len()`.
    let span = ByteSpan::new(at, source.len());
    if token.text() == "\"" {
        return Some((
            "Lucene syntax error: a quoted phrase is never closed".into(),
            span,
        ));
    }
    // An unescaped `/` opens a regexp; without a closing `/` the lexer fails.
    if token.text() != "/" {
        return None;
    }
    // `at` is the `/` token's start.
    let word = cut(source, at + 1, source.len())
        .split_whitespace()
        .next()
        .unwrap_or("");
    let glued = cut(source, 0, at)
        .chars()
        .next_back()
        .is_some_and(|c| !c.is_whitespace() && !matches!(c, '(' | ':'));
    let message = if glued {
        format!(
            "`/` inside a value starts a Lucene regular expression that is never closed (`/{word}`); escape it as `\\/` or quote the value"
        )
    } else {
        format!(
            "`/` starts a Lucene regular expression that is never closed (`/{word}`); escape it as `\\/` or quote the value"
        )
    };
    Some((message, span))
}

/// A bare `and`, `or`, or `not` term between two clauses, or a `not` before the first field.
// unproved(pending #5283)
fn lowercase_operators(node: &Node, cx: Cx<'_>, out: &mut Vec<Diagnostic>) {
    let source = cx.source;
    let items = node.children();
    for (i, item) in items.iter().enumerate() {
        if i + 1 == items.len() || item.kind() != K::TermQuery {
            continue;
        }
        // A word that starts the clauses is meant only as the `not` of a field: `not found` and
        // `or x:1` are words.
        if i == 0 && (items[1].kind() != K::FieldQuery || !item.is_word(source, "not")) {
            continue;
        }
        let word = item.text(source);
        let upper = word.to_ascii_uppercase();
        if matches!(upper.as_str(), "AND" | "OR" | "NOT") && word != upper {
            out.push(
                Diagnostic::warning(
                    codes::LUCENE_LOWERCASE_OPERATOR,
                    format!(
                        "`{word}` is a search term in Lucene, not an operator; operators are upper case (`{upper}`)"
                    ),
                    cx.range(item.span()),
                )
                .with_suggestion(upper),
            );
        }
    }
}

/// `a OR b AND c` is `a +b +c`: Lucene marks clauses pairwise and has no
/// precedence, so mixing the two at one level is never what it looks like.
fn mixed_operators(node: &Node, cx: Cx<'_>, out: &mut Vec<Diagnostic>) {
    let ops = node.operators();
    let has_and = ops.iter().any(|o| o.kind() == K::And);
    let has_or = ops.iter().any(|o| o.kind() == K::Or);
    if has_and && has_or {
        let first_or = ops.iter().find(|o| o.kind() == K::Or).unwrap_or(node);
        out.push(Diagnostic::warning(
            codes::LUCENE_MIXED_OPERATORS,
            "Lucene has no AND/OR precedence (`a OR b AND c` means `a +b +c`); add parentheses",
            cx.range(first_or.span()),
        ));
    }
}

/// `field >= 10` is KQL. In Lucene it is three terms; write `field:>=10`, or `field:[10 TO *]`
/// on Carbon Black, which has no one-sided range.
// unproved(pending #5283)
fn kuery_ranges(node: &Node, cx: Cx<'_>, dialect: Dialect, out: &mut Vec<Diagnostic>) {
    let source = cx.source;
    let items = node.children();
    for (i, pair) in items.windows(2).enumerate() {
        // The kinds first: the text trims the node's range (ADR 0014 §4).
        if pair[0].kind() != K::TermQuery || pair[1].kind() != K::TermQuery {
            continue;
        }
        let op = pair[1].text(source);
        if matches!(op, "<" | "<=" | ">" | ">=") {
            let field = pair[0].text(source);
            let range = if dialect == Dialect::CarbonBlack {
                let value = items
                    .get(i + 2)
                    .filter(|n| n.kind() == K::TermQuery)
                    .map_or("value", |n| n.text(source));
                bracket_range(op, value)
            } else {
                format!("{op}value")
            };
            out.push(Diagnostic::warning(
                codes::LUCENE_KUERY_SYNTAX,
                format!(
                    "`{field} {op}` is KQL; Lucene searches `{op}` as a term. Write `{field}:{range}`"
                ),
                cx.range(pair[1].span()),
            ));
        }
    }
}

/// The range `op` and `value` mean, in the brackets every Lucene reads: `>=` and 5 are
/// `[5 TO *]`, `<` and 5 are `{* TO 5}`.
// unproved(pending #5283)
fn bracket_range(op: &str, value: &str) -> String {
    match op {
        ">=" => format!("[{value} TO *]"),
        ">" => format!("{{{value} TO *}}"),
        "<=" => format!("[* TO {value}]"),
        _ => format!("{{* TO {value}}}"),
    }
}

/// The checks a dialect adds on a field name: Carbon Black's process search fields, the
/// Graylog Schema's.
fn dialect_field(node: &Node, cx: Cx<'_>, dialect: Dialect, out: &mut Vec<Diagnostic>) {
    match dialect {
        Dialect::CarbonBlack => {
            elasticsearch_field_syntax(node, cx, out);
            carbon_black::check_field(node, cx, out);
        }
        Dialect::Graylog => graylog_schema::check_field(node, cx, out),
        Dialect::Elastic | Dialect::Esql { .. } => {}
    }
}

fn field_wildcard(node: &Node, cx: Cx<'_>, out: &mut Vec<Diagnostic>) {
    let source = cx.source;
    if node
        .first_child()
        .is_some_and(|c| c.kind() == K::WildcardTerm)
    {
        let name = node.text(source);
        out.push(
            Diagnostic::error(
                codes::LUCENE_PARSE_ERROR,
                "Lucene rejects `*` or `?` in a field name; escape it (`book.\\*:`)",
                cx.range(node.span()),
            )
            .with_suggestion(name.replace('*', "\\*").replace('?', "\\?")),
        );
    }
}

/// Lucene's range lexer splits bounds on a space only: `[1 TO<newline>5]`
/// reads `TO<newline>5` as one bound and fails.
fn range_whitespace(node: &Node, cx: Cx<'_>, out: &mut Vec<Diagnostic>) {
    let source = cx.source;
    let mut in_phrase = false;
    for (i, c) in node.text(source).char_indices() {
        match c {
            '"' => in_phrase = !in_phrase,
            '\t' | '\n' | '\r' if !in_phrase => {
                let at = node.start() + i;
                out.push(Diagnostic::error(
                    codes::LUCENE_PARSE_ERROR,
                    "Lucene allows only spaces inside a range; a tab or newline joins `TO` to a bound",
                    cx.range(ByteSpan::new(at, at + 1)),
                ));
                return;
            }
            _ => {}
        }
    }
}

/// `\uXXXX` needs four hex digits; any other single backslash is dropped, so
/// `"C:\Windows"` searches `C:Windows`.
fn escapes(node: &Node, cx: Cx<'_>, out: &mut Vec<Diagnostic>) {
    let source = cx.source;
    let t = node.text(source);
    // `escape_finding` (proved): the escape the value's text is reported on,
    // its `\` at byte `i`; each span is inside the text, on char boundaries.
    let Some(finding) = escape_finding(t, node.kind() == K::Phrase) else {
        return;
    };
    match finding {
        EscapeFinding::Unicode(i) => {
            let at = node.start() + i;
            out.push(Diagnostic::error(
                codes::LUCENE_ESCAPE,
                "`\\u` must be followed by four hex digits; Lucene rejects the query. Write `\\\\u` for a literal backslash",
                cx.range(ByteSpan::new(at, at + 2)),
            ));
        }
        EscapeFinding::Dropped(i, letter) => {
            let at = node.start() + i;
            let next = char::from(letter);
            out.push(
                Diagnostic::warning(
                    codes::LUCENE_ESCAPE,
                    format!(
                        "Lucene drops a single backslash: `\\{next}` searches `{next}`. Write `\\\\` for a literal backslash"
                    ),
                    cx.range(ByteSpan::new(at, at + 2)),
                )
                .with_suggestion(
                    // `dropped_fix` (proved, `lemma_dropped_fix_reads_back`):
                    // the bytes that read back as `\` and the letter.
                    dropped_fix(letter).iter().copied().map(char::from).collect::<String>(),
                ),
            );
        }
        // A range bound is taken up to the next space, so `[a\ TO b]` leaves
        // a bound that ends in a backslash, which Lucene rejects.
        EscapeFinding::Lone(i) => {
            let at = node.start() + i;
            out.push(Diagnostic::error(
                codes::LUCENE_ESCAPE,
                "a value cannot end with a lone backslash; Lucene rejects the query. Write `\\\\` for a literal backslash",
                cx.range(ByteSpan::new(at, at + 1)),
            ));
        }
    }
}

/// What `escapes` reports on a value's text.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum EscapeFinding {
    /// `\u` at this byte without four hex digits after it.
    Unicode(usize),
    /// In a phrase, `\` at this byte before this ASCII letter or digit,
    /// which Lucene drops the `\` of.
    Dropped(usize, u8),
    /// A `\` at this byte, the text's last, that escapes nothing.
    Lone(usize),
}

/// The escape `escapes` reports on a value's text `t`, if any: the first
/// `i` that `flagged` holds of (`Unicode` for a `u`, `Dropped` with the
/// letter otherwise); with none, `Lone` when the last byte is a `\` that
/// starts an escape; `None` otherwise.
///
/// Proved (#2926): a finding's span (`i..i + 2`, or `i..i + 1` for `Lone`)
/// is inside the text and both its ends are char boundaries; the finding is
/// the one the spec names. No index is out of bounds on any text.
#[verus_spec(r =>
    ensures
        r matches Some(EscapeFinding::Unicode(i)) ==> {
            &&& flagged(t.spec_bytes(), i as int, phrase)
            &&& t.spec_bytes()[i + 1] == 0x75u8
            &&& forall|j: int| 0 <= j < i ==> !flagged(t.spec_bytes(), j, phrase)
            &&& vstd::utf8::is_char_boundary(t.spec_bytes(), i as int)
            &&& vstd::utf8::is_char_boundary(t.spec_bytes(), i + 2)
        },
        r matches Some(EscapeFinding::Dropped(i, c)) ==> {
            &&& flagged(t.spec_bytes(), i as int, phrase)
            &&& c == t.spec_bytes()[i + 1] && c != 0x75u8
            &&& forall|j: int| 0 <= j < i ==> !flagged(t.spec_bytes(), j, phrase)
            &&& vstd::utf8::is_char_boundary(t.spec_bytes(), i as int)
            &&& vstd::utf8::is_char_boundary(t.spec_bytes(), i + 2)
        },
        r matches Some(EscapeFinding::Lone(i)) ==> {
            &&& i + 1 == t.spec_bytes().len()
            &&& starts_escape(t.spec_bytes(), i as int)
            &&& forall|j: int| !flagged(t.spec_bytes(), j, phrase)
            &&& vstd::utf8::is_char_boundary(t.spec_bytes(), i as int)
            &&& vstd::utf8::is_char_boundary(t.spec_bytes(), i + 1)
        },
        r is None ==> {
            &&& forall|j: int| !flagged(t.spec_bytes(), j, phrase)
            &&& !starts_escape(t.spec_bytes(), t.spec_bytes().len() - 1)
        },
)]
pub(crate) fn escape_finding(t: &str, phrase: bool) -> Option<EscapeFinding> {
    let b = t.as_bytes();
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(t@);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b@ == t.spec_bytes(),
            vstd::utf8::valid_utf8(b@),
            i <= b@.len(),
            backslashes_before(b@, i as int) % 2 == 0,
            forall|j: int| 0 <= j < i ==> !flagged(b@, j, phrase),
        decreases b@.len() - i,
    ))]
    while i < b.len() && b.len() - i >= 2 {
        if b[i] != b'\\' {
            proof! {
                assert(backslashes_before(b@, i + 1) == 0);
            }
            i += 1;
            continue;
        }
        let next = b[i + 1];
        proof! {
            opentide_spec::lemma_ascii_char(b@, i as int);
        }
        if next == b'u' {
            if !(b.len() - i >= 6
                && is_hex(b[i + 2])
                && is_hex(b[i + 3])
                && is_hex(b[i + 4])
                && is_hex(b[i + 5]))
            {
                proof! {
                    opentide_spec::lemma_ascii_char(b@, i + 1);
                }
                return Some(EscapeFinding::Unicode(i));
            }
        } else if phrase && is_alnum(next) {
            proof! {
                opentide_spec::lemma_ascii_char(b@, i + 1);
            }
            return Some(EscapeFinding::Dropped(i, next));
        }
        proof! {
            // The byte after the `\` is escaped; the one after the pair
            // ends a run of two more backslashes, or none.
            assert(backslashes_before(b@, i + 1) == backslashes_before(b@, i as int) + 1);
            assert(!flagged(b@, i + 1, phrase));
            assert(backslashes_before(b@, i + 2) % 2 == 0);
        }
        i += 2;
    }
    if b.len() - i == 1 && b[i] == b'\\' {
        proof! {
            opentide_spec::lemma_ascii_char(b@, i as int);
        }
        return Some(EscapeFinding::Lone(i));
    }
    proof! {
        // The last byte is passed over as the second half of a pair, or it
        // is no `\`.
        if b@.len() > 0 && i == b@.len() {
            assert(backslashes_before(b@, i as int) % 2 == 0);
            if b@[i - 1] == 0x5cu8 {
                assert(backslashes_before(b@, i - 1) % 2 == 1);
            }
        }
    }
    None
}

/// An ASCII hex digit, as code.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus reads comparisons, not Range::contains"
)]
#[verus_spec(r => ensures r == hex(c))]
fn is_hex(c: u8) -> bool {
    (b'0' <= c && c <= b'9') || (b'A' <= c && c <= b'F') || (b'a' <= c && c <= b'f')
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

/// The bytes of the quick fix for a dropped backslash before `letter`
/// (`\\{letter}`): the call site `escapes` writes them as the suggestion.
#[verus_spec(r => ensures r@ == dropped_fix_text(letter))]
pub(crate) fn dropped_fix(letter: u8) -> [u8; 3] {
    [b'\\', b'\\', letter]
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// An ASCII hex digit.
pub(crate) open spec fn hex(c: u8) -> bool {
    (0x30u8 <= c <= 0x39u8) || (0x41u8 <= c <= 0x46u8) || (0x61u8 <= c <= 0x66u8)
}

/// Four hex digits follow the `\u` at byte `i` of `b`.
pub(crate) open spec fn four_hex(b: Seq<u8>, i: int) -> bool {
    i + 6 <= b.len() && hex(b[i + 2]) && hex(b[i + 3]) && hex(b[i + 4]) && hex(b[i + 5])
}

/// The escape `escapes` reports at byte `i` of a value's text: a `\` that
/// starts an escape (`opentide_spec::starts_escape`, read as pairs from the
/// start) with a byte after it, which is `u` without four hex digits, or,
/// in a phrase, another ASCII letter or digit.
pub(crate) open spec fn flagged(b: Seq<u8>, i: int, phrase: bool) -> bool {
    &&& starts_escape(b, i)
    &&& i + 1 < b.len()
    &&& (b[i + 1] == 0x75u8 && !four_hex(b, i) || phrase && b[i + 1] != 0x75u8 && ascii_alnum(
        b[i + 1],
    ))
}

/// The text the `escapes` quick fix writes over a dropped `\{letter}`: two
/// backslashes and the letter.
pub(crate) open spec fn dropped_fix_text(letter: u8) -> Seq<u8> {
    seq![0x5cu8, 0x5cu8, letter]
}

/// An even run of backslashes ends just before `j` and before `a`, no
/// matter how the text reads after `j`: the escapes read as pairs from `a`
/// land on `j`, so the value up to `j` is the value of the text cut at `j`.
proof fn lemma_value_split(t: Seq<u8>, a: int, j: int)
    requires
        0 <= a <= j <= t.len(),
        backslashes_before(t, a) % 2 == 0,
        backslashes_before(t, j) % 2 == 0,
    ensures
        crate::ecs::lucene_value_from(t, a) == crate::ecs::lucene_value_from(t.take(j), a) + crate::ecs::lucene_value_from(t, j),
    decreases j - a,
{
    let c = t.take(j);
    if a == j {
        assert(crate::ecs::lucene_value_from(c, a) =~= Seq::<u8>::empty());
        assert(Seq::<u8>::empty() + crate::ecs::lucene_value_from(t, j) =~= crate::ecs::lucene_value_from(t, j));
    } else if t[a] != 92u8 {
        assert(backslashes_before(t, a + 1) == 0);
        lemma_value_split(t, a + 1, j);
        assert(c[a] == t[a]);
        assert(seq![t[a]] + (crate::ecs::lucene_value_from(c, a + 1) + crate::ecs::lucene_value_from(t, j)) =~= (seq![
            t[a],
        ] + crate::ecs::lucene_value_from(c, a + 1)) + crate::ecs::lucene_value_from(t, j));
    } else {
        // A `\` right before `j` would make its run odd: the pair fits.
        assert(backslashes_before(t, a + 1) == backslashes_before(t, a) + 1);
        assert(a + 1 < j);
        if t[a + 1] == 92u8 {
            assert(backslashes_before(t, a + 2) == backslashes_before(t, a + 1) + 1);
        } else {
            assert(backslashes_before(t, a + 2) == 0);
        }
        lemma_value_split(t, a + 2, j);
        assert(c[a] == t[a] && c[a + 1] == t[a + 1]);
        assert(seq![t[a + 1]] + (crate::ecs::lucene_value_from(c, a + 2) + crate::ecs::lucene_value_from(t, j))
            =~= (seq![t[a + 1]] + crate::ecs::lucene_value_from(c, a + 2)) + crate::ecs::lucene_value_from(t, j));
    }
}

/// The run of backslashes before `j` is the same in two texts that agree
/// before `j`.
proof fn lemma_run_prefix(t: Seq<u8>, u: Seq<u8>, j: int)
    requires
        0 <= j <= t.len(),
        j <= u.len(),
        forall|k: int| 0 <= k < j ==> #[trigger] t[k] == u[k],
    ensures
        backslashes_before(t, j) == backslashes_before(u, j),
    decreases j,
{
    if j > 0 {
        assert(t[j - 1] == u[j - 1]);
        lemma_run_prefix(t, u, j - 1);
    }
}

/// Two texts that agree from `i` and `k` on have the same value from there.
proof fn lemma_value_shift(t: Seq<u8>, u: Seq<u8>, i: int, k: int)
    requires
        0 <= i,
        0 <= k,
        t.len() - i == u.len() - k,
        forall|d: int| 0 <= d < t.len() - i ==> #[trigger] t[i + d] == u[k + d],
    ensures
        crate::ecs::lucene_value_from(t, i) == crate::ecs::lucene_value_from(u, k),
    decreases t.len() - i,
{
    if i < t.len() {
        assert(t[i + 0] == u[k + 0]);
        if t[i] == 92u8 && i + 1 < t.len() {
            assert(t[i + 1] == u[k + 1]);
            assert forall|d: int| 0 <= d < t.len() - (i + 2) implies #[trigger] t[(i + 2) + d]
                == u[(k + 2) + d] by {
                assert(t[i + (d + 2)] == u[k + (d + 2)]);
            }
            lemma_value_shift(t, u, i + 2, k + 2);
        } else if t[i] != 92u8 {
            assert forall|d: int| 0 <= d < t.len() - (i + 1) implies #[trigger] t[(i + 1) + d]
                == u[(k + 1) + d] by {
                assert(t[i + (d + 1)] == u[k + (d + 1)]);
            }
            lemma_value_shift(t, u, i + 1, k + 1);
        }
    }
}

/// The fix reads back as what the author meant (#2926). `escapes` flags a
/// phrase's `\x` (`flagged`: the `\` starts an escape, `x` an ASCII letter
/// or digit other than `u`); Lucene drops the `\` (the text's value has `x`
/// there), and the fix writes `\\x` over it (`dropped_fix_text`), which
/// `lucene_value_from` reads as a backslash and `x`. Everything else in the
/// phrase reads as it did: the value of the fixed text is the value of the
/// text with a literal backslash put before that `x`.
pub(crate) proof fn lemma_dropped_fix_reads_back(t: Seq<u8>, i: int, x: u8)
    requires
        flagged(t, i, true),
        x == t[i + 1],
        x != 0x75u8,
    ensures
        ({
            let fixed = splice(t, i, i + 2, dropped_fix_text(x));
            let before = crate::ecs::lucene_value_from(t.take(i), 0);
            let after = crate::ecs::lucene_value_from(t, i + 2);
            &&& crate::ecs::lucene_value_from(t, 0) == before + seq![x] + after
            &&& crate::ecs::lucene_value_from(fixed, 0) == before + seq![0x5cu8, x] + after
        }),
{
    let fixed = splice(t, i, i + 2, dropped_fix_text(x));
    assert(ascii_alnum(x));
    assert(x != 0x5cu8);
    assert(starts_escape(t, i));
    assert(fixed.len() == t.len() + 1);
    assert(fixed[i] == 0x5cu8 && fixed[i + 1] == 0x5cu8 && fixed[i + 2] == x);
    assert forall|k: int| 0 <= k < i implies #[trigger] t[k] == fixed[k] by {
        assert(fixed[k] == t.take(i)[k]);
    }
    lemma_run_prefix(t, fixed, i);
    assert(backslashes_before(t, 0) == 0);
    assert(backslashes_before(fixed, 0) == 0);
    lemma_value_split(t, 0, i);
    lemma_value_split(fixed, 0, i);
    assert(fixed.take(i) =~= t.take(i));
    assert forall|d: int| 0 <= d < fixed.len() - (i + 3) implies #[trigger] fixed[(i + 3) + d]
        == t[(i + 2) + d] by {
        assert(fixed[(i + 3) + d] == t.skip(i + 2)[d]);
    }
    lemma_value_shift(fixed, t, i + 3, i + 2);
    assert(crate::ecs::lucene_value_from(t, i) =~= seq![x] + crate::ecs::lucene_value_from(
        t,
        i + 2,
    ));
    assert(crate::ecs::lucene_value_from(fixed, i + 2) =~= seq![x]
        + crate::ecs::lucene_value_from(fixed, i + 3));
    assert(crate::ecs::lucene_value_from(fixed, i) =~= seq![0x5cu8]
        + crate::ecs::lucene_value_from(fixed, i + 2));
}

} // verus!

/// `f:v w`: `w` has no field. Elasticsearch searches it in every field
/// (`index.query.default_field`); Carbon Black searches its default fields
/// and, with its default operator, requires it.
fn bare_terms(node: &Node, cx: Cx<'_>, dialect: Dialect, out: &mut Vec<Diagnostic>) {
    let source = cx.source;
    let children = node.children();
    for pair in children.windows(2) {
        let (prev, item) = (&pair[0], &pair[1]);
        if prev.kind() != K::FieldQuery || !matches!(item.kind(), K::TermQuery | K::PhraseQuery) {
            continue;
        }
        let word = item.text(source);
        let upper = word.to_ascii_uppercase();
        if matches!(upper.as_str(), "AND" | "OR" | "NOT")
            || matches!(word, "<" | "<=" | ">" | ">=")
            || prev.end() >= item.start()
        {
            continue;
        }
        let field = prev.field().map_or("", |f| f.text(source));
        let value = prev.query().map_or("", |q| q.text(source));
        let (severity, place) = match dialect {
            Dialect::Elastic | Dialect::Esql { .. } => {
                (Severity::Hint, "Elasticsearch searches it in every field")
            }
            Dialect::Graylog => (Severity::Hint, "Graylog searches it in every field"),
            Dialect::CarbonBlack => (
                Severity::Warning,
                "Carbon Black searches its default fields and requires it",
            ),
        };
        let mut d = Diagnostic::warning(
            codes::LUCENE_BARE_TERM,
            format!(
                "`{word}` has no field, so {place}; to search `{field}` for both, write `{field}:({value} {word})`"
            ),
            cx.range(item.span()),
        );
        d.severity = severity;
        out.push(d);
    }
}

/// `/x/` glued to a term (`a/b/c`, `path:/var/log`): an unescaped `/`
/// starts a regexp, so the value splits into clauses.
fn glued_regexps(node: &Node, cx: Cx<'_>, out: &mut Vec<Diagnostic>) {
    let source = cx.source;
    let children = node.children();
    for (i, item) in children.iter().enumerate() {
        let regexp = match item.kind() {
            K::RegexpQuery => item.clone(),
            K::FieldQuery => match item.query() {
                Some(q) if q.kind() == K::RegexpQuery => q,
                _ => continue,
            },
            _ => continue,
        };
        let before = i > 0 && children[i - 1].end() == item.start();
        let after = children
            .get(i + 1)
            .is_some_and(|n| n.start() == regexp.end());
        if before || after {
            out.push(Diagnostic::warning(
                codes::LUCENE_UNESCAPED_SLASH,
                format!(
                    "`{}` is read as a regular expression because `/` is unescaped, so the value splits into separate clauses; escape the slashes (`\\/`) or quote the value",
                    regexp.text(source)
                ),
                cx.range(regexp.span()),
            ));
        }
    }
}

/// `f:> 10`: Elasticsearch's one-sided range needs the value right after
/// the operator. With a space, `f` is searched for the text `>` (and `>=`
/// becomes a range from `=`), and `10` is searched in every field.
// unproved(pending #5283)
fn range_operator(node: &Node, cx: Cx<'_>, dialect: Dialect, out: &mut Vec<Diagnostic>) {
    let source = cx.source;
    let Some(query) = node.query() else {
        return;
    };
    let op = query.text(source);
    if query.kind() != K::TermQuery {
        return;
    }
    if dialect == Dialect::CarbonBlack {
        if op.len() > 1 && op.starts_with(['<', '>']) {
            let value = op.trim_start_matches(['<', '>', '=']);
            let sign = op.strip_suffix(value).unwrap_or(op);
            let range = bracket_range(sign, if value.is_empty() { "value" } else { value });
            out.push(Diagnostic::warning(
                codes::LUCENE_ELASTICSEARCH_ONLY,
                format!(
                    "`{}` is Elasticsearch's one-sided range; Carbon Black searches `{op}` as text. Use `{range}`",
                    node.text(source)
                ),
                cx.range(query.span()),
            ));
        }
        return;
    }
    if !matches!(op, "<" | "<=" | ">" | ">=") {
        return;
    }
    let field = node.field().map_or("", |f| f.text(source));
    // The value is the next term, whatever whitespace is between: the query
    // parser splits terms on any run of it, so `f:>  10` and `f:>` then `10`
    // on the next line are `f:>` and `10`, as `f:> 10` is. Only whitespace can
    // stand between two terms of one clause (an operator such as `AND` or `!`
    // makes the next node something other than a term).
    let next = node.next_sibling().filter(|n| n.kind() == K::TermQuery);
    let mut d = Diagnostic::warning(
        codes::LUCENE_RANGE_OPERATOR,
        format!(
            "`{field}:{op}` needs its value without a space (`{field}:{op}10`); as written, Elasticsearch searches `{field}` for the text `{op}`{}",
            if next.is_some() {
                " and the next word in every field"
            } else {
                ""
            }
        ),
        cx.range(query.span()),
    );
    if let Some(next) = next {
        d.range = cx.range(ByteSpan::new(query.start(), next.end()));
        d = d.with_suggestion(format!("{op}{}", next.text(source)));
    }
    out.push(d);
}

/// `_exists_` and escaped wildcards in field names are Elasticsearch
/// extensions; Carbon Black reads them literally.
fn elasticsearch_field_syntax(node: &Node, cx: Cx<'_>, out: &mut Vec<Diagnostic>) {
    let source = cx.source;
    let name = node.text(source);
    let message = if name == "_exists_" {
        "`_exists_:field` is Elasticsearch syntax; Carbon Black searches a field named `_exists_`. Use `field:*`"
    } else if name.contains("\\*") || name.contains("\\?") {
        "`\\*` in a field name is an Elasticsearch field pattern; Carbon Black reads a literal field name"
    } else {
        return;
    };
    out.push(Diagnostic::warning(
        codes::LUCENE_ELASTICSEARCH_ONLY,
        message,
        cx.range(node.span()),
    ));
}

/// `term~N`. Elasticsearch reads `N` as a fuzziness: `0`, `1`, `2`, or
/// `AUTO`; anything else fails the query. Lucene itself clamps `~3` to 2
/// and reads `~0.5` as a similarity, which is what Carbon Black's Solr does.
fn fuzziness(
    node: &Node,
    ancestors: &[Node],
    cx: Cx<'_>,
    dialect: Dialect,
    out: &mut Vec<Diagnostic>,
) {
    let source = cx.source;
    // QueryParser reads neither's `~`, whatever follows it: `a*~x` runs on Elasticsearch 9.5.5.
    let ignored = match ancestors.last() {
        Some(p) if p.kind() == K::RegexpQuery => Some(
            "Lucene ignores a `~` after a regular expression: only what matches `/.../` is found",
        ),
        Some(p)
            if p.term()
                .is_some_and(|term| matches!(term.kind(), K::Star | K::WildcardTerm)) =>
        {
            Some(
                "Lucene ignores a `~` after a wildcard term: only what matches the wildcard is found",
            )
        }
        _ => None,
    };
    if let Some(message) = ignored {
        out.push(Diagnostic::warning(
            codes::LUCENE_FUZZY,
            message,
            cx.range(node.span()),
        ));
        return;
    }
    // Phrase slop (`"a b"~3`) is a proximity, not an edit distance.
    if ancestors.last().is_none_or(|p| p.kind() != K::TermQuery) {
        return;
    }
    // The lexer starts a fuzzy token with its `~`.
    let slop = node.text(source).strip_prefix('~').unwrap_or_default();
    if slop.is_empty() {
        return;
    }
    let span = node.span();
    match dialect {
        Dialect::Elastic | Dialect::Graylog | Dialect::Esql { .. } => {
            if let Some(message) = elastic_fuzziness_error(slop) {
                out.push(Diagnostic::error(
                    codes::LUCENE_FUZZY,
                    message,
                    cx.range(span),
                ));
            }
        }
        Dialect::CarbonBlack => {
            let Ok(value) = slop.parse::<f32>() else {
                return;
            };
            let message = if value < 0.0 {
                "a fuzzy edit distance cannot be negative; Lucene rejects the query".to_string()
            } else if value >= 1.0 && value.fract() != 0.0 {
                "Lucene rejects a fractional edit distance; use `~1` or `~2`".to_string()
            } else if value > 2.0 {
                format!("Lucene allows at most 2 edits; `~{slop}` is searched as `~2`")
            } else {
                return;
            };
            out.push(Diagnostic::warning(
                codes::LUCENE_FUZZY,
                message,
                cx.range(span),
            ));
        }
    }
}

/// Elasticsearch's `Fuzziness.fromString`, as `query_string` applies it.
#[expect(
    clippy::cast_possible_truncation,
    reason = "the value is integral, and `as` saturates (NaN to 0) as Java's (int) does; outside 0..=2 is rejected"
)]
fn elastic_fuzziness_error(slop: &str) -> Option<String> {
    let upper = slop.to_ascii_uppercase();
    if upper == "AUTO" {
        return None;
    }
    let value = match java_float(&upper) {
        JavaFloat::Value(v) => v,
        // Hexadecimal floats: not evaluated here.
        JavaFloat::Unknown => return None,
        JavaFloat::Invalid => {
            return Some(format!(
                "Elasticsearch rejects the fuzziness `{slop}`; use `~`, `~0`, `~1`, `~2`, or `~AUTO`"
            ));
        }
    };
    if value % 1.0 > 0.0 {
        return Some(format!(
            "Elasticsearch rejects a fractional fuzziness (`~{slop}`); use `~0`, `~1`, `~2`, or `~AUTO`"
        ));
    }
    let edits = value as i32;
    (!(0..=2).contains(&edits)).then(|| {
        format!(
            "Elasticsearch allows an edit distance of 0, 1, or 2, and rejects `~{slop}`; use `~2` or `~AUTO`"
        )
    })
}

enum JavaFloat {
    Value(f32),
    Invalid,
    Unknown,
}

/// The decimal forms Java's `Float.parseFloat` accepts of an upper-cased
/// string, as `Fuzziness.fromString` passes it: an optional sign, digits with
/// an optional fraction and exponent, and an optional `F`/`D` suffix. Java's
/// `NaN` and `Infinity` are case-sensitive, so their upper-cased forms fail
/// (Elasticsearch 9.5.5: "fuzziness cannot be [NaN]").
fn java_float(s: &str) -> JavaFloat {
    let unsigned = s.strip_prefix(['+', '-']).unwrap_or(s);
    if unsigned.starts_with("0X") {
        return JavaFloat::Unknown;
    }
    let negative = s.starts_with('-');
    let signed = |v: f32| JavaFloat::Value(if negative { -v } else { v });
    let body = unsigned.strip_suffix(['F', 'D']).unwrap_or(unsigned);
    // The exponent is left to `parse` below, which rejects a malformed one.
    let mantissa = body.split_once('E').map_or(body, |(m, _)| m);
    let (whole, frac) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let digits = |d: &str| d.chars().all(|c| c.is_ascii_digit());
    let mantissa_ok = digits(whole) && digits(frac) && !(whole.is_empty() && frac.is_empty());
    if !mantissa_ok {
        return JavaFloat::Invalid;
    }
    let normalized = body.replace('E', "e");
    match normalized.parse::<f32>() {
        Ok(v) => signed(v),
        Err(_) => JavaFloat::Invalid,
    }
}

/// Whether a node with these ancestors sits under a `field:` clause.
fn has_field(ancestors: &[Node]) -> bool {
    ancestors.iter().any(|n| n.kind() == K::FieldQuery)
}

/// The body of `/.../`, checked as Lucene's `RegExp` the way Elasticsearch
/// compiles it.
fn regexp_body(
    node: &Node,
    ancestors: &[Node],
    cx: Cx<'_>,
    dialect: Dialect,
    out: &mut Vec<Diagnostic>,
) {
    let source = cx.source;
    // The lexer closes a regexp token: `/` at both ends.
    let t = node.text(source);
    let body = t.strip_prefix('/').unwrap_or(t);
    let body = body.strip_suffix('/').unwrap_or(body);
    let start = node.start() + 1;
    let at_char = |at: usize| {
        let b = body.char_indices().nth(at).map_or(body.len(), |(b, _)| b);
        let width = body
            .get(b..)
            .and_then(|rest| rest.chars().next())
            .map_or(1, char::len_utf8);
        if b >= body.len() {
            node.span()
        } else {
            ByteSpan::new(start + b, start + b + width)
        }
    };
    // Graylog: its PCRE-only syntax is `graylog_regex_unsupported`, and
    // Lucene checks the rest with that syntax masked, so one construct is
    // reported once.
    let graylog_scan = (dialect == Dialect::Graylog).then(|| graylog::scan_regex(body));
    let push_body = |finding: &graylog::BodyFinding,
                     code: &str,
                     severity: Severity,
                     out: &mut Vec<Diagnostic>| {
        let at = start + finding.at;
        let mut d = Diagnostic::error(
            code,
            finding.message.clone(),
            cx.range(ByteSpan::new(at, at + finding.len)),
        );
        d.severity = severity;
        out.push(d);
    };
    if let Some(graylog_scan) = &graylog_scan {
        for f in &graylog_scan.unsupported {
            push_body(f, codes::GRAYLOG_REGEX_UNSUPPORTED, Severity::Error, out);
        }
    }
    let checked = graylog_scan.as_ref().map_or(body, |s| s.masked.as_str());
    for problem in regexp::elasticsearch_problems(checked) {
        // Carbon Black's Solr version is not known: syntax advice only.
        if dialect == Dialect::CarbonBlack && !problem.syntax {
            continue;
        }
        let span = problem.at.map_or_else(|| node.span(), at_char);
        // Without a field, `query_string` searches every field (`*`), which
        // Elasticsearch runs leniently: the term matches nothing instead of
        // failing the query. Graylog's validator compiles every regex, so
        // there it fails either way, as it does in `QSTR` with `"lenient": false`.
        let fielded = has_field(ancestors)
            || matches!(dialect, Dialect::Graylog | Dialect::Esql { lenient: false });
        let lenient = dialect == Dialect::Esql { lenient: true };
        let refused = problem.severity == Severity::Error;
        let message = if lenient && refused {
            format!(
                "{}; `QSTR()` runs the query leniently, so this term silently matches nothing",
                problem.message
            )
        } else if fielded || lenient {
            problem.message
        } else {
            format!(
                "{}; with no field, Elasticsearch searches every field leniently, so this term silently matches nothing",
                problem.message
            )
        };
        let mut d = Diagnostic::error(codes::LUCENE_REGEXP, message, cx.range(span));
        d.severity = match dialect {
            Dialect::CarbonBlack => Severity::Warning,
            _ if lenient && refused => Severity::Warning,
            _ if fielded || lenient => problem.severity,
            _ => Severity::Warning,
        };
        out.push(d);
        if problem.syntax {
            return;
        }
    }
    if let Some(scan) = &graylog_scan {
        for f in &scan.operators {
            push_body(f, codes::GRAYLOG_REGEX_OPERATOR, Severity::Warning, out);
        }
        for f in &scan.quotes {
            push_body(f, codes::GRAYLOG_REGEX_QUOTE, Severity::Warning, out);
        }
    }
    // Carbon Black lower-cases only the tokens of tokenized fields: the upper-case hint is
    // for a regexp under one of those, never for another field or for no field.
    let tokenized = dialect == Dialect::CarbonBlack
        && ancestors
            .iter()
            .rev()
            .find(|n| n.kind() == K::FieldQuery)
            .and_then(Node::field)
            .and_then(|f| carbon_black::field(f.text(source)))
            .is_some_and(|f| f.tokenized);
    regexp_pcre_habits(body, start, cx, dialect, tokenized, out);
}

/// Valid Lucene, but not what a PCRE author meant: `(?:`, `(?i)`, and the
/// anchors `^` and `$` are literal text, because Lucene regexps always match
/// the whole term. Carbon Black matches lower-cased tokens, so upper-case
/// letters cannot match on tokenized fields (`tokenized`: the regexp's field
/// is one).
fn regexp_pcre_habits(
    body: &str,
    start: usize,
    cx: Cx<'_>,
    dialect: Dialect,
    tokenized: bool,
    out: &mut Vec<Diagnostic>,
) {
    let chars: Vec<(usize, char)> = body.char_indices().collect();
    let (mut group, mut anchor, mut upper) = (None, None, None);
    let mut i = 0;
    while i < chars.len() {
        let (b, c) = chars[i];
        match c {
            '\\' => {
                // `\D`, `\S`, `\W` are classes, not letters.
                i += 2;
                continue;
            }
            '"' => {
                i += 1;
                while i < chars.len() && chars[i].1 != '"' {
                    upper = upper.or(chars[i].1.is_uppercase().then_some(chars[i].0));
                    i += 1;
                }
            }
            '[' => {
                // The first character after `[` or `[^` is a member even
                // when it is `]`.
                i += 1;
                if chars.get(i).is_some_and(|c| c.1 == '^') {
                    i += 1;
                }
                i += 1;
                while i < chars.len() && chars[i].1 != ']' {
                    if chars[i].1 == '\\' {
                        i += 1;
                    } else if chars[i].1.is_uppercase() {
                        upper = upper.or(Some(chars[i].0));
                    }
                    i += 1;
                }
            }
            '(' if chars.get(i + 1).is_some_and(|c| c.1 == '?') => group = group.or(Some(b)),
            '^' | '$' => anchor = anchor.or(Some((b, c))),
            c if c.is_uppercase() => upper = upper.or(Some(b)),
            _ => {}
        }
        i += 1;
    }
    let span = |b: usize, len: usize| cx.range(ByteSpan::new(start + b, start + b + len));
    // Graylog reports `(?…)` as `graylog_regex_unsupported`.
    if let Some(b) = group.filter(|_| dialect != Dialect::Graylog) {
        out.push(Diagnostic::warning(
            codes::LUCENE_REGEXP,
            "Lucene regular expressions have no `(?…)` groups or flags: `(?:` matches the text `?:` and `(?i)` the text `?i`; drop the `?…` part",
            span(b, 2),
        ));
    }
    if let Some((b, c)) = anchor {
        out.push(Diagnostic::warning(
            codes::LUCENE_REGEXP,
            format!(
                "Lucene regular expressions always match the whole term, so `{c}` is a literal character, not an anchor; drop it (or escape it as `\\{c}` to match the character)"
            ),
            span(b, 1),
        ));
    }
    if dialect == Dialect::CarbonBlack
        && tokenized
        && let Some(b) = upper
    {
        let mut d = Diagnostic::warning(
            codes::LUCENE_REGEXP,
            "Carbon Black matches regular expressions against lower-cased tokens on tokenized fields, so an upper-case letter never matches there",
            span(b, 1),
        );
        d.severity = Severity::Hint;
        out.push(d);
    }
}

/// Lucene text that reads like Kibana KQL. One sign can be a coincidence; two
/// different kinds of KQL syntax are a rule written for `language: kuery`.
// unproved(pending #5283)
fn looks_like_kuery(
    tree: &Tree,
    cx: Cx<'_>,
    dialect: Dialect,
    found: &[Diagnostic],
) -> Option<Diagnostic> {
    let source = cx.source;
    let root = tree.root();
    let mut signals: Vec<&str> = Vec::new();
    // A leading lower-case `not` is a term to Lucene, an operator to KQL.
    let top = root.first_child();
    let first = top.clone().map(|n| {
        if n.kind() == K::BooleanQuery {
            n.first_child().unwrap_or(n)
        } else {
            n
        }
    });
    let leading_not = first.filter(|n| {
        n.kind() == K::TermQuery
            && n.text(source).eq_ignore_ascii_case("not")
            && top.is_some_and(|n| n.kind() == K::BooleanQuery)
    });
    // One word is one signal: the finding on the leading `not` is not a second one.
    let leading_at = leading_not.as_ref().map(|n| cx.range(n.span()));
    if found
        .iter()
        .any(|d| d.code == codes::LUCENE_LOWERCASE_OPERATOR && Some(d.range) != leading_at)
    {
        signals.push("lower-case `and`/`or`/`not` operators");
    }
    if found.iter().any(|d| d.code == codes::LUCENE_KUERY_SYNTAX) {
        signals.push("`field >= value` ranges");
    }
    if leading_not.is_some() {
        signals.push("a leading `not`");
    }
    // Lucene rejects the text, and Kibana's KQL grammar accepts it.
    if tree.has_error() && opentide_kuery::parses(source) {
        signals.push("text only KQL parses");
    }
    signals.dedup();
    (signals.len() >= 2).then(|| {
        Diagnostic::warning(
            codes::LUCENE_LOOKS_LIKE_KUERY,
            format!(
                "this query reads like Kibana KQL ({}); {}",
                signals.join(", "),
                if matches!(dialect, Dialect::Esql { .. }) {
                    "`KQL()` takes a KQL query"
                } else {
                    "if it is an Elastic rule, set `language: kuery`"
                }
            ),
            cx.range(ByteSpan::new(0, source.len())),
        )
    })
}

/// What every check reads: the text and its line index (one per analysis,
/// so converting a span is a binary search, not a scan from the start).
#[derive(Clone, Copy)]
pub(crate) struct Cx<'a> {
    pub(crate) source: &'a str,
    pub(crate) lines: &'a LineIndex<'a>,
}

impl Cx<'_> {
    pub(crate) fn range(self, span: ByteSpan) -> Range {
        self.lines.range(span)
    }
}

fn highlight(spec: &HighlightSpec, root: &syntax::SyntaxNode, source: &str) -> Vec<HighlightToken> {
    let spans: Vec<(ByteSpan, &str)> = root
        .descendants_with_tokens()
        .inspect(|_| tree::count_visit())
        .filter_map(rowan::NodeOrToken::into_token)
        .filter_map(|t| {
            let r = t.text_range();
            Some((
                ByteSpan::new(usize::from(r.start()), usize::from(r.end())),
                capture(&t)?,
            ))
        })
        .collect();
    tokens_from_spans(spec, source, &spans).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::{Cx, EscapeFinding, escape_finding, regexp_pcre_habits};
    use crate::Dialect;
    use opentide_core::LineIndex;

    /// `regexp_body` hands the habit scan only bodies the regexp check found
    /// no syntax error in, so a quote or a class the body ends inside never
    /// reaches it there: the scan itself stops at the end all the same.
    #[test]
    fn the_habit_scan_stops_at_the_end_of_a_body_that_ends_inside_a_quote_or_a_class() {
        let scan = |body: &str| {
            let lines = LineIndex::new(body);
            let cx = Cx {
                source: body,
                lines: &lines,
            };
            let mut out = Vec::new();
            regexp_pcre_habits(body, 0, cx, Dialect::CarbonBlack, true, &mut out);
            out.iter()
                .map(|d| (d.severity, d.range.start.character))
                .collect::<Vec<_>>()
        };
        let hint = |at| vec![(opentide_core::Severity::Hint, at)];
        assert_eq!(scan("\"Ab"), hint(1));
        assert_eq!(scan("[aAb"), hint(2));
        assert_eq!(scan("[^aAb"), hint(3));
        assert_eq!(scan("[Ab"), vec![]);
        assert_eq!(scan("["), vec![]);
        assert_eq!(scan("[^"), vec![]);
        assert_eq!(scan("a["), vec![]);
        assert_eq!(scan("a\\"), vec![]);
    }

    /// The scan `escape_finding` replaced (#2926), as it read a value's
    /// text.
    fn reference(t: &str, phrase: bool) -> Option<EscapeFinding> {
        let bytes = t.as_bytes();
        let mut i = 0;
        while i + 1 < bytes.len() {
            if bytes[i] != b'\\' {
                i += 1;
                continue;
            }
            let next = bytes[i + 1];
            if next == b'u' {
                let hex = t.get(i + 2..i + 6).unwrap_or("");
                if hex.len() < 4 || !hex.chars().all(|c| c.is_ascii_hexdigit()) {
                    return Some(EscapeFinding::Unicode(i));
                }
            } else if phrase && next.is_ascii_alphanumeric() {
                return Some(EscapeFinding::Dropped(i, next));
            }
            i += 2;
        }
        (i + 1 == bytes.len() && bytes[i] == b'\\').then_some(EscapeFinding::Lone(i))
    }

    /// #2926: `escape_finding` (proved) against the scan it replaced, in a
    /// phrase and outside one, on every text of up to six characters of
    /// `\`, `u`, a hex digit, a letter that is none, a space and a
    /// two-byte character; each span is whole characters.
    #[test]
    fn escape_finding_is_the_scan_it_replaced() {
        let alphabet = ['\\', 'u', 'a', 'z', ' ', 'é'];
        let mut texts = vec![String::new()];
        let mut last = texts.clone();
        for _ in 0..6 {
            last = last
                .iter()
                .flat_map(|t| alphabet.iter().map(move |c| format!("{t}{c}")))
                .collect();
            texts.extend(last.iter().cloned());
        }
        for text in texts {
            for phrase in [false, true] {
                let found = escape_finding(&text, phrase);
                assert_eq!(found, reference(&text, phrase), "{text:?} {phrase}");
                let span = match found {
                    Some(EscapeFinding::Unicode(i) | EscapeFinding::Dropped(i, _)) => (i, i + 2),
                    Some(EscapeFinding::Lone(i)) => (i, i + 1),
                    None => continue,
                };
                assert!(text.get(span.0..span.1).is_some(), "{text:?}");
            }
        }
        // Four hex digits after `\u`, of each case.
        assert_eq!(escape_finding(r"a\u00e9", false), None);
        assert_eq!(escape_finding(r"a\u00E9", true), None);
        assert_eq!(
            escape_finding(r"a\u00g9", false),
            Some(EscapeFinding::Unicode(1))
        );
    }
}

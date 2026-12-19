//! The parser's one finding: `sigma_parse_error`, the first syntax error of a file.

use crate::syntax::{SyntaxKind, SyntaxNode, SyntaxToken};
use opentide_core::{ByteSpan, Diagnostic, LineIndex, codes};
use opentide_parse::{ErrorKind, SyntaxError};

/// The diagnostics of `source`'s syntax: the first syntax error as `sigma_parse_error`, and
/// nothing else. Advice on a tree that recovery rebuilt is noise, and pySigma reads nothing
/// past the first error either.
#[must_use]
pub fn syntax_diagnostics(source: &str) -> Vec<Diagnostic> {
    let (root, parse) = crate::parser::parse(source);
    let Some(error) = parse.errors.first() else {
        return Vec::new();
    };
    let (message, span) = describe(&root, error, source);
    vec![Diagnostic::error(
        codes::SIGMA_PARSE_ERROR,
        message,
        LineIndex::new(source).range(span),
    )]
}

/// The message and span of a syntax error: the token the parser stopped at, or the end of the
/// last one before it.
fn describe(root: &SyntaxNode, error: &SyntaxError, source: &str) -> (String, ByteSpan) {
    let at = usize::from(error.anchor(source.len()));
    let next = token_right_of(root, error.gap.end())
        .filter(|t| t.text_range().start() == error.gap.end() && !t.text_range().is_empty());
    let mut span = next.as_ref().map_or(ByteSpan::new(at, at), |t| {
        let range = t.text_range();
        ByteSpan::new(usize::from(range.start()), usize::from(range.end()))
    });
    // A condition that stops early ends on its own line: the error is on the last token of the
    // condition, not on the next key a line or more below it.
    let in_condition = error
        .within
        .iter()
        .any(|&k| SyntaxKind::from_raw(k) == SyntaxKind::CONDITION);
    let gap = source
        .get(usize::from(error.gap.start())..usize::from(error.gap.end()))
        .unwrap_or("");
    if in_condition
        && gap.contains('\n')
        && let Some(last) = token_ending_at(root, error.gap.start())
    {
        let range = last.text_range();
        span = ByteSpan::new(usize::from(range.start()), usize::from(range.end()));
    }
    let message = error.message.as_str();
    let shown = source.get(span.start..span.end).unwrap_or("");
    let shown = shown.lines().next().unwrap_or("");
    let text = if matches!(error.kind, ErrorKind::TooDeep { .. }) || shown.is_empty() {
        format!("Sigma syntax error: {message}")
    } else {
        format!("Sigma syntax error near `{shown}`: {message}")
    };
    (text, span)
}

/// `root.token_at_offset(offset).right_biased()` without the recursion: rowan's
/// `token_at_offset` descends once per tree level, and a file nested to the grammar's limit is
/// a tree thousands of levels deep.
fn token_right_of(root: &SyntaxNode, offset: rowan::TextSize) -> Option<SyntaxToken> {
    let mut found = None;
    for token in root
        .descendants_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
    {
        let range = token.text_range();
        if range.start() > offset {
            break;
        }
        if range.end() >= offset {
            found = Some(token);
        }
    }
    found
}

/// The last non-empty token that ends at `offset`.
fn token_ending_at(root: &SyntaxNode, offset: rowan::TextSize) -> Option<SyntaxToken> {
    let mut found = None;
    for token in root
        .descendants_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
    {
        let range = token.text_range();
        if range.start() >= offset {
            break;
        }
        if range.end() == offset && !range.is_empty() {
            found = Some(token);
        }
    }
    found
}

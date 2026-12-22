//! The parser's one finding: `sigma_parse_error`, the first syntax error of a file.
//!
//! Verus: out of scope (rule 2): the wording of the one parse finding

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
    vec![diagnostic(&root, error, source, &LineIndex::new(source))]
}

/// `error` as the `sigma_parse_error` diagnostic of a file.
pub(crate) fn diagnostic(
    root: &SyntaxNode,
    error: &SyntaxError,
    source: &str,
    lines: &LineIndex<'_>,
) -> Diagnostic {
    let (message, span) = describe(root, error, source);
    Diagnostic::error(codes::SIGMA_PARSE_ERROR, message, lines.range(span))
}

/// The byte offset a syntax error is reported at.
pub(crate) fn offset(error: &SyntaxError, source: &str) -> usize {
    usize::from(error.anchor(source.len()))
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

/// The last token before `offset`: the one that ends there, a syntax error's gap starting where
/// a token ends (the tokens tile the source, and an empty one is followed by a token that starts
/// where it does).
fn token_ending_at(root: &SyntaxNode, offset: rowan::TextSize) -> Option<SyntaxToken> {
    root.descendants_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
        .take_while(|token| token.text_range().start() < offset)
        .last()
}

/// The syntax errors a file's documents each report, and which documents are broken.
pub(crate) struct PerDocument<'e> {
    /// For each document of the file, in order, whether it has a syntax error.
    pub(crate) documents: Vec<bool>,
    /// The first error of each broken document, in order: its one diagnostic.
    pub(crate) errors: Vec<&'e SyntaxError>,
}

/// Assigns each syntax error to the document it falls in (a document runs from its first token
/// to the start of the next) and keeps the first of each: a document that does not parse gets
/// exactly one `sigma_parse_error` and no other check, the documents after it are still checked.
pub(crate) fn per_document<'e>(
    root: &SyntaxNode,
    errors: &'e [SyntaxError],
    source: &str,
) -> PerDocument<'e> {
    let starts: Vec<usize> = root
        .children()
        .filter(|n| n.kind() == SyntaxKind::DOCUMENT)
        .map(|n| usize::from(n.text_range().start()))
        .collect();
    let mut documents = vec![false; starts.len()];
    let mut first: Vec<&SyntaxError> = Vec::new();
    for error in errors {
        let at = offset(error, source);
        // The last document that starts at or before the error; a file's leading blanks and an
        // error before the first document belong to the first.
        let index = starts.partition_point(|&s| s <= at).saturating_sub(1);
        match documents.get_mut(index) {
            Some(broken) if !*broken => {
                *broken = true;
                first.push(error);
            }
            Some(_) => {}
            // No document at all: the error stands alone.
            None => {
                if first.is_empty() {
                    first.push(error);
                }
            }
        }
    }
    PerDocument {
        documents,
        errors: first,
    }
}

#[cfg(test)]
mod tests {
    use super::describe;

    /// The message of `source`'s first syntax error and the text it is at.
    fn first(source: &str) -> (String, &str) {
        let (root, parse) = crate::parser::parse(source);
        let error = parse.errors.first().expect("a syntax error");
        let (message, span) = describe(&root, error, source);
        (
            message,
            source.get(span.start..span.end).unwrap_or("<no text>"),
        )
    }

    #[test]
    fn an_error_is_at_the_token_the_parser_stopped_at() {
        assert_eq!(
            first("a: b\n]\n"),
            (
                "Sigma syntax error near `]`: expected a mapping key".to_owned(),
                "]"
            )
        );
        assert_eq!(
            first("a: 'x' y\n"),
            (
                "Sigma syntax error near `y`: unexpected content after a value on the same line"
                    .to_owned(),
                "y"
            )
        );
    }

    #[test]
    fn only_a_condition_keeps_its_error_on_its_own_line() {
        // Outside a condition the error is at the token after the line break.
        assert_eq!(
            first("a: [b\n\nc: d\n"),
            (
                "Sigma syntax error near `c`: expected `,` or `]`".to_owned(),
                "c"
            )
        );
        // In one it is at the condition's last token.
        assert_eq!(
            first("title: t\ndetection:\n  s:\n    a: b\n  condition: s and\nx: 1\n"),
            (
                "Sigma syntax error near `and`: expected a condition after `and`".to_owned(),
                "and"
            )
        );
    }

    #[test]
    fn an_error_at_the_end_of_the_file_names_no_token() {
        // The condition ends the file: no token follows where the parser stopped, and the one
        // before it is not where it stopped.
        assert_eq!(
            first("title: t\ndetection:\n  s:\n    a: b\n  condition: s and"),
            (
                "Sigma syntax error: expected a condition after `and`".to_owned(),
                ""
            )
        );
    }
}

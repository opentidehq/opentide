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

/// The message and span of a syntax error: the token the parser stopped at, or the end of the
/// last one before it.
pub(crate) fn describe(root: &SyntaxNode, error: &SyntaxError, source: &str) -> (String, ByteSpan) {
    let next =
        token_over(root, error.gap.end()).filter(|t| t.text_range().start() == error.gap.end());
    // A document that ends too early (an unclosed `[`) ends before the marker that follows it, as
    // it does before the end of the file: the marker is not what is wrong.
    let ended = next
        .as_ref()
        .is_some_and(|t| matches!(t.kind(), SyntaxKind::DOC_START | SyntaxKind::DOC_END));
    let next = next.filter(|_| !ended);
    let at = usize::from(if ended {
        error.gap.start()
    } else {
        error.anchor(source.len())
    });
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
        // A gap starts where a token ends: that token holds the byte before it.
        && let Some(last) = error
            .gap
            .start()
            .checked_sub(1.into())
            .and_then(|before| token_over(root, before))
    {
        let range = last.text_range();
        span = ByteSpan::new(usize::from(range.start()), usize::from(range.end()));
    }
    let message = error.message.as_str();
    // An escape YAML refuses is reported at the escape, not at the whole scalar that holds it.
    if let Some(token) = next.filter(|t| t.kind() == SyntaxKind::DQUOTED)
        && let Some((at, fault)) = crate::model::bad_escape(token.text())
        && fault.message() == message
    {
        let start = usize::from(token.text_range().start());
        span = ByteSpan::new(start + at.start, start + at.end);
    }
    let shown = source.get(span.start..span.end).unwrap_or("");
    let shown = shown.lines().next().unwrap_or("");
    let text = if matches!(error.kind, ErrorKind::TooDeep { .. }) || shown.is_empty() {
        format!("Sigma syntax error: {message}")
    } else {
        format!("Sigma syntax error near `{shown}`: {message}")
    };
    (text, span)
}

/// The token that holds the byte at `offset`; `None` at the end of the file. One binary search a
/// level, so the errors of a file of many broken documents do not each walk the file
/// (opentide#4491), and no recursion: rowan's `token_at_offset` recurses once a level, and a file
/// nested to the grammar's limit is a tree thousands of levels deep.
fn token_over(root: &SyntaxNode, offset: rowan::TextSize) -> Option<SyntaxToken> {
    let byte = rowan::TextRange::at(offset, 1.into());
    let mut node = root.clone();
    loop {
        #[cfg(test)]
        STEPS.set(STEPS.get() + 1);
        match node.child_or_token_at_range(byte)? {
            rowan::NodeOrToken::Node(child) => node = child,
            rowan::NodeOrToken::Token(token) => return Some(token),
        }
    }
}

#[cfg(test)]
thread_local! {
    /// The levels [`token_over`] went down on this thread.
    static STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The syntax errors a file's documents each report, and which documents are broken.
pub(crate) struct PerDocument<'e> {
    /// For each document of the file, in order, whether it has a syntax error; empty when none has.
    pub(crate) documents: Vec<bool>,
    /// The first error of each broken document, in order: its one diagnostic.
    pub(crate) errors: Vec<&'e SyntaxError>,
}

/// Assigns each syntax error to the document it falls in, and keeps the first of each: a document
/// that does not parse gets exactly one `sigma_parse_error` and no other check, the documents
/// after it are still checked.
///
/// A document runs from its first token to the start of the next. An error at the `---` that
/// starts the next one belongs to the document before, which ended too early (an unclosed `[`): a
/// marker is never itself an error.
pub(crate) fn per_document<'e>(
    root: &SyntaxNode,
    errors: &'e [SyntaxError],
    source: &str,
) -> PerDocument<'e> {
    if errors.is_empty() {
        // Nothing to place: no document is broken, however many there are.
        return PerDocument {
            documents: Vec::new(),
            errors: Vec::new(),
        };
    }
    // Where each document starts, and whether it does with its marker.
    let starts: Vec<(usize, bool)> = root
        .children()
        .filter(|n| n.kind() == SyntaxKind::DOCUMENT)
        .map(|n| {
            let marker = n
                .first_child_or_token()
                .is_some_and(|first| first.kind() == SyntaxKind::DOC_START);
            (usize::from(n.text_range().start()), marker)
        })
        .collect();
    let mut documents = vec![false; starts.len()];
    let mut first: Vec<&SyntaxError> = Vec::new();
    for error in errors {
        let at = usize::from(error.anchor(source.len()));
        // The last document that starts at or before the error; a file's leading blanks and an
        // error before the first document belong to the first.
        let index = starts
            .partition_point(|&(start, marker)| start < at || (start == at && !marker))
            .saturating_sub(1);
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
    use super::{STEPS, describe, per_document, token_over};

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
    fn a_byte_is_in_one_token() {
        let source = "a: 'é'\n---\n- [b, {c: d}]\n";
        let (root, _) = crate::parser::parse(source);
        for offset in 0..source.len() {
            let at = rowan::TextSize::try_from(offset).expect("a short text");
            let walked = root
                .descendants_with_tokens()
                .filter_map(rowan::NodeOrToken::into_token)
                .find(|t| t.text_range().contains(at));
            assert!(walked.is_some(), "{offset}");
            assert_eq!(token_over(&root, at), walked, "{offset}");
        }
        assert_eq!(token_over(&root, root.text_range().end()), None);
    }

    #[test]
    fn describing_each_documents_error_does_not_walk_the_file() {
        // An undefined alias, a refused escape, and a condition that stops early (two lookups).
        for broken in [
            "a: *q\n",
            "a: \"\\q\"\n",
            "detection:\n  s:\n    a: b\n  condition: s and\nx: 1\n",
        ] {
            let count = 200;
            let source = format!("{broken}---\n").repeat(count);
            let (root, parse) = crate::parser::parse(&source);
            let found = per_document(&root, &parse.errors, &source);
            assert_eq!(found.errors.len(), count, "{broken:?}");
            STEPS.set(0);
            for error in &found.errors {
                describe(&root, error, &source);
            }
            // At most two lookups an error, each a few levels deep whatever the file's length.
            assert!(STEPS.get() <= count * 2 * 12, "{broken:?}: {}", STEPS.get());
        }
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
    fn an_escape_yaml_refuses_is_reported_at_the_escape() {
        let unknown = "unknown escape in a double-quoted string (a backslash is written `\\\\`, or in single quotes)";
        let detection = |entry: &str| format!("title: t\ndetection:\n  s:\n    a: b\n{entry}\n");
        for (source, at, message) in [
            // A value, a key, a field key, an item and a flow collection's key.
            (r#"title: "a\qb""#.to_owned(), r"\q", unknown),
            (r#""ti\qtle": a"#.to_owned(), r"\q", unknown),
            (detection(r#"    "Image|\qre": b"#), r"\q", unknown),
            (r#"a: [b, "\é"]"#.to_owned(), r"\é", unknown),
            (r#"a: {"\'": b}"#.to_owned(), r"\'", unknown),
            // A condition, on its key's line and below it.
            (detection(r#"  condition: "s\q""#), r"\q", unknown),
            (detection("  condition:\n    \"s\\q\""), r"\q", unknown),
            (
                detection("  condition:\n    - s\n    - \"\\q\""),
                r"\q",
                unknown,
            ),
            // On a later line of the scalar, and after a good escape.
            (
                "title: \"a\n  \\x41 b\n  \\q c\"".to_owned(),
                r"\q",
                unknown,
            ),
            (
                r#"title: "\x4 b""#.to_owned(),
                r"\x4",
                "expected 2 hexadecimal digits after `\\x`",
            ),
            (
                r#"title: "\uD800""#.to_owned(),
                r"\uD800",
                "the escape's number is no Unicode character",
            ),
        ] {
            assert_eq!(
                first(&source),
                (format!("Sigma syntax error near `{at}`: {message}"), at),
                "{source}"
            );
            // Once, however many scalars the parse cuts.
            assert_eq!(crate::parser::parse(&source).1.errors.len(), 1, "{source}");
        }
        // One scalar's faults are one error, its first.
        let two = r#"title: "\q \w""#;
        assert_eq!(crate::parser::parse(two).1.errors.len(), 1);
        assert_eq!(first(two).1, r"\q");
        // Another error at such a scalar is still at the whole scalar.
        assert_eq!(first("a: 'x' \"\\q\"\n").1, "\"\\q\"");
        // No escape is read in a single-quoted, a plain or a block scalar.
        for source in [r"title: 'a\q'", r"title: a\q", "title: |\n  \"a\\q\"\n"] {
            assert!(crate::parser::parse(source).1.errors.is_empty(), "{source}");
        }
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

    /// Each document's syntax errors as `analyze` reports them: its line and message, and the
    /// lines of the other findings.
    fn reported(source: &str) -> Vec<(u32, String)> {
        crate::analyze(source, crate::Dialect::Standard)
            .diagnostics
            .into_iter()
            .map(|d| (d.range.start.line, format!("{}: {}", d.code, d.message)))
            .collect()
    }

    #[test]
    fn a_document_that_ends_too_early_keeps_its_error() {
        let rule =
            "title: b\nlogsource:\n  product: linux\ndetection:\n  s:\n    a: 1\n  condition: s\n";
        let sequence = "the flow sequence is never closed: missing `]`";
        let mapping = "the flow mapping is never closed: missing `}`";
        for (broken, line, message) in [
            ("a: [b\n", 0, sequence),
            ("a: [b,\n  c\n\n# why\n", 1, sequence),
            ("title: a\nlogsource: {product: linux\n", 1, mapping),
        ] {
            let expected = [(
                line,
                format!("sigma_parse_error: Sigma syntax error: {message}"),
            )];
            // At the end of the file, before the next document's marker, and before `...`.
            for after in [
                String::new(),
                format!("---\n{rule}"),
                format!("...\n---\n{rule}"),
                format!("...\n{rule}"),
            ] {
                let source = format!("{broken}{after}");
                assert_eq!(reported(&source), expected, "{source}");
            }
            // The document after a broken one is still checked, and so is one before it.
            let source = format!("{broken}---\n{}", rule.replace("title: b\n", ""));
            let found = reported(&source);
            assert_eq!(found.len(), 2, "{found:?}");
            assert_eq!(found[0], expected[0]);
            assert!(
                found[1].1.starts_with("sigma_missing_attribute"),
                "{found:?}"
            );
            let source = format!("{rule}---\n{broken}---\n{rule}");
            let found = reported(&source);
            assert_eq!(found.len(), 1, "{found:?}");
            assert_eq!(found[0].0, 8 + line, "{found:?}");
        }
        // A condition that stops early is its own document's too, at its last word.
        let early = rule.replace("condition: s\n", "condition: s and\n");
        assert_eq!(
            reported(&format!("{early}---\n{rule}")),
            [(
                6,
                "sigma_parse_error: Sigma syntax error near `and`: expected a condition after `and`"
                    .to_owned()
            )]
        );
        // An error at the first token of a document with no marker is that document's.
        assert_eq!(
            reported(&format!("{rule}...\n]\n---\n{rule}"))
                .iter()
                .map(|(line, _)| *line)
                .collect::<Vec<_>>(),
            [8]
        );
    }
}

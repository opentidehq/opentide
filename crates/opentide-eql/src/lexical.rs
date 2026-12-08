//! Checks that follow Elasticsearch's EQL lexer rather than the grammar:
//! nested block comments, and the expression-depth pre-scan's limit.

use opentide_core::ByteSpan;
use vstd::prelude::*;

verus! {

/// Depth limit of `EqlParser.MAX_EXPRESSION_DEPTH`.
pub const MAX_EXPRESSION_DEPTH: i64 = 250;

} // verus!

/// How Elasticsearch reads one `/* ... */` comment, when that differs from
/// the grammar's first-`*/` rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CommentFinding {
    /// Elasticsearch nests this comment; it ends later than the first `*/`.
    Nested(ByteSpan),
    /// Elasticsearch does not read a comment here: `/` and `*` become
    /// operator tokens, which no query can contain side by side.
    NotAComment(ByteSpan),
}

/// What a scan of the source finds about its block comments (the lexer itself ends a
/// comment where Elasticsearch's lexer does, nested ones too).
pub struct Prepared {
    pub comments: Vec<CommentFinding>,
}

pub fn prepare(source: &str) -> Prepared {
    use crate::cut;
    // `i` stops on ASCII bytes (quotes, backticks, `/`) or past a run that
    // ends on one: a char boundary.
    let bytes = source.as_bytes();
    let mut comments = Vec::new();
    // The lexer's scanner and its budget: a run of nested openers costs the source's length
    // times a constant, not its square (#2667).
    let mut fuel = crate::lexer::comment_fuel(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\'' => {
                // A `"""` string that does not close on its line is read as
                // the lexer reads it: a `"` string from its first quote.
                if bytes[i..].starts_with(b"\"\"\"")
                    && let Some(end) = raw_string_end(source, i)
                {
                    i = end;
                    continue;
                }
                // Unclosed, the quote is an error token and the lexer reads on
                // after it.
                i = quoted_end(bytes, i + 1, bytes[i]).unwrap_or(i + 1);
            }
            b'?' if matches!(bytes.get(i + 1), Some(b'"' | b'\'')) => {
                i = raw_string_at(bytes, i);
            }
            b'`' => {
                let mut j = i + 1;
                loop {
                    match bytes.get(j) {
                        None => return Prepared { comments },
                        Some(b'`') if bytes.get(j + 1) == Some(&b'`') => j += 2,
                        Some(b'`') => break,
                        Some(_) => j += 1,
                    }
                }
                i = j + 1;
            }
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                i = bytes[i..]
                    .iter()
                    .position(|&b| b == b'\n')
                    .map_or(bytes.len(), |n| i + n + 1);
            }
            b'/' if bytes.get(i + 1) == Some(&b'*') => {
                // The grammar ends a block comment at the first `*/`.
                let Some(first) = cut(source, i + 2, source.len())
                    .find("*/")
                    .map(|n| i + 2 + n + 2)
                else {
                    break;
                };
                if !cut(source, i + 2, first - 1).contains("/*") {
                    i = first;
                    continue;
                }
                // Past the fuel, the first `*/`'s end: no finding.
                match crate::lexer::es_comment_end(bytes, i, &mut fuel).0 {
                    Some(end) if end == first => i = first,
                    Some(end) => {
                        comments.push(CommentFinding::Nested(ByteSpan::new(i, end)));
                        i = end;
                    }
                    None => {
                        comments.push(CommentFinding::NotAComment(ByteSpan::new(i, i + 2)));
                        i = first;
                    }
                }
            }
            _ => i += 1,
        }
    }
    Prepared { comments }
}

/// End of a `"""` string: content runs to the first `"""` on the same line,
/// and up to two more `"` belong to the value.
fn raw_string_end(source: &str, start: usize) -> Option<usize> {
    // Past the opening `"""`.
    let rest = crate::cut(source, start + 3, source.len());
    let (content, _) = rest.split_once("\"\"\"")?;
    let close = content.len();
    if content.contains(['\r', '\n']) {
        return None;
    }
    let mut end = start + 3 + close + 3;
    for _ in 0..2 {
        if source.as_bytes().get(end) == Some(&b'"') {
            end += 1;
        }
    }
    Some(end)
}

/// End of a single-line quoted string whose body starts at `from`: the
/// lexer's own scan and rule (`opentide_parse::quoted_body` under
/// `lexer::DOUBLE` or `lexer::SINGLE`, #2914), so a backslash takes no line
/// feed here either.
fn quoted_end(bytes: &[u8], from: usize, quote: u8) -> Option<usize> {
    let rule = if quote == b'"' {
        crate::lexer::DOUBLE
    } else {
        crate::lexer::SINGLE
    };
    opentide_parse::quoted_body(bytes, from, rule, &mut Ghost::assume_new()).ok()
}

/// Where the lexer goes on after the `?` at `at` that a quote follows
/// (`lexer::scans::question_end`): a raw string ends at the first quote of its
/// kind that no backslash comes right before, a line break or the end stops
/// it, and then it ends at the last quote of its kind before the stop; with
/// none, the `?` is a token of its own (#2914).
fn raw_string_at(bytes: &[u8], at: usize) -> usize {
    let quote = bytes[at + 1];
    let rule = opentide_parse::QuoteRule {
        delim: quote,
        escape: opentide_parse::Escape::Prev,
        // A line feed and a carriage return: bits 0x0A and 0x0D.
        stops: opentide_parse::ByteSet(0x2400),
        unescaped: opentide_parse::ByteSet(0),
    };
    match opentide_parse::quoted_body(bytes, at + 2, rule, &mut Ghost::assume_new()) {
        Ok(end) => end,
        Err(stop) => bytes
            .get(at + 2..stop)
            .and_then(|body| body.iter().rposition(|&b| b == quote))
            .map_or(at + 1, |k| at + 2 + k + 1),
    }
}

/// [`crate::lexer::es_comment_end`] with a whole source's fuel: the tests' reading of one
/// comment.
#[cfg(test)]
fn es_comment_end(bytes: &[u8], start: usize) -> Option<usize> {
    crate::lexer::es_comment_end(bytes, start, &mut crate::lexer::comment_fuel(bytes.len())).0
}

#[cfg(test)]
mod tests {
    use super::*;

    fn end(src: &str) -> Option<&str> {
        let start = src.find("/*")?;
        es_comment_end(src.as_bytes(), start).map(|e| src.get(start..e).unwrap())
    }

    /// The comment scan reads strings as the lexer does (#2914): a backslash
    /// takes no line feed, so `"a\<LF>` is no string and the comment after it
    /// is one; and an unclosed string is an error the lexer reads on after, so
    /// a comment past it is read too.
    #[test]
    fn strings_end_where_the_lexer_ends_them() {
        let nested = |src: &str| {
            prepare(src)
                .comments
                .iter()
                .filter(|c| matches!(c, CommentFinding::Nested(_)))
                .count()
        };
        assert_eq!(nested("\"a\\\n/* x /* y */ z */\""), 1);
        assert_eq!(nested("'a\\\n/* x /* y */ z */'"), 1);
        assert_eq!(nested("\"a /* x /* y */ z */"), 1);
        // A `?` string is raw, as the lexer reads it (`scans::question_end`):
        // a backslash escapes nothing, a quote right after one does not close,
        // and with no close the string ends at its line's last quote.
        assert_eq!(nested("?\"a\\\\\"/* x /* y */ z */\""), 0);
        assert_eq!(nested("?\"a\\\" /* x /* y */ z */"), 1);
        assert_eq!(nested("?'a\\' /* x /* y */ z */"), 1);
        // No quote on the line: the `?` alone, then a `"` string.
        assert_eq!(nested("?\"a\n/* x /* y */ z */"), 1);
        // A string the lexer closes still hides what it holds.
        assert_eq!(nested("\"a\\\"/* x /* y */ z */\""), 0);
        assert_eq!(nested("\"a\\\r/* x /* y */ z */\""), 0);
    }

    /// Cases checked against the generated `EqlBaseLexer` (ANTLR 4.13).
    #[test]
    fn comment_extent_matches_the_elasticsearch_lexer() {
        assert_eq!(end("a /* x /* y */ z */ b"), Some("/* x /* y */ z */"));
        assert_eq!(end("a /* x /* y */ b"), Some("/* x /* y */"));
        assert_eq!(end("/* /* */ */ */ c"), Some("/* /* */ */"));
        assert_eq!(
            end("a /* x /* y /* z */ */ b"),
            Some("/* x /* y /* z */ */")
        );
        assert_eq!(end("a /*/**y/*/*y*/*/"), Some("/*/**y/*/*y*/"));
        assert_eq!(end("a /*xx /**//*/"), Some("/*xx /**//*/"));
        assert_eq!(end("a /* never closed"), None);
    }

    /// The second value says whether the end is Elasticsearch's (#2667):
    /// `false` past the fuel, where the end is the first `*/`.
    #[test]
    fn a_comment_s_end_says_whether_it_is_elasticsearch_s() {
        let text = b"/* a /* b */ c */";
        let end = |fuel: usize| crate::lexer::es_comment_end(text, 0, &mut { fuel });
        assert_eq!(end(1_000), (Some(text.len()), true));
        assert_eq!(end(0), (Some(12), false));
        let open = b"/* a";
        assert_eq!(
            crate::lexer::es_comment_end(open, 0, &mut 1_000),
            (None, true)
        );
    }

    #[test]
    fn nested_comments_are_found_with_their_elasticsearch_extent() {
        let src = "process where /* a /* b */ c */ true";
        let p = prepare(src);
        assert_eq!(
            p.comments,
            vec![CommentFinding::Nested(ByteSpan::new(14, 31))]
        );
        // Strings and backticks are not comments.
        let p = prepare("process where a == \"/* /* */\" and `/*` == 1");
        assert!(p.comments.is_empty());
    }
}

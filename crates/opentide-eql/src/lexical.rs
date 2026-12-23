//! Checks that follow Elasticsearch's EQL lexer rather than the grammar:
//! nested block comments, and the expression-depth pre-scan's limit.

use opentide_core::ByteSpan;
use vstd::prelude::*;

/// Depth limit of `EqlParser.MAX_EXPRESSION_DEPTH`.
#[verus_verify]
pub const MAX_EXPRESSION_DEPTH: i64 = 250;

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
    // The lexer's own string scans, memo and all (#2914).
    let mut strings = crate::lexer::StringScans::new();
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            // A string, a `"""` one too, and a `?` raw string. Unclosed, the
            // quote is an error token (a `?`, a token) and the lexer reads on
            // after it.
            b'"' | b'\'' | b'?' => i = strings.end(source, i).unwrap_or(i + 1),
            // A backtick-quoted name, the lexer's scan (#3202). Unclosed, the
            // backtick is an error token and the lexer reads on after it.
            b'`' => i = strings.name_end(source, i).unwrap_or(i + 1),
            // A line comment, to the line break: a LF or a CR, as the lexer's
            // `line_end` (#3209's review).
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                i = bytes[i..]
                    .iter()
                    .position(|&b| b == b'\n' || b == b'\r')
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

    /// `prepare` reads strings with the lexer's memoised scans, so a source
    /// of quotes that each start an unclosed string is read once, not once per
    /// quote (#2914): `"` and then `\"` on one line made every later `"` scan
    /// to the end. The count is the lexer's own (`scans::READS`): at least the
    /// line after the first opener (`"`, `'`, `?"`), which its scan reads
    /// once, and at most the lexer's proved bound.
    #[test]
    fn hostile_strings_are_read_once() {
        let n = 50_000;
        let sources = [
            format!("\"{}", "\\\"".repeat(n)),
            format!("'{}", "\\'".repeat(n)),
            format!("\"\"\"{}", "\\\"".repeat(n)),
            format!("?\"{}", "\\\"".repeat(n)),
            "\"\"\"\n".repeat(n),
        ];
        for source in sources {
            crate::lexer::scans::READS.with(|reads| reads.set(0));
            let _ = prepare(&source);
            let reads = crate::lexer::scans::READS.with(std::cell::Cell::get);
            assert!(
                (source.len() - 2..=21 * source.len() + 4096).contains(&reads),
                "{:?}: {reads} reads, {} bytes",
                source.get(..12),
                source.len()
            );
        }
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

    /// A comment is followed with 96 paths open (47 comments nested in it), and with one more
    /// level, whose opener makes 97, it is left to the grammar: the first `*/`.
    #[test]
    fn a_comment_is_elasticsearch_s_up_to_the_most_paths_followed() {
        for (nested, followed) in [(47, true), (48, false)] {
            let text = format!("/* {}a{}", "/* ".repeat(nested), " */".repeat(nested + 1));
            let end = if followed {
                text.len()
            } else {
                text.find("*/").unwrap() + 2
            };
            assert_eq!(
                crate::lexer::es_comment_end(text.as_bytes(), 0, &mut 1_000_000),
                (Some(end), followed),
                "{nested} nested"
            );
        }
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

    /// The nested comments of `src` as the lexer reads them: its block comments that end past the
    /// first `*/` after their opener (what `prepare` reports as `Nested`).
    fn lexer_nested(src: &str) -> Vec<(usize, usize)> {
        crate::lexer::lex(src)
            .iter()
            .filter_map(|l| {
                let kind = <crate::syntax::Lang as rowan::Language>::kind_from_raw(l.kind);
                let r = std::ops::Range::<usize>::from(l.range);
                if kind != crate::syntax::SyntaxKind::BLOCK_COMMENT {
                    return None;
                }
                let first = src
                    .get(r.start + 2..)?
                    .find("*/")
                    .map(|n| r.start + 2 + n + 2);
                (first != Some(r.end)).then_some((r.start, r.end))
            })
            .collect()
    }

    /// `prepare`'s nested comments of `src`.
    fn prepared_nested(src: &str) -> Vec<(usize, usize)> {
        prepare(src)
            .comments
            .iter()
            .filter_map(|c| match c {
                CommentFinding::Nested(span) => Some((span.start, span.end)),
                CommentFinding::NotAComment(_) => None,
            })
            .collect()
    }

    /// `prepare` ends a backtick-quoted name where the lexer does (#3202): an
    /// unclosed backtick is an error token the lexer reads on after, and a
    /// run of two backticks that nothing closes later ends the name one
    /// backtick before the run's end; before, `prepare` stopped reading at
    /// both, so a nested comment after them went unreported.
    #[test]
    fn backticks_end_where_the_lexer_ends_them() {
        for (src, nested) in [
            ("process where `a /* x /* y */ z */", 1),
            ("`a`` /* x /* y */ z */", 1),
            ("`a``` /* x /* y */ z */", 1),
            ("`` /* x /* y */ z */", 1),
            // Closed names still hide what they hold, doubled backticks and line breaks too.
            ("`a``b` /* x /* y */ z */", 1),
            ("`/* x /* y */ z */`", 0),
            ("`a\n/* x /* y */ z */`", 0),
            ("`a\r/* x /* y */ z */`", 0),
            ("`a`` /* x /* y */ z */`", 0),
        ] {
            assert_eq!(prepared_nested(src).len(), nested, "{src:?}");
            assert_eq!(prepared_nested(src), lexer_nested(src), "{src:?}");
        }
    }

    /// A line comment ends at a CR as at a LF, as the lexer ends it: the text
    /// after the CR is code (`prepare` read on to the next LF, so it missed
    /// the nested comment there; #3209's review).
    #[test]
    fn a_line_comment_ends_at_a_carriage_return() {
        for (src, nested) in [
            ("// x\r/* a /* b */ c */", 1),
            ("// x\r\n/* a /* b */ c */", 1),
            ("// x\n/* a /* b */ c */", 1),
            ("// x /* a /* b */ c */", 0),
        ] {
            assert_eq!(prepared_nested(src).len(), nested, "{src:?}");
            assert_eq!(prepared_nested(src), lexer_nested(src), "{src:?}");
        }
    }

    /// Every text of up to six pieces of backticks, quotes, comment openers
    /// and closers, line breaks (LF and CR) and words: `prepare` finds the
    /// nested comments the lexer reads (#3202, #2914).
    #[test]
    fn prepare_finds_the_nested_comments_the_lexer_reads() {
        const PIECES: [&str; 9] = ["`", "``", "a", "/*", "*/", "\n", "\r", "\"", "//"];
        let mut texts = vec![String::new()];
        let mut checked = 0;
        for _ in 0..6 {
            let mut next = Vec::with_capacity(texts.len() * PIECES.len());
            for text in &texts {
                for piece in PIECES {
                    let src = format!("{text}{piece}");
                    assert_eq!(prepared_nested(&src), lexer_nested(&src), "{src:?}");
                    checked += 1;
                    next.push(src);
                }
            }
            texts = next;
        }
        assert_eq!(checked, 597_870);
    }

    /// The backtick names are read through the lexer's scan, within its
    /// proved bound (#3202): the reads are at least half the source (a
    /// private loop, as before, reads none of the lexer's) and at most the
    /// bound. That the memo is reused is not what this shows: a name scan
    /// fails only when no backtick follows, so at most once per source, and a
    /// fresh memo per backtick would read the same.
    #[test]
    fn hostile_backticks_are_read_through_the_lexers_scan() {
        let n = 50_000;
        for source in [
            "`a".repeat(n),
            format!("`{}", "``".repeat(n)),
            "``a".repeat(n),
        ] {
            crate::lexer::scans::READS.with(|reads| reads.set(0));
            let _ = prepare(&source);
            let reads = crate::lexer::scans::READS.with(std::cell::Cell::get);
            // At least half the source: the names are read (75,000 to 100,000 here), and at most
            // the lexer's proved bound.
            assert!(
                (source.len() / 2..=21 * source.len() + 4096).contains(&reads),
                "{:?}: {reads} reads, {} bytes",
                source.get(..12),
                source.len()
            );
        }
    }
}

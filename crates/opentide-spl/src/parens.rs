//! A precise `spl_parse_error` message for unbalanced parentheses, which
//! Splunk rejects with "unbalanced parentheses" (opentidehq/language-server#135).
//!
//! The parser reports where it got stuck; this pass only rewrites that
//! diagnostic when the text has a `)` with no `(` or a `(` that is never
//! closed. It scans the text, not the tree, so it does not depend on how the
//! parse errors are positioned.

use opentide_core::{ByteSpan, Diagnostic, LineIndex, Range, codes};

use crate::scan::{NoClose, quote_scan};

/// Rewrite the syntax error that a stray `)` or an unclosed `(` caused.
// unproved(pending #5394)
pub(crate) fn refine(source: &str, lines: &LineIndex<'_>, diagnostics: &mut [Diagnostic]) {
    let parse_errors = || {
        diagnostics
            .iter()
            .enumerate()
            .filter(|(_, d)| d.code == codes::SPL_PARSE_ERROR)
    };
    // Most queries have none, and nothing to rewrite: their text is not read.
    if parse_errors().next().is_none() {
        return;
    }
    let Some((span, message)) = unbalanced(source) else {
        return;
    };
    let range = lines.range(span);
    // The error reported at the parenthesis itself, else the one around it.
    let target = parse_errors()
        .find(|(_, d)| d.range.start == range.start)
        .or_else(|| parse_errors().find(|(_, d)| covers(d.range, range)))
        .map(|(i, _)| i);
    if let Some(i) = target {
        diagnostics[i].message = message.to_string();
        diagnostics[i].range = range;
    }
}

fn covers(outer: Range, inner: Range) -> bool {
    let key = |p: opentide_core::Position| (p.line, p.character);
    key(outer.start) <= key(inner.start) && key(inner.end) <= key(outer.end)
}

/// The first `)` with no matching `(`, else the last `(` left open. Quoted
/// strings, comments, macros and the raw contents of `TERM(`, `CASE(` and
/// `PREFIX(` (which Splunk lets stay open) do not count.
// unproved(pending #5394)
fn unbalanced(source: &str) -> Option<(ByteSpan, &'static str)> {
    let bytes = source.as_bytes();
    // Each open `(` with the subsearch depth it was opened at.
    let mut open: Vec<(usize, usize)> = Vec::new();
    let mut depth = 0usize;
    // Whether a command's name comes next, outside any subsearch, and whether the last one's `where`
    // takes a search. Read once a stage, so that its blanks are not walked again at each `(`.
    let mut named = false;
    let mut clause = false;
    // The string scans' memo, over the whole text.
    let mut memo = NoClose::new(bytes, bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'[' => {
                depth += 1;
                i += 1;
            }
            b']' => {
                depth = depth.saturating_sub(1);
                i += 1;
            }
            // Splunk ends a stage at `|` whatever parentheses are open
            // (`TERM("x" | eval ...`), but not inside a subsearch's `[ ]`.
            b'|' => {
                if let Some(&(at, _)) = open.last().filter(|(_, d)| *d == depth) {
                    return Some(unclosed(at));
                }
                i += 1;
                if depth == 0 {
                    (named, clause) = (true, false);
                }
            }
            // A comment or a macro, by the lexer's rule (the shared scan); a backtick that is
            // neither is a stray character and hides nothing (#2840).
            b'`' => i = crate::hidden::skip_hidden_at(source, i, bytes.len()).unwrap_or(i + 1),
            b'"' => i = string_end(bytes, i, &mut memo),
            b'\'' if at_token_start(bytes, i) => i = string_end(bytes, i, &mut memo),
            b'(' => {
                let grouped = open.last().is_some_and(|(_, d)| *d == depth);
                let commas = grouped || depth == 0 && clause;
                if directive_before(source, i, commas) {
                    i = end_of_directive(bytes, i, &mut memo);
                } else {
                    open.push((i, depth));
                    i += 1;
                }
            }
            b')' => {
                if open.pop().is_none() {
                    return Some((
                        ByteSpan::new(i, i + 1),
                        "unbalanced parentheses: this ')' has no matching '('",
                    ));
                }
                i += 1;
            }
            byte => {
                if named && !byte.is_ascii_whitespace() {
                    (named, clause) = (false, searches_where(source, i));
                }
                i += 1;
            }
        }
    }
    open.pop().map(|(at, _)| unclosed(at))
}

fn unclosed(at: usize) -> (ByteSpan, &'static str) {
    (
        ByteSpan::new(at, at + 1),
        "unbalanced parentheses: this '(' is never closed",
    )
}

/// Where the walk goes on after the quote at `start`: the lexer's string
/// scan (the toolkit's quote kernel under `lexer::DOUBLE` or
/// `lexer::SINGLE`, #2916), through the walk's memo (`scan::quote_scan`,
/// proved). Closed, after its closing quote. A backslash that ends
/// the text leaves it unclosed, and the lexer reads on after the quote, so the walk
/// does too; the memo then answers every quote of its kind the scan stepped
/// over without reading, so a run of escaped quotes before that backslash is
/// read once, not once per quote. With no close before the end of the text,
/// the rest is the string, as before.
fn string_end(bytes: &[u8], start: usize, memo: &mut NoClose) -> usize {
    match quote_scan(bytes, start, memo) {
        Ok(end) => end,
        Err(stop) if stop < bytes.len() => start + 1,
        Err(_) => bytes.len(),
    }
}

/// A `'` opens a string only where a token starts (`'a b'`), not inside a
/// word (`don't`).
fn at_token_start(bytes: &[u8], i: usize) -> bool {
    i == 0
        || matches!(
            bytes[i - 1],
            b' ' | b'\t' | b'\n' | b'\r' | b'=' | b'(' | b',' | b'['
        )
}

/// Whether the command named at `from` is one whose `where` takes a search.
// unproved(pending #5394)
fn searches_where(source: &str, from: usize) -> bool {
    let word = source.get(from..).unwrap_or_default();
    ["tstats", "mstats", "inputlookup"].iter().any(|name| {
        word.get(..name.len())
            .is_some_and(|head| head.eq_ignore_ascii_case(name))
    })
}

/// `TERM(`, `CASE(` or `PREFIX(` right before the `(` at `paren`. After a comma it is one only where
/// `commas` says so, as in the lexer (`Modes::after_comma`).
// unproved(pending #5394)
fn directive_before(source: &str, paren: usize, commas: bool) -> bool {
    let head = &source.as_bytes()[..paren];
    ["TERM", "CASE", "PREFIX"].iter().any(|name| {
        head.ends_with(name.as_bytes()) && {
            let before = head.len() - name.len();
            before == 0
                || !is_word_byte(source.as_bytes()[before - 1])
                    && (commas || source.as_bytes()[before - 1] != b',')
        }
    })
}

fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'.'
}

/// The raw contents of a directive, as the grammar's `term_text`: up to the
/// closing `)` (consumed), or to a `|` when it is left open. It
/// starts at the directive's own `(`, which it steps over like any other byte. A backslash
/// escapes the byte after it; one that ends the text takes the end, which is then past it.
// unproved(pending #5394)
fn end_of_directive(bytes: &[u8], mut i: usize, memo: &mut NoClose) -> usize {
    while i < bytes.len() {
        match bytes[i] {
            b')' => return i + 1,
            b'"' => i = string_end(bytes, i, memo),
            b'|' => return i,
            // A backslash takes the byte after it, which is what the rest of the match would
            // have taken, unless it is one of `)`, `"`, `|` and `\`: then it is not read.
            b'\\' => i += 2,
            _ => i += 1,
        }
    }
    i
}

#[cfg(test)]
mod tests {
    use super::unbalanced;
    use crate::analyze;
    use crate::scan::NoClose;
    use opentide_core::codes;

    fn found(src: &str) -> Option<(usize, &'static str)> {
        unbalanced(src).map(|(span, message)| (span.start, message))
    }

    #[test]
    fn finds_the_stray_or_unclosed_parenthesis() {
        assert_eq!(found("index=a TERM(a)) AND b").map(|f| f.0), Some(15));
        assert_eq!(found("index=a (a OR b))").map(|f| f.0), Some(16));
        assert_eq!(
            found("index=a (a OR (b) | stats count").map(|f| f.0),
            Some(8)
        );
        assert!(
            found("index=a (a OR b))")
                .unwrap()
                .1
                .contains("no matching '('")
        );
        assert!(found("index=a (a OR b").unwrap().1.contains("never closed"));
        // A `|` ends the stage with the `(` still open, unless the `(` is
        // outside the subsearch the `|` is in.
        assert_eq!(found("index=a (b | eval x=1)").map(|f| f.0), Some(8));
        assert_eq!(found("index=a ([search b | fields x] OR c)"), None);
        assert_eq!(found("index=a TERM(x|y)").map(|f| f.0), Some(16));
    }

    #[test]
    fn strings_comments_macros_and_directives_do_not_count() {
        for src in [
            "index=a (a OR b)",
            "index=a x=\"(\" | rex \"(?<u>a\"",
            "index=a ```(``` b",
            "index=a `m(\"(\")` b",
            "index=a TERM(x b",
            "index=a TERM(\"a (b\" c",
            "index=a CASE(x | stats count",
            "index=a msg=don't (a)",
            "| eval x='(a' ",
            // A backslash takes a line feed too, as in the lexer: the first `)` is text.
            "index=a (x=\"a\\\n)\") c",
        ] {
            assert_eq!(found(src), None, "{src}");
        }
    }

    /// A `'` inside a word opens no string: the `)` after `don't` has no
    /// `(`, and a string read from that quote would hide it. At a token start
    /// the quote does open one, which hides the `)` the same way.
    #[test]
    fn a_quote_inside_a_word_opens_no_string() {
        assert_eq!(
            found("index=a msg=don't )"),
            Some((18, "unbalanced parentheses: this ')' has no matching '('"))
        );
        assert_eq!(
            found("index=a (don't"),
            Some((8, "unbalanced parentheses: this '(' is never closed"))
        );
        assert_eq!(found("index=a x='a )' b"), None);
        assert_eq!(found("index=a 'a )' b"), None);
    }

    /// A `]` closes the subsearch: the `|` after it is in the stage of the
    /// `(` before the subsearch, so it ends that stage with the `(` open. With
    /// the `]` ignored the walk would think it still inside the subsearch.
    #[test]
    fn a_closing_bracket_ends_the_subsearch_for_the_pipe_after_it() {
        let at = |query: &str| unbalanced(query).map(|(span, message)| (span.start, message));
        assert_eq!(
            at("index=a (x [search y] | stats count) z"),
            Some((8, "unbalanced parentheses: this '(' is never closed"))
        );
        // A `|` still inside the subsearch leaves the `(` before it alone.
        assert_eq!(at("index=a (x [search y | fields z] w) z"), None);
        // A `]` with no `[` does not take the depth below zero.
        assert_eq!(at("index=a ] (x | stats count) z").map(|f| f.0), Some(10));
    }

    /// The error a rewrite lands on is the one at the parenthesis, else the
    /// first parse error that covers it (starts at or before its start and
    /// ends at or after its end); one that stops short, starts after it or has
    /// another code is left as it is.
    #[test]
    fn the_rewrite_lands_on_the_error_that_covers_the_parenthesis() {
        use opentide_core::{Diagnostic, LineIndex, Position, Range};
        let source = "index=a (a OR b";
        let lines = LineIndex::new(source);
        let range = |from: u32, to: u32| Range {
            start: Position::new(0, from),
            end: Position::new(0, to),
        };
        let never_closed = "unbalanced parentheses: this '(' is never closed";
        let case = |code: &str, error: Range| {
            let mut found = [Diagnostic::error(code, "original", error)];
            super::refine(source, &lines, &mut found);
            let [d] = found;
            (d.message, d.range)
        };
        let parse = codes::SPL_PARSE_ERROR;
        // The parenthesis is bytes 8..9.
        for covering in [range(0, 15), range(8, 15), range(2, 9), range(8, 9)] {
            assert_eq!(
                case(parse, covering),
                (never_closed.to_owned(), range(8, 9)),
                "{covering:?}"
            );
        }
        for apart in [range(0, 5), range(2, 8), range(9, 15), range(10, 12)] {
            assert_eq!(
                case(parse, apart),
                ("original".to_owned(), apart),
                "{apart:?}"
            );
        }
        assert_eq!(
            case("other_code", range(0, 15)),
            ("original".to_owned(), range(0, 15))
        );
    }

    /// `TERM(`, `CASE(` and `PREFIX(` are directives only as a word of their
    /// own: after a letter, a digit, `_` or `.` they are the tail of another
    /// word, and the `(` opens a group. At the very start of the text they
    /// are a word of their own.
    #[test]
    fn a_directive_name_is_a_word_of_its_own() {
        let at = |query: &str| unbalanced(query).map(|(span, _)| span.start);
        assert_eq!(at("TERM(x"), None);
        assert_eq!(at("CASE(a b"), None);
        assert_eq!(at("PREFIX(a b"), None);
        assert_eq!(at("index=a TERM(x"), None);
        assert_eq!(at("index=a (TERM(x"), Some(8));
        for before in ["a", "Z", "7", "_", ".", "é"] {
            let query = format!("index=a {before}TERM(x");
            // `é` is not a word byte: it is two bytes, each past ASCII.
            let want = if before == "é" {
                None
            } else {
                Some(8 + before.len() + 4)
            };
            assert_eq!(at(&query), want, "{query}");
        }
        assert_eq!(at("index=a foo.CASE(x"), Some(16));
    }

    /// A directive's text goes on past white space, to its `)`, as Splunk reads it (#5313).
    #[test]
    fn a_directive_goes_on_past_white_space() {
        let at = |query: &str| unbalanced(query).map(|(span, _)| span.start);
        assert_eq!(at("index=a TERM(x )"), None);
        assert_eq!(at("index=a TERM(x y))"), Some(17));
        assert_eq!(at("index=a TERM(x\t)"), None);
        assert_eq!(at("index=a TERM(x\n)"), None);
        assert_eq!(at("index=a TERM(x)"), None);
        assert_eq!(at("index=a TERM(x | y)"), Some(18));
    }

    /// A backslash in a directive takes the byte after it: an escaped `)` does not close it,
    /// and what follows is read from there.
    #[test]
    fn a_backslash_in_a_directive_takes_the_next_byte() {
        let at = |query: &str| unbalanced(query).map(|(span, _)| span.start);
        // `\)` is text; the second `)` closes the directive, and the third has no `(`.
        assert_eq!(at("index=a TERM(x\\)) )"), Some(18));
        assert_eq!(at("index=a TERM(x\\))"), None);
        // Before a byte that is no punctuation it is a byte like another.
        assert_eq!(at("index=a TERM(x\\a) )"), Some(18));
        assert_eq!(at("index=a TERM(x\\é) )"), Some(19));
        // An escaped backslash does not escape the `)`.
        assert_eq!(at("index=a TERM(x\\\\) )"), Some(18));
        // A string in it hides a `)` and a `|`, as one anywhere does.
        assert_eq!(at("index=a TERM(\"a)b\") )"), Some(20));
        assert_eq!(at("index=a TERM(\"a)b\")"), None);
        assert_eq!(at("index=a TERM(\"a|b\" c | d) )"), Some(24));
        // Alone at the end of the text, it ends it.
        assert_eq!(at("index=a TERM(x\\"), None);
        // An escaped `|` does not end it.
        assert_eq!(at("index=a TERM(x\\|y)"), None);
    }

    /// After a comma, `TERM(` is a directive only where a search is read: in a group, and in the
    /// stage of `tstats`, `mstats` or `inputlookup` (`where` takes a search).
    #[test]
    fn a_directive_after_a_comma_is_one_in_the_where_of_a_search_command() {
        let at = |query: &str| unbalanced(query).map(|(span, _)| span.start);
        for command in [
            "tstats",
            "mstats",
            "inputlookup",
            "TSTATS",
            "Mstats",
            "inputLookup",
        ] {
            assert_eq!(
                at(&format!("index=a | {command} a,TERM(x")),
                None,
                "{command}"
            );
        }
        for command in ["stats", "tstat", "search", "input", "lookup"] {
            let query = format!("index=a | {command} a,TERM(x");
            assert_eq!(at(&query), Some(query.len() - 2), "{command}");
        }
        // The stage after it reads its own command.
        assert_eq!(at("index=a | tstats a | stats a,TERM(x"), Some(33));
    }

    #[test]
    fn the_syntax_error_names_the_parenthesis() {
        for (src, at, text) in [
            ("index=a TERM(a)) AND b", 15, "this ')' has no matching '('"),
            ("index=a | where x=1)", 19, "this ')' has no matching '('"),
            (
                "index=a (a OR b\n| stats count",
                8,
                "this '(' is never closed",
            ),
        ] {
            let errors: Vec<_> = analyze(src)
                .diagnostics
                .into_iter()
                .filter(|d| d.code == codes::SPL_PARSE_ERROR)
                .collect();
            assert!(
                errors
                    .iter()
                    .any(|d| d.message == format!("unbalanced parentheses: {text}")
                        && d.range.start.line == 0
                        && d.range.start.character == at),
                "{src}: {errors:?}"
            );
        }
    }

    #[test]
    fn balanced_queries_keep_their_message() {
        let errors: Vec<_> = analyze("index=a | rename a as")
            .diagnostics
            .into_iter()
            .filter(|d| d.code == codes::SPL_PARSE_ERROR)
            .collect();
        assert!(!errors.is_empty());
        assert!(
            errors.iter().all(|d| !d.message.contains("parentheses")),
            "{errors:?}"
        );
    }

    /// A backtick that opens no comment and no macro is a stray character to the lexer, and
    /// hides nothing: the parenthesis after it counts (#2840; the pass read it "to the next
    /// backtick", and an unclosed comment to the end of the text).
    #[test]
    fn a_stray_backtick_hides_no_parenthesis() {
        let at = |query: &str| unbalanced(query).map(|(span, _)| (span.start, span.end));
        assert_eq!(at("x=1 ``` )"), Some((8, 9)));
        assert_eq!(at("x=1 ` )"), Some((6, 7)));
        assert_eq!(at("x=1 `a b` )"), Some((10, 11)));
        assert_eq!(at("x ` ) y `"), Some((4, 5)));
        // A real macro and a closed comment still hide theirs.
        assert_eq!(at("x=1 `m(1)`"), None);
        assert_eq!(at("x=1 ```)```"), None);
        assert_eq!(at("x=1 `m` )"), Some((8, 9)));
        // The `)` after stray backticks closes the `(` before them, so nothing is unclosed (the
        // old reading hid it and reported the `(` as never closed).
        assert_eq!(at("( ` ) a b `"), None);
        assert_eq!(at("x ( ``` ) y"), None);
        // A `(` after a stray backtick is open all the same.
        assert_eq!(at("x ` ( y"), Some((4, 5)));
    }

    /// Where the walk goes on after a quote: after the closing quote, after the quote alone
    /// when a `\` that ends the text leaves it unclosed, the end when nothing closes it. A
    /// start inside a miss the memo holds is answered from it, without reading: a memo that
    /// lies shows it (the walk read each escaped quote's string again, #3180's review).
    #[test]
    fn string_end_reads_as_the_lexer_through_the_memo() {
        let end = |text: &[u8], start: usize| {
            super::string_end(text, start, &mut NoClose::new(text, text.len()))
        };
        assert_eq!(end(b"\"a\\\"b\" x", 0), 6);
        assert_eq!(end(b"'a' x", 0), 3);
        assert_eq!(end(b"\"a\\\nb\" x", 0), 6);
        assert_eq!(end(b"\"ab\\", 0), 1);
        assert_eq!(end(b"\"ab x", 0), 5);
        let text = b"\"a\" x";
        let mut lying = NoClose::with_misses(text, text.len(), (0, 2), (0, 0));
        assert_eq!(super::string_end(text, 0, &mut lying), 1);
        // One scan of `"` + `\"`... + `\` records every escaped quote as a miss.
        let text = b"\"\\\"\\\"\\";
        let mut memo = NoClose::new(text, text.len());
        assert_eq!(super::string_end(text, 0, &mut memo), 1);
        assert_eq!(memo.misses()[0], (0, 5));
        assert_eq!(super::string_end(text, 2, &mut memo), 3);
        assert_eq!(super::string_end(text, 4, &mut memo), 5);
    }

    #[test]
    fn parentheses_among_multi_byte_text() {
        let reported = |query: &str| {
            crate::analyze(query)
                .diagnostics
                .into_iter()
                .any(|d| d.message.starts_with("unbalanced parentheses"))
        };
        assert!(!reported(
            "index=é (😀 OR \"é(\") ```é ( 😀``` `é😀(` TERM(é😀"
        ));
        assert!(reported("index=é (😀 | stats count"));
        assert!(reported("index=é 😀)"));
    }
}

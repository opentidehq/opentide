//! Oracles: what a target checks, besides that nothing panics (#2767).
//!
//! A panic finds crashes. A wrong answer needs a statement of what a right
//! answer is, and these are the statements the engines make to everything above
//! them: the tree is the text, the tokens tile it, a range lies on characters,
//! the same input gives the same answer, the work grows with the input and no
//! faster, a fix applied twice is the fix applied once, and a secret planted in
//! an input does not come out.
//!
//! Each oracle **panics with what it saw** when its statement is false, and
//! returns when it holds, so a target calls it as it calls `assert!`. They know
//! no engine: a target hands them the answer it got (a tree printed as text, the
//! byte spans of its tokens, a closure). Each has a test that hands it a crafted
//! bad answer and expects the panic (`#[should_panic]` names the check).
//!
//! The precedents are the comparators of
//! `crates/opentide-lsp/tests/incremental_differential.rs` (an answer compared
//! to the answer of a different path), the work counters and the
//! `tests/linear_ranges.rs` guards (work counted, never timed), and ruff's
//! `ruff_parse_idempotency` (what the formatter writes must parse, and
//! formatting it again changes nothing).

use std::fmt::Debug;

use opentide_analysis::{AnalyzeRequest, LanguageId, MemoryWorkspace};
use opentide_core::{ByteSpan, Diagnostic, Range};

/// A byte of the text, shown for a failure message: at most 80 characters around
/// `offset`, so a failure on a megabyte is still one line.
fn around(text: &str, offset: usize) -> String {
    let at = text.floor_char_boundary(offset.min(text.len()));
    let from = text.floor_char_boundary(at.saturating_sub(40));
    let to = text.ceil_char_boundary((at + 40).min(text.len()));
    text.get(from..to)
        .unwrap_or_default()
        .escape_debug()
        .to_string()
}

/// The tree's text is the input: a lossless tree prints back every byte of its
/// source, trivia and errors included.
///
/// `tree` is the tree printed as text (rowan's `SyntaxNode::to_string`).
///
/// # Panics
/// When the two differ, naming the first byte where they do.
pub fn lossless(text: &str, tree: &str) {
    if text == tree {
        return;
    }
    let first = text
        .bytes()
        .zip(tree.bytes())
        .position(|(a, b)| a != b)
        .unwrap_or_else(|| text.len().min(tree.len()));
    panic!(
        "lossless: the tree is not the text ({} bytes against {}); they differ at byte {first}: text `{}`, tree `{}`",
        text.len(),
        tree.len(),
        around(text, first),
        around(tree, first),
    );
}

/// Whether tokens must cover every byte, or only keep their order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cover {
    /// Highlight tokens: only the parts of the text that mean something have
    /// one, so there may be gaps.
    Sparse,
    /// A lexer: every byte is in a token, so there is no gap.
    Whole,
}

/// The tokens are sorted, in bounds, on character boundaries, do not overlap,
/// and with [`Cover::Whole`] cover the text from its first byte to its last.
///
/// # Panics
/// On the first token that breaks one of these.
pub fn tokens_tile(text: &str, tokens: &[ByteSpan], cover: Cover) {
    let mut end = 0usize;
    for (index, token) in tokens.iter().enumerate() {
        assert!(
            token.start <= token.end,
            "tokens_tile: token {index} {token:?} ends before it starts"
        );
        assert!(
            token.end <= text.len(),
            "tokens_tile: token {index} {token:?} ends past the text ({} bytes)",
            text.len()
        );
        assert!(
            text.is_char_boundary(token.start) && text.is_char_boundary(token.end),
            "tokens_tile: token {index} {token:?} cuts a character, near `{}`",
            around(text, token.start)
        );
        assert!(
            token.start >= end,
            "tokens_tile: token {index} {token:?} starts before the one before it ends (at {end})"
        );
        if cover == Cover::Whole {
            assert!(
                token.start == end,
                "tokens_tile: bytes {end}..{} are in no token, near `{}`",
                token.start,
                around(text, end)
            );
        }
        end = token.end;
    }
    if cover == Cover::Whole {
        assert!(
            end == text.len(),
            "tokens_tile: bytes {end}..{} are in no token",
            text.len()
        );
    }
}

/// The length of `line` in UTF-16 units, the unit of an LSP column.
fn utf16_len(line: &str) -> usize {
    line.chars().map(char::len_utf16).sum()
}

/// Every range is a range of the text: both ends are positions in it (the line
/// exists, the column is within the line, on a character boundary in UTF-16:
/// not inside a surrogate pair), and the start is at or before the end.
/// Replaces the check that only the start line was in the text.
///
/// A column is UTF-16 units and a line ends at `\n`. The `\r` before it is a
/// character of the line, as the LSP counts it for a client that splits on `\n`.
///
/// # Panics
/// On the first range that breaks one of these.
pub fn ranges_valid(text: &str, ranges: &[Range]) {
    let lines: Vec<&str> = text.split('\n').collect();
    for (index, range) in ranges.iter().enumerate() {
        for (name, position) in [("start", range.start), ("end", range.end)] {
            let Some(line) = lines.get(position.line as usize) else {
                panic!(
                    "ranges_valid: range {index} {range:?}: its {name} is on line {}, and the text has {} lines",
                    position.line,
                    lines.len()
                );
            };
            let width = utf16_len(line);
            assert!(
                position.character as usize <= width,
                "ranges_valid: range {index} {range:?}: its {name} is at column {} of a line of {width} UTF-16 units: `{}`",
                position.character,
                line.escape_debug()
            );
            // A column on a character boundary: the units before it add up.
            let mut units = 0usize;
            let mut on_boundary = false;
            for ch in line.chars() {
                if units == position.character as usize {
                    on_boundary = true;
                    break;
                }
                units += ch.len_utf16();
            }
            assert!(
                on_boundary || units == position.character as usize,
                "ranges_valid: range {index} {range:?}: its {name} is inside a surrogate pair of `{}`",
                line.escape_debug()
            );
        }
        assert!(
            (range.start.line, range.start.character) <= (range.end.line, range.end.character),
            "ranges_valid: range {index} {range:?} ends before it starts"
        );
    }
}

/// Every span is in the text, starts at or before its end and lies on
/// character boundaries (the UTF-8 half of [`ranges_valid`], for the byte
/// spans engines keep).
///
/// # Panics
/// On the first span that is not.
pub fn spans_valid(text: &str, spans: &[ByteSpan]) {
    for (index, span) in spans.iter().enumerate() {
        assert!(
            span.start <= span.end,
            "spans_valid: span {index} {span:?} ends before it starts"
        );
        assert!(
            span.end <= text.len(),
            "spans_valid: span {index} {span:?} ends past the text ({} bytes)",
            text.len()
        );
        assert!(
            text.is_char_boundary(span.start) && text.is_char_boundary(span.end),
            "spans_valid: span {index} {span:?} cuts a character, near `{}`",
            around(text, span.start)
        );
    }
}

/// One input in [`SAMPLE`] has its answer asked for twice.
pub const SAMPLE: u32 = 16;

/// FNV-1a of `bytes`: how an oracle picks the inputs it spends more work on, a
/// function of the input alone, so a saved input behaves the same every run.
#[must_use]
pub fn fingerprint(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |hash, byte| {
        (hash ^ u64::from(*byte)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

/// Whether `key` is one of the inputs in [`SAMPLE`] that [`deterministic`] runs.
#[must_use]
pub fn sampled(key: &[u8]) -> bool {
    fingerprint(key).is_multiple_of(u64::from(SAMPLE))
}

/// The same input gives the same answer: `f` runs twice and the answers are
/// compared, on one input in [`SAMPLE`] (chosen from `key`, the input's bytes:
/// the second run doubles the work). Returns whether it ran.
///
/// A state kept from one call to the next (a cache with a wrong key, a counter
/// that leaks into an answer, an iteration order of a `HashMap`) is what this
/// finds.
///
/// # Panics
/// When the answers differ.
pub fn deterministic<T: PartialEq + Debug>(key: &[u8], mut f: impl FnMut() -> T) -> bool {
    if !sampled(key) {
        return false;
    }
    let first = f();
    let second = f();
    assert!(
        first == second,
        "deterministic: the same input gave two answers:\n first: {first:?}\nsecond: {second:?}"
    );
    true
}

/// A work counter's allowance: `count <= per_byte * n + fixed`.
#[derive(Clone, Copy, Debug)]
pub struct Budget {
    /// `c`: units of work allowed for each byte of input.
    pub per_byte: u64,
    /// `k`: units of work allowed to any input, however short.
    pub fixed: u64,
}

/// The work counters stay under `c·n + k`: `count` is what a counter read on
/// this thread grew by while `n` bytes were analyzed. Work is counted, never
/// timed, so a verdict is the same on every machine; a counter that grows with
/// the square of the input passes `c·n + k` for short inputs and fails it for
/// the long one the fuzzer finds.
///
/// The counters are thread-local, so the target calls this on the thread that
/// did the work, with the difference of one counter before and after.
///
/// # Panics
/// When `count` is over the allowance.
pub fn linear_work(what: &str, n: usize, count: u64, budget: Budget) {
    let allowed = budget
        .per_byte
        .saturating_mul(n as u64)
        .saturating_add(budget.fixed);
    assert!(
        count <= allowed,
        "linear_work: {what}: {count} units of work on {n} bytes, over the {allowed} that {}·n + {} allows",
        budget.per_byte,
        budget.fixed
    );
}

/// What a language target's counters may take, from the guards of the crates'
/// `tests/linear_ranges.rs` and `tests/parse_once.rs`: the analysis plus twelve
/// editor requests of the language target parse the text once each, and place no
/// finding by a scan of the text from its start (`scans_from_the_start`).
/// A bound is a bound of work, not a measure of it: it is the guards' own number
/// with room for the requests the target adds.
pub mod budgets {
    use super::Budget;

    /// `opentide_kql::inspect::parse_count`: a parse for the analysis, and one
    /// for each of the twelve requests (`tests/parse_once.rs`): constant in `n`.
    pub const KQL_PARSES: Budget = Budget {
        per_byte: 0,
        fixed: 13,
    };
    /// `opentide_esql::parse_count`: one a call of an entry point
    /// (`tests/entry_points.rs`), the same thirteen.
    pub const ESQL_PARSES: Budget = Budget {
        per_byte: 0,
        fixed: 13,
    };
    /// `opentide_eql::steps`: the steps of the analysis's inner loops. The guard
    /// of `tests/analysis_runs.rs` holds them to a constant for each byte.
    pub const EQL_STEPS: Budget = Budget {
        per_byte: 64,
        fixed: 4096,
    };
    /// `opentide_core::scans_from_the_start`: findings placed by a scan of the text
    /// from its start. The analysis installs a line table, so none (the guards
    /// of `tests/linear_ranges.rs` assert it for each language).
    pub const SCANS: Budget = Budget {
        per_byte: 0,
        fixed: 0,
    };
    /// The same for a Tide YAML file: the editor requests convert the offsets
    /// the target asks at (`position_to_offset` always scans), a constant
    /// number of scans whatever the text's size (16 on 166 bytes, 16 on 4537,
    /// #2774), so a bound of work in the requests, not in the text.
    pub const TIDE_SCANS: Budget = Budget {
        per_byte: 0,
        fixed: 32,
    };
    /// `opentide_spl::nested_scans` (debug builds): each level of a subsearch is
    /// scanned a bounded number of times (`tests/subsearch_depth.rs`).
    pub const SPL_NESTED: Budget = Budget {
        per_byte: 16,
        fixed: 256,
    };
}

/// `f` is idempotent on `x`: `f(f(x)) == f(x)`. A formatter and a fixer are:
/// what they write needs no more of them.
///
/// # Panics
/// When the second application changes the first's output.
pub fn idempotent<T: PartialEq + Debug>(f: impl Fn(&T) -> T, x: &T) {
    let once = f(x);
    let twice = f(&once);
    assert!(
        once == twice,
        "idempotent: applying it again changed the answer:\n  once: {once:?}\n twice: {twice:?}"
    );
}

/// The diagnostics of `text` that are syntax errors: the codes the engines name
/// `<language>_parse_error`.
#[must_use]
pub fn syntax_errors(language: LanguageId, text: &str) -> Vec<Diagnostic> {
    let host = MemoryWorkspace {
        files: vec![("/w/oracle.query".to_string(), text.to_string())],
    };
    opentide_analysis::analyze(
        &host,
        AnalyzeRequest {
            uri: "/w/oracle.query".to_string(),
            language,
            text: text.to_string(),
        },
    )
    .diagnostics
    .into_iter()
    .filter(|d| d.code.ends_with("_parse_error"))
    .collect()
}

/// What something wrote is a text of the language: it parses without a syntax
/// error. The check for a formatter, a fixer and a generator, which must write
/// what they read.
///
/// # Panics
/// When `text` has a syntax error.
pub fn reparses(language: LanguageId, text: &str) {
    let errors = syntax_errors(language, text);
    assert!(
        errors.is_empty(),
        "reparses: what was written does not parse as {language:?}: {}\nin `{}`",
        errors[0].message,
        text.escape_debug()
    );
}

/// An edit: the bytes of `before` it replaces, and what replaces them.
pub type Edit<'a> = (ByteSpan, &'a str);

/// `after` is `before` with `edits` applied, and nothing else changed: the
/// edits are in order, do not overlap, lie in `before` on character
/// boundaries, and outside them `after` is `before` byte for byte. What an
/// editor applies from a code action must change the places it names.
///
/// # Panics
/// On the first edit that is out of place, or the first byte outside the edits
/// that differs.
pub fn edits_in_spans(before: &str, edits: &[Edit<'_>], after: &str) {
    let mut rebuilt = String::with_capacity(after.len());
    let mut at = 0usize;
    for (index, (span, with)) in edits.iter().enumerate() {
        assert!(
            span.start >= at && span.start <= span.end && span.end <= before.len(),
            "edits_in_spans: edit {index} {span:?} is out of order, overlaps or leaves the text ({} bytes)",
            before.len()
        );
        assert!(
            before.is_char_boundary(span.start) && before.is_char_boundary(span.end),
            "edits_in_spans: edit {index} {span:?} cuts a character, near `{}`",
            around(before, span.start)
        );
        rebuilt.push_str(before.get(at..span.start).unwrap_or_default());
        rebuilt.push_str(with);
        at = span.end;
    }
    rebuilt.push_str(before.get(at..).unwrap_or_default());
    if rebuilt == after {
        return;
    }
    let first = rebuilt
        .bytes()
        .zip(after.bytes())
        .position(|(a, b)| a != b)
        .unwrap_or_else(|| rebuilt.len().min(after.len()));
    panic!(
        "edits_in_spans: the text changed outside its edits; at byte {first} the edits give `{}` and the answer `{}`",
        around(&rebuilt, first),
        around(after, first)
    );
}

/// What was rendered loads back as what it was: `load(render(x)) == x`. For a
/// model written to a file and read again, where nothing may be lost or added.
/// A render that loads as an error is a failure too.
///
/// # Panics
/// When the loaded value differs from `x`, or does not load.
pub fn round_trip<X: PartialEq + Debug, T: Debug, E: Debug>(
    load: impl Fn(&T) -> Result<X, E>,
    render: impl Fn(&X) -> T,
    x: &X,
) {
    let rendered = render(x);
    match load(&rendered) {
        Ok(back) => assert!(
            &back == x,
            "round_trip: it did not come back as it was:\n    was: {x:?}\n rendered: {rendered:?}\n    back: {back:?}"
        ),
        Err(error) => panic!(
            "round_trip: what it rendered does not load: {error:?}\n    was: {x:?}\n rendered: {rendered:?}"
        ),
    }
}

/// None of the planted secrets is in the output: a token put in an input where
/// a command reads credentials must not reach what it prints or writes. A
/// secret of fewer than 4 bytes is too common to mean anything and is ignored.
///
/// # Panics
/// On the first planted secret found, naming it by its position and length (the
/// failure message is a log: the secret itself is not repeated).
pub fn no_secret(planted: &[&str], output: &str) {
    for (index, secret) in planted.iter().enumerate() {
        if secret.len() < 4 {
            continue;
        }
        if let Some(at) = output.find(secret) {
            panic!(
                "no_secret: planted secret {index} ({} bytes) is in the output at byte {at}, near `{}`",
                secret.len(),
                around(output, at).replace(secret, "…")
            );
        }
    }
}

/// Two answers carry the same diagnostic codes, as many times each, in any
/// order: the comparator for two paths to one answer (the server that was told
/// of each change against a fresh one; a document analyzed whole against the
/// same in a workspace). Messages and ranges are for a finer oracle.
///
/// # Panics
/// When a code is in one answer more often than in the other.
pub fn same_codes(a: &[Diagnostic], b: &[Diagnostic]) {
    let mut left: Vec<&str> = a.iter().map(|d| d.code.as_str()).collect();
    let mut right: Vec<&str> = b.iter().map(|d| d.code.as_str()).collect();
    left.sort_unstable();
    right.sort_unstable();
    assert!(
        left == right,
        "same_codes: the two answers differ:\n  left: {left:?}\n right: {right:?}"
    );
}

#[cfg(test)]
mod tests {
    use opentide_core::{Position, Severity};

    use super::*;

    /// An input that [`sampled`] picks (`true`) or leaves (`false`).
    fn key_where(picked: bool) -> [u8; 4] {
        (0u32..4096)
            .map(u32::to_le_bytes)
            .find(|key| sampled(key) == picked)
            .unwrap_or_default()
    }

    fn span(start: usize, end: usize) -> ByteSpan {
        ByteSpan { start, end }
    }

    fn range(l1: u32, c1: u32, l2: u32, c2: u32) -> Range {
        Range::new(Position::new(l1, c1), Position::new(l2, c2))
    }

    fn diagnostic(code: &str) -> Diagnostic {
        Diagnostic {
            code: code.to_string(),
            severity: Severity::Error,
            message: String::new(),
            range: Range::point(0, 0),
            field_path: None,
            suggestion: None,
            object_uuid: None,
            object_type: None,
        }
    }

    #[test]
    fn lossless_accepts_the_same_text() {
        lossless("a | b é", "a | b é");
    }

    #[test]
    #[should_panic(expected = "lossless: the tree is not the text")]
    fn lossless_fires_on_a_tree_that_dropped_a_byte() {
        lossless("a | b", "a  b");
    }

    #[test]
    #[should_panic(expected = "lossless: the tree is not the text")]
    fn lossless_fires_on_a_tree_that_stops_early() {
        lossless("abc", "ab");
    }

    #[test]
    fn tokens_tile_accepts_a_sparse_and_a_whole_cover() {
        tokens_tile("a b", &[span(0, 1), span(2, 3)], Cover::Sparse);
        tokens_tile("a b", &[span(0, 1), span(1, 2), span(2, 3)], Cover::Whole);
        tokens_tile("", &[], Cover::Whole);
    }

    #[test]
    #[should_panic(expected = "tokens_tile: token 1")]
    fn tokens_tile_fires_on_overlap() {
        tokens_tile("abcd", &[span(0, 3), span(2, 4)], Cover::Sparse);
    }

    #[test]
    #[should_panic(expected = "tokens_tile: token 0")]
    fn tokens_tile_fires_on_a_token_past_the_text() {
        tokens_tile("ab", &[span(0, 3)], Cover::Sparse);
    }

    #[test]
    #[should_panic(expected = "cuts a character")]
    fn tokens_tile_fires_on_a_cut_character() {
        tokens_tile("é", &[span(0, 1)], Cover::Sparse);
    }

    #[test]
    #[should_panic(expected = "are in no token")]
    fn tokens_tile_fires_on_a_gap_when_the_cover_is_whole() {
        tokens_tile("abc", &[span(0, 1), span(2, 3)], Cover::Whole);
    }

    #[test]
    #[should_panic(expected = "are in no token")]
    fn tokens_tile_fires_on_a_missing_tail_when_the_cover_is_whole() {
        tokens_tile("abc", &[span(0, 2)], Cover::Whole);
    }

    #[test]
    fn ranges_valid_accepts_the_places_of_a_text() {
        // "a😀b\nc": the emoji is two UTF-16 units, so line 0 is 4 wide.
        let text = "a😀b\nc";
        ranges_valid(
            text,
            &[
                range(0, 0, 0, 4),
                range(0, 1, 0, 3),
                range(1, 0, 1, 1),
                range(0, 4, 1, 0),
            ],
        );
        ranges_valid("", &[range(0, 0, 0, 0)]);
    }

    #[test]
    #[should_panic(expected = "line 3")]
    fn ranges_valid_fires_on_a_line_past_the_text() {
        ranges_valid("a\nb", &[range(0, 0, 3, 0)]);
    }

    #[test]
    #[should_panic(expected = "column 5")]
    fn ranges_valid_fires_on_a_column_past_its_line() {
        // The old check looked at the start line only; this is the end.
        ranges_valid("abc\nd", &[range(0, 0, 0, 5)]);
    }

    #[test]
    #[should_panic(expected = "inside a surrogate pair")]
    fn ranges_valid_fires_on_a_column_inside_a_surrogate_pair() {
        ranges_valid("a😀b", &[range(0, 2, 0, 3)]);
    }

    #[test]
    #[should_panic(expected = "ends before it starts")]
    fn ranges_valid_fires_on_a_reversed_range() {
        ranges_valid("abc", &[range(0, 2, 0, 1)]);
    }

    #[test]
    #[should_panic(expected = "ends before it starts")]
    fn ranges_valid_fires_on_a_range_whose_end_is_on_an_earlier_line() {
        ranges_valid("abc\ndef", &[range(1, 0, 0, 3)]);
    }

    #[test]
    fn spans_valid_accepts_spans_on_boundaries() {
        spans_valid("é!", &[span(0, 2), span(2, 3), span(1 + 1, 2)]);
    }

    #[test]
    #[should_panic(expected = "cuts a character")]
    fn spans_valid_fires_on_a_cut_character() {
        spans_valid("é!", &[span(1, 2)]);
    }

    #[test]
    #[should_panic(expected = "ends past the text")]
    fn spans_valid_fires_past_the_text() {
        spans_valid("ab", &[span(1, 3)]);
    }

    #[test]
    #[should_panic(expected = "ends before it starts")]
    fn spans_valid_fires_on_a_reversed_span() {
        spans_valid("abc", &[span(2, 1)]);
    }

    #[test]
    fn deterministic_runs_on_one_input_in_sixteen() {
        let ran = (0u32..4096)
            .filter(|n| deterministic(&n.to_le_bytes(), || 1))
            .count();
        // FNV's spread is even enough: 256 expected.
        assert!((128..=384).contains(&ran), "{ran} of 4096");
        // A function of the input: the same one every time.
        let key = key_where(true);
        assert!(deterministic(&key, || 1));
        assert!(deterministic(&key, || 1));
    }

    #[test]
    fn deterministic_does_not_call_f_on_the_other_inputs() {
        let key = key_where(false);
        let mut calls = 0;
        assert!(!deterministic(&key, || {
            calls += 1;
            calls
        }));
        assert_eq!(calls, 0);
    }

    #[test]
    #[should_panic(expected = "deterministic: the same input gave two answers")]
    fn deterministic_fires_on_a_function_with_a_memory() {
        let key = key_where(true);
        let mut calls = 0;
        deterministic(&key, || {
            calls += 1;
            calls
        });
    }

    #[test]
    fn linear_work_accepts_work_under_the_line() {
        let budget = Budget {
            per_byte: 2,
            fixed: 10,
        };
        linear_work("steps", 100, 210, budget);
        linear_work("steps", 0, 10, budget);
    }

    #[test]
    #[should_panic(expected = "linear_work: steps: 211 units of work on 100 bytes")]
    fn linear_work_fires_on_work_over_the_line() {
        linear_work(
            "steps",
            100,
            211,
            Budget {
                per_byte: 2,
                fixed: 10,
            },
        );
    }

    #[test]
    #[should_panic(expected = "linear_work: scans")]
    fn linear_work_fires_on_quadratic_work_at_a_length_the_line_does_not_cover() {
        // c·n + k = 8·n + 64 holds for n = 8 (64 <= 128) and fails at n = 100.
        let budget = Budget {
            per_byte: 8,
            fixed: 64,
        };
        linear_work("scans", 8, 8 * 8, budget);
        linear_work("scans", 100, 100 * 100, budget);
    }

    #[test]
    fn idempotent_accepts_a_function_that_settles() {
        idempotent(|s: &String| s.trim().to_string(), &"  x ".to_string());
    }

    #[test]
    #[should_panic(expected = "idempotent: applying it again changed the answer")]
    fn idempotent_fires_on_a_function_that_keeps_changing_it() {
        idempotent(|s: &String| format!("{s}!"), &"x".to_string());
    }

    #[test]
    fn reparses_accepts_a_query_that_parses() {
        reparses(LanguageId::Kql, "Event | where Id == 4688");
    }

    #[test]
    #[should_panic(expected = "reparses: what was written does not parse")]
    fn reparses_fires_on_a_query_that_does_not() {
        reparses(LanguageId::Kql, "Event | where | | ((");
    }

    #[test]
    fn edits_in_spans_accepts_the_edits_applied() {
        edits_in_spans(
            "a=1; b=2; c=3",
            &[(span(2, 3), "10"), (span(12, 13), "")],
            "a=10; b=2; c=",
        );
        edits_in_spans("é", &[], "é");
    }

    #[test]
    #[should_panic(expected = "the text changed outside its edits")]
    fn edits_in_spans_fires_on_a_change_outside_the_edits() {
        edits_in_spans("a=1; b=2", &[(span(2, 3), "10")], "a=10; b=3");
    }

    #[test]
    #[should_panic(expected = "out of order")]
    fn edits_in_spans_fires_on_overlapping_edits() {
        edits_in_spans("abcdef", &[(span(0, 3), "x"), (span(2, 4), "y")], "xy");
    }

    #[test]
    #[should_panic(expected = "cuts a character")]
    fn edits_in_spans_fires_on_an_edit_inside_a_character() {
        edits_in_spans("é", &[(span(1, 2), "x")], "x");
    }

    #[test]
    fn round_trip_accepts_a_value_that_comes_back() {
        round_trip(|s: &String| s.parse::<u32>(), |n: &u32| n.to_string(), &42);
    }

    #[test]
    #[should_panic(expected = "round_trip: it did not come back as it was")]
    fn round_trip_fires_on_a_value_that_comes_back_changed() {
        round_trip(
            |s: &String| s.parse::<u32>().map(|n| n + 1),
            |n: &u32| n.to_string(),
            &42,
        );
    }

    #[test]
    #[should_panic(expected = "round_trip: what it rendered does not load")]
    fn round_trip_fires_on_a_render_that_does_not_load() {
        round_trip(
            |s: &String| s.parse::<u32>(),
            |_: &u32| "forty-two".to_string(),
            &42,
        );
    }

    #[test]
    fn no_secret_accepts_an_output_without_the_secrets() {
        no_secret(&["hunter2-token"], "logged in as someone");
        // Too short to mean anything.
        no_secret(&["ab"], "abab");
    }

    #[test]
    #[should_panic(expected = "no_secret: planted secret 1")]
    fn no_secret_fires_on_a_secret_in_the_output_and_does_not_repeat_it() {
        let result = std::panic::catch_unwind(|| {
            no_secret(
                &["unrelated", "sk-live-1234"],
                "Authorization: sk-live-1234",
            );
        });
        let message = result
            .err()
            .and_then(|e| e.downcast_ref::<String>().cloned())
            .unwrap_or_default();
        assert!(!message.contains("sk-live-1234"), "{message}");
        panic!("{message}");
    }

    #[test]
    fn same_codes_ignores_the_order() {
        same_codes(
            &[diagnostic("a"), diagnostic("b"), diagnostic("a")],
            &[diagnostic("a"), diagnostic("a"), diagnostic("b")],
        );
    }

    #[test]
    #[should_panic(expected = "same_codes: the two answers differ")]
    fn same_codes_fires_on_a_missing_repeat() {
        same_codes(
            &[diagnostic("a"), diagnostic("a")],
            &[diagnostic("a"), diagnostic("b")],
        );
    }
}

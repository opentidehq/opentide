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

use crate::known;

/// `assert!` for an `$code` check: when the statement is false it fails
/// with the message, unless the running target has a `[[class]]` row for the
/// code (`known::fail`), and then it returns, as a tolerated failure goes on.
macro_rules! check {
    ($code:literal, $cond:expr, $($arg:tt)+) => {
        if !$cond {
            known::fail($code, &format!($($arg)+));
            return;
        }
    };
}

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
    known::fail(
        "lossless",
        &format!(
            "lossless: the tree is not the text ({} bytes against {}); they differ at byte {first}: text `{}`, tree `{}`",
            text.len(),
            tree.len(),
            around(text, first),
            around(tree, first),
        ),
    );
}

/// Whether tokens must cover every byte, or only keep their order. `Whole` is the
/// promise of every language's lexer (`targets/lang.rs`, `lexeme_spans`).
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
        check!(
            "tokens_tile",
            token.start <= token.end,
            "tokens_tile: token {index} {token:?} ends before it starts"
        );
        check!(
            "tokens_tile",
            token.end <= text.len(),
            "tokens_tile: token {index} {token:?} ends past the text ({} bytes)",
            text.len()
        );
        check!(
            "tokens_tile",
            text.is_char_boundary(token.start) && text.is_char_boundary(token.end),
            "tokens_tile: token {index} {token:?} cuts a character, near `{}`",
            around(text, token.start)
        );
        check!(
            "tokens_tile",
            token.start >= end,
            "tokens_tile: token {index} {token:?} starts before the one before it ends (at {end})"
        );
        if cover == Cover::Whole {
            check!(
                "tokens_tile",
                token.start == end,
                "tokens_tile: bytes {end}..{} are in no token, near `{}`",
                token.start,
                around(text, end)
            );
        }
        end = token.end;
    }
    if cover == Cover::Whole {
        check!(
            "tokens_tile",
            end == text.len(),
            "tokens_tile: bytes {end}..{} are in no token",
            text.len()
        );
    }
}

/// The length of `line` in UTF-16 units, the unit of an LSP column.
/// A line's columns in UTF-16 units, read once however many ranges are on it: a
/// walk of the line for each was quadratic in a long line's ranges, seconds on
/// a line of a few thousand tokens under the fuzzer's instrumentation (#5465).
struct Columns {
    width: usize,
    /// The columns inside a surrogate pair, ascending.
    inside: Vec<usize>,
}

impl Columns {
    fn of(line: &str) -> Self {
        let mut width = 0;
        let mut inside = Vec::new();
        for ch in line.chars() {
            if ch.len_utf16() == 2 {
                inside.push(width + 1);
            }
            width += ch.len_utf16();
        }
        Columns { width, inside }
    }
}

/// The byte ranges of `text`'s lines without their breaks, by LSP 3.17: a line
/// ends at `\n`, at `\r\n` (one break) or at a lone `\r`; the last line has no
/// break (and is empty after a final one). A reference read a byte at a time,
/// apart from the code under test.
#[must_use]
pub fn lsp_line_ranges(text: &str) -> Vec<(usize, usize)> {
    let bytes = text.as_bytes();
    let (mut ranges, mut start, mut at) = (Vec::new(), 0, 0);
    while at < bytes.len() {
        match bytes[at] {
            b'\n' => {
                ranges.push((start, at));
                at += 1;
                start = at;
            }
            b'\r' => {
                ranges.push((start, at));
                at += if bytes.get(at + 1) == Some(&b'\n') {
                    2
                } else {
                    1
                };
                start = at;
            }
            _ => at += 1,
        }
    }
    ranges.push((start, bytes.len()));
    ranges
}

/// The lines of `text` as [`lsp_line_ranges`] reads them.
#[must_use]
pub fn lsp_lines(text: &str) -> Vec<&str> {
    lsp_line_ranges(text)
        .into_iter()
        .map(|(start, end)| text.get(start..end).unwrap_or_default())
        .collect()
}

/// Every range is a range of the text: both ends are positions in it (the line
/// exists, the column is within the line, on a character boundary in UTF-16:
/// not inside a surrogate pair), and the start is at or before the end.
/// Replaces the check that only the start line was in the text.
///
/// A column is UTF-16 units and a line ends at `\n`, at `\r\n` (one break) or at
/// a lone `\r`, as LSP 3.17 reads it (#2849): a column past a line's content is
/// no position.
///
/// # Panics
/// On the first range that breaks one of these.
pub fn ranges_valid(text: &str, ranges: &[Range]) {
    let lines = lsp_lines(text);
    let mut columns: Vec<Option<Columns>> = lines.iter().map(|_| None).collect();
    for (index, range) in ranges.iter().enumerate() {
        for (name, position) in [("start", range.start), ("end", range.end)] {
            let at = position.line as usize;
            let (Some(line), Some(read)) = (lines.get(at), columns.get_mut(at)) else {
                known::fail(
                    "ranges_valid",
                    &format!(
                        "ranges_valid: range {index} {range:?}: its {name} is on line {}, and the text has {} lines",
                        position.line,
                        lines.len()
                    ),
                );
                return;
            };
            let read = read.get_or_insert_with(|| Columns::of(line));
            let width = read.width;
            check!(
                "ranges_valid",
                position.character as usize <= width,
                "ranges_valid: range {index} {range:?}: its {name} is at column {} of a line of {width} UTF-16 units: `{}`",
                position.character,
                line.escape_debug()
            );
            // A column on a character boundary.
            check!(
                "ranges_valid",
                read.inside
                    .binary_search(&(position.character as usize))
                    .is_err(),
                "ranges_valid: range {index} {range:?}: its {name} is inside a surrogate pair of `{}`",
                line.escape_debug()
            );
        }
        check!(
            "ranges_valid",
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
        check!(
            "spans_valid",
            span.start <= span.end,
            "spans_valid: span {index} {span:?} ends before it starts"
        );
        check!(
            "spans_valid",
            span.end <= text.len(),
            "spans_valid: span {index} {span:?} ends past the text ({} bytes)",
            text.len()
        );
        check!(
            "spans_valid",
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
    // FNV-1a's low four bits depend only on each byte's low four, so the hash is
    // mixed (splitmix64's finalizer) before it is cut: a case flip, which changes
    // only a letter's high nibble, can change the choice.
    let mut z = fingerprint(key);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^= z >> 31;
    // The empty input has no bytes to hash: it is always one of the sample.
    key.is_empty() || z.is_multiple_of(u64::from(SAMPLE))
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
    if first != second {
        known::fail(
            "deterministic",
            &format!(
                "deterministic: the same input gave two answers:\n first: {first:?}\n second: {second:?}"
            ),
        );
    }
    true
}

/// A work counter's allowance: `count <= per_kib * n / 1024 + fixed`. The slope is for a
/// KiB so that it can be under 1 a byte (SPL's is a quarter).
#[derive(Clone, Copy, Debug)]
pub struct Budget {
    /// `c`: units of work allowed for each KiB of input.
    pub per_kib: u64,
    /// `k`: units of work allowed to any input, however short.
    pub fixed: u64,
}

impl Budget {
    /// The units of work allowed to `n` bytes.
    #[must_use]
    pub const fn allowed(self, n: usize) -> u64 {
        (self.per_kib.saturating_mul(n as u64) / 1024).saturating_add(self.fixed)
    }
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
    let allowed = budget.allowed(n);
    check!(
        "linear_work",
        count <= allowed,
        "linear_work: {what}: {count} units of work on {n} bytes, over the {allowed} that {}/1024·n + {} allows",
        budget.per_kib,
        budget.fixed
    );
}

/// What a language target's counters may take. The two that vary with the input (EQL's steps,
/// SPL's nested scans) are **measured** by `tests/budgets.rs`: an n-sweep over the worst shapes
/// the language crates' guards use (`analysis_runs.rs`, `long_runs.rs`, `subsearch_depth.rs`,
/// `many_findings.rs`, `linear_ranges.rs`) and the replay's inputs, of 1 byte to 8 KiB by powers
/// of two, and to 64 KiB for the shape that costs most. A measurement is the most work of the
/// phases the target holds to its budget that matter (`targets::lang::measured_work`: the
/// analysis, hover, completion and signature help at the two inner offsets, the whole-document
/// requests). The test fails when a counter passes its budget, when a budget is more than twice
/// the sweep's worst case, and when a shape's work grows faster than its size from 4 KiB up
/// (twice the bytes, at most 2.5 times the work: a quadratic of any constant, which the budget's
/// room for the worst shape lets through; EQL's n·log n shapes grow 1.05 to 1.16 times linear
/// for a doubling, so none is exempt). Re-measure
/// with `cargo test -p opentide-fuzz --test budgets print_sweep -- --ignored --nocapture`
/// (`OPENTIDE_SWEEP_FULL=1` takes every shape to 64 KiB, slowly).
///
/// - KQL, ES|QL: the replay corpus took at most 2 and 1 parses
///   (`tests/parse_once.rs`, `tests/entry_points.rs` hold one parse a text).
/// - Scans from the start: none (`tests/linear_ranges.rs`).
pub mod budgets {
    use super::Budget;

    /// `opentide_kql::inspect::parse_count`.
    pub const KQL_PARSES: Budget = Budget {
        per_kib: 0,
        fixed: 4,
    };
    /// `opentide_esql::parse_count`.
    pub const ESQL_PARSES: Budget = Budget {
        per_kib: 0,
        fixed: 2,
    };
    /// `opentide_eql::steps`.
    ///
    /// Measured (21 shapes, 1 B to 8 KiB, and 64 KiB for the worst): most shapes take 0.2 to 6.4
    /// steps a byte, flat from 1 KiB. Four grow by a constant for each doubling of the text,
    /// which is n·log n, by design: each problem's token is found by a binary search. The worst
    /// is a call with empty arguments, `foo(, , , a)`: 22 steps a byte at 1 KiB, 35 at 64 KiB,
    /// 2,282,224 steps on 65,536 bytes. The worst short text is 1,024 nested `(`, 48,735 steps
    /// (48 a byte). The replay's 63 inputs took at most 187 steps on 538 bytes.
    ///
    /// Fit: `c·n + k` with c = 60 steps a byte, 1.72 times the worst case and 1.28 times the
    /// worst short text, and k = 1,000, the cost of a short text. The old flat 2 million let a
    /// quadratic cost through below 1.4 KB: over-deep nesting took 1.07 million steps before it
    /// was refused, from quadratic walks of the edges at each level of a path (hover), of each
    /// expression (analysis) and of each sign (typing). Those are linear now
    /// (`opentide-eql`'s `tests/analysis_runs.rs`): a refused text takes about a step a byte, so
    /// `k` is a short text's cost and covers no refusal.
    pub const EQL_STEPS: Budget = Budget {
        per_kib: 60 * 1024,
        fixed: 1_000,
    };
    /// `opentide_core::scans_from_the_start`.
    pub const SCANS: Budget = Budget {
        per_kib: 0,
        fixed: 0,
    };
    /// `opentide_spl::nested_scans` (debug builds).
    ///
    /// Measured (28 shapes): every shape that closes its subsearches takes none. An unclosed
    /// `[` counts twice a level in the analysis, and the whole-document requests (semantic
    /// tokens and the compiled form, each an analysis) three times that: a bare run of `[` is a
    /// level a byte, so 6 a byte, flat from 1 byte to 64 KiB (393,216 on 65,536), the worst
    /// case (#2995, #3016, #3022: the fit once held `[search `, 8 bytes a level, to be the
    /// densest, and a run of `[` took 24 on 4 bytes). Above 64 KiB the target skips the
    /// whole-document requests. `[search ` takes 0.75 a byte, `a [ search ` 0.55. The replay's
    /// 123 inputs took none.
    ///
    /// Fit: 9 a byte, 1.5 times the worst case, and k = 16.
    pub const SPL_NESTED: Budget = Budget {
        per_kib: 9216,
        fixed: 16,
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
    check!(
        "idempotent",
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
    check!(
        "reparses",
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
        check!(
            "edits_in_spans",
            span.start >= at && span.start <= span.end && span.end <= before.len(),
            "edits_in_spans: edit {index} {span:?} is out of order, overlaps or leaves the text ({} bytes)",
            before.len()
        );
        check!(
            "edits_in_spans",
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
    known::fail(
        "edits_in_spans",
        &format!(
            "edits_in_spans: the text changed outside its edits; at byte {first} the edits give `{}` and the answer `{}`",
            around(&rebuilt, first),
            around(after, first)
        ),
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
    render: impl Fn(&X) -> Result<T, E>,
    x: &X,
) {
    let rendered = match render(x) {
        Ok(rendered) => rendered,
        Err(error) => {
            known::fail(
                "round_trip",
                &format!("round_trip: it does not render: {error:?}\n    was: {x:?}"),
            );
            return;
        }
    };
    match load(&rendered) {
        Ok(back) => check!(
            "round_trip",
            &back == x,
            "round_trip: it did not come back as it was:\n    was: {x:?}\n rendered: {rendered:?}\n    back: {back:?}"
        ),
        Err(error) => known::fail(
            "round_trip",
            &format!(
                "round_trip: what it rendered does not load: {error:?}\n    was: {x:?}\n rendered: {rendered:?}"
            ),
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
    let found = planted
        .iter()
        .enumerate()
        .find(|(_, secret)| secret.len() >= 4 && output.contains(**secret));
    let Some((index, secret)) = found else {
        return;
    };
    // The message is a log: blank every planted secret out of the output
    // first, then window and escape, so no part of one is printed whole,
    // cut or escaped.
    let at = output.find(secret).unwrap_or_default();
    // Longest first: a secret that another one starts with is blanked whole,
    // not left as the tail after the shorter one.
    let mut longest_first: Vec<&str> = planted.iter().copied().filter(|s| s.len() >= 4).collect();
    longest_first.sort_by_key(|s| std::cmp::Reverse(s.len()));
    let mut blanked = output.to_string();
    for planted in longest_first {
        blanked = blanked.replace(planted, "\u{2026}");
    }
    let near = blanked
        .find('\u{2026}')
        .map_or_else(String::new, |where_| around(&blanked, where_));
    known::fail(
        "no_secret",
        &format!(
            "no_secret: planted secret {index} ({} bytes) is in the output at byte {at}, near `{near}`",
            secret.len(),
        ),
    );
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
    check!(
        "same_codes",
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
            undeclared: None,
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

    /// #5465: the ranges of a long line are checked without a walk of the line
    /// for each, which took minutes here and ran the Datadog target past its
    /// time on published rules, a few thousand tokens on a line.
    #[test]
    fn ranges_valid_is_linear_in_a_long_lines_ranges() {
        let line = "a😀 ".repeat(100_000);
        let ranges: Vec<Range> = (0..100_000)
            .map(|i| range(0, 4 * i, 0, 4 * i + 1))
            .collect();
        let started = std::time::Instant::now();
        ranges_valid(&line, &ranges);
        assert!(started.elapsed().as_secs() < 30, "{:?}", started.elapsed());
    }

    #[test]
    fn lsp_lines_end_at_lf_crlf_and_a_lone_cr() {
        assert_eq!(lsp_lines(""), [""]);
        assert_eq!(lsp_lines("a\rb\r\nc\n"), ["a", "b", "c", ""]);
        assert_eq!(lsp_lines("\r\r\n\n\r"), ["", "", "", "", ""]);
        // A `\r` line end makes a line of its own: a range on it is valid.
        ranges_valid("a\rb", &[range(1, 0, 1, 1)]);
    }

    #[test]
    #[should_panic(expected = "line 1")]
    fn ranges_valid_fires_on_a_line_a_lone_cr_does_not_make() {
        // Two lines under LSP 3.17, one under a client that splits on `\n`.
        ranges_valid("ab", &[range(1, 0, 1, 0)]);
    }

    #[test]
    #[should_panic(expected = "column 3")]
    fn ranges_valid_fires_on_a_column_past_a_crlf_lines_content() {
        ranges_valid("ab\r\ncd", &[range(0, 0, 0, 3)]);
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
        // Printable text, as an input is: the bytes have high nibbles too.
        let ran = (0u32..4096)
            .filter(|n| deterministic(format!("Event | where Id == {n}").as_bytes(), || 1))
            .count();
        // The mixed hash spreads evenly: 256 expected.
        assert!((128..=384).contains(&ran), "{ran} of 4096");
        // A function of the input: the same one every time.
        let key = key_where(true);
        assert!(deterministic(&key, || 1));
        assert!(deterministic(&key, || 1));
    }

    #[test]
    fn the_choice_of_inputs_depends_on_the_high_bits_of_every_byte() {
        // A case flip changes only the high nibble of a letter: it must be able
        // to change whether an input is run twice.
        let changed = (0u32..512)
            .map(|n| format!("event where id == {n}"))
            .filter(|text| sampled(text.as_bytes()) != sampled(text.to_uppercase().as_bytes()))
            .count();
        assert!(changed > 0, "a case flip never changed the choice");
    }

    #[test]
    fn the_empty_input_is_always_in_the_sample() {
        assert!(sampled(b""));
        assert!(deterministic(b"", || 1));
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
            per_kib: 2 * 1024,
            fixed: 10,
        };
        linear_work("steps", 100, 210, budget);
        linear_work("steps", 0, 10, budget);
    }

    /// #2995, #3016, #3022: a run of `[` is a level a byte, 6 nested scans a byte over the
    /// target's phases; the budget was fitted to `[search `, 0.75 a byte, and refused 24 on 4.
    #[cfg(debug_assertions)]
    #[test]
    fn the_spl_nested_scan_budget_holds_a_run_of_open_brackets() {
        for n in [1_usize, 4, 22, 1024, 65_536] {
            linear_work("SPL nested scans", n, 6 * n as u64, budgets::SPL_NESTED);
        }
    }

    #[test]
    #[should_panic(expected = "linear_work: steps: 211 units of work on 100 bytes")]
    fn linear_work_fires_on_work_over_the_line() {
        linear_work(
            "steps",
            100,
            211,
            Budget {
                per_kib: 2 * 1024,
                fixed: 10,
            },
        );
    }

    #[test]
    #[should_panic(expected = "linear_work: scans")]
    fn linear_work_fires_on_quadratic_work_at_a_length_the_line_does_not_cover() {
        // c·n + k = 8·n + 64 holds for n = 8 (64 <= 128) and fails at n = 100.
        let budget = Budget {
            per_kib: 8 * 1024,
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
        round_trip(
            |s: &String| s.parse::<u32>(),
            |n: &u32| Ok::<_, std::num::ParseIntError>(n.to_string()),
            &42,
        );
    }

    #[test]
    #[should_panic(expected = "round_trip: it did not come back as it was")]
    fn round_trip_fires_on_a_value_that_comes_back_changed() {
        round_trip(
            |s: &String| s.parse::<u32>().map(|n| n + 1),
            |n: &u32| Ok::<_, std::num::ParseIntError>(n.to_string()),
            &42,
        );
    }

    #[test]
    #[should_panic(expected = "round_trip: what it rendered does not load")]
    fn round_trip_fires_on_a_render_that_does_not_load() {
        round_trip(
            |s: &String| s.parse::<u32>(),
            |_: &u32| Ok::<_, std::num::ParseIntError>("forty-two".to_string()),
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
                &["unrelated", "planted-1234"],
                "Authorization: planted-1234",
            );
        });
        let message = result
            .err()
            .and_then(|e| e.downcast_ref::<String>().cloned())
            .unwrap_or_default();
        assert!(!message.contains("planted-1234"), "{message}");
        panic!("{message}");
    }

    /// The message of the panic `f` ends in.
    fn panic_message(f: impl FnOnce() + std::panic::UnwindSafe) -> String {
        std::panic::catch_unwind(f)
            .err()
            .and_then(|e| e.downcast_ref::<String>().cloned())
            .unwrap_or_default()
    }

    #[test]
    fn no_secret_does_not_print_a_long_secret_cut_or_whole() {
        let secret = format!(
            "planted-token-{}",
            "0123456789abcdefghijklmnopqrstuvwxyz".repeat(2)
        );
        let secret = secret.as_str();
        let output = format!("Authorization: {secret} and more");
        let message = panic_message(|| no_secret(&["unrelated", secret], &output));
        assert!(message.contains("no_secret: planted secret 1"), "{message}");
        // Not whole, and not the 40 bytes a window would have cut from it.
        assert!(
            !message.contains(secret.get(..12).unwrap_or(secret)),
            "{message}"
        );
    }

    #[test]
    fn no_secret_blanks_a_secret_another_planted_one_starts_with() {
        let output = "out: tok_abcd_EXTRA_PART_99 end";
        let message = panic_message(|| no_secret(&["tok_abcd", "tok_abcd_EXTRA_PART_99"], output));
        assert!(message.contains("no_secret: planted secret"), "{message}");
        assert!(
            !message.contains("EXTRA_PART") && !message.contains("tok_abcd"),
            "{message}"
        );
    }

    #[test]
    fn no_secret_does_not_print_a_secret_that_needs_escaping() {
        for secret in ["pa'ss\"word-1234", "line1\nline2-secret"] {
            let output = format!("out: {secret} end");
            let message = panic_message(|| no_secret(&[secret], &output));
            assert!(message.contains("no_secret: planted secret 0"), "{message}");
            let escaped = secret.escape_debug().to_string();
            assert!(
                !message.contains(secret) && !message.contains(&escaped),
                "{message}"
            );
            assert!(
                !message.contains("word-1234") && !message.contains("secret end"),
                "{message}"
            );
        }
    }

    #[test]
    #[should_panic(expected = "round_trip: it does not render")]
    fn round_trip_fires_on_a_value_that_does_not_render() {
        round_trip(
            |s: &String| s.parse::<u32>().map_err(|e| e.to_string()),
            |_: &u32| Err::<String, _>("no yaml".to_string()),
            &42,
        );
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

    /// The bytes `from..to` of `text`, which cut no character.
    fn part(text: &str, from: usize, to: usize) -> String {
        text.get(from..to).unwrap().to_owned()
    }

    #[test]
    fn around_shows_forty_bytes_each_side_of_the_offset() {
        let text: String = ('a'..='z').cycle().take(200).collect();
        // Mid-text: 40 before and 40 after the offset, 80 in all.
        assert_eq!(around(&text, 100), part(&text, 60, 140));
        // Near the start and the end the window is cut by the text.
        assert_eq!(around(&text, 10), part(&text, 0, 50));
        assert_eq!(around(&text, 190), part(&text, 150, 200));
        // Past the end it is the end; an empty text shows nothing.
        assert_eq!(around(&text, 5_000), part(&text, 160, 200));
        assert_eq!(around("", 0), "");
        // Control characters are escaped: it is one line.
        assert_eq!(around("a\nb", 1), "a\\nb");
        // A window never cuts a character: the emoji (bytes 38..42) crosses the
        // window's end at 40, so the end moves out to 42.
        let wide = format!("{}😀{}", "a".repeat(38), "b".repeat(50));
        assert_eq!(around(&wide, 0), format!("{}😀", "a".repeat(38)));
        // An offset inside a character is moved back to its start.
        assert_eq!(around(&wide, 40), part(&wide, 0, 78));
    }

    #[test]
    fn fingerprint_is_fnv_1a() {
        assert_eq!(fingerprint(b""), 0xcbf2_9ce4_8422_2325);
        assert_eq!(fingerprint(b"a"), 0xaf63_dc4c_8601_ec8c);
        assert_eq!(fingerprint(b"kql"), 0x3df2_3719_367d_f5b7);
    }

    #[test]
    fn sampled_picks_these_one_byte_inputs() {
        // One in SAMPLE, by the mixed hash: a change of the finalizer's xors or
        // shifts moves the choice. The empty input is always in.
        let picked: Vec<u8> = (0..=u8::MAX).filter(|byte| sampled(&[*byte])).collect();
        assert_eq!(
            picked,
            [
                0, 11, 20, 84, 90, 107, 115, 117, 146, 151, 178, 179, 194, 237, 243
            ]
        );
        assert!(sampled(b""));
    }

    #[test]
    fn lossless_names_the_first_byte_that_differs() {
        let message = panic_message(|| lossless("abcdef", "abXdef"));
        assert!(message.contains("differ at byte 2"), "{message}");
        assert!(message.contains("(6 bytes against 6)"), "{message}");
    }

    #[test]
    fn edits_in_spans_accepts_edits_and_names_the_first_changed_byte() {
        edits_in_spans("hello world", &[(span(0, 5), "HELLO")], "HELLO world");
        edits_in_spans("é", &[(span(0, 2), "e")], "e");
        let message = panic_message(|| edits_in_spans("abcdef", &[(span(1, 2), "X")], "aXcdeZ"));
        assert!(message.contains("at byte 5"), "{message}");
        assert!(
            message.contains("the edits give `aXcdef` and the answer `aXcdeZ`"),
            "{message}"
        );
    }

    #[test]
    fn no_secret_ignores_a_planted_value_of_fewer_than_four_bytes() {
        no_secret(&["abc"], "an abc in the output");
        no_secret(&[""], "output");
        let message = panic_message(|| no_secret(&["abcd"], "an abcd in the output"));
        assert!(message.contains("no_secret: planted secret 0"), "{message}");
        let message = panic_message(|| no_secret(&["abc", "abcde"], "an abcde here"));
        assert!(message.contains("no_secret: planted secret 1"), "{message}");
    }

    #[test]
    fn no_secret_blanks_the_long_secrets_and_leaves_the_short_ones_it_ignores() {
        let message = panic_message(|| no_secret(&["abcdef", "abc"], "x abcdef y abc z"));
        assert!(message.contains("no_secret: planted secret 0"), "{message}");
        assert!(!message.contains("abcdef"), "{message}");
        assert!(message.contains(" y abc z"), "{message}");
    }
}

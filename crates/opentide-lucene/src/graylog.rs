//! The Graylog dialect (graylog-1.0, "Query dialect" and "Query
//! diagnostics").
//!
//! Graylog hands the query to OpenSearch or Elasticsearch `query_string`
//! unchanged, so the Elastic checks apply, and its own validator
//! (`POST /api/search/validate`) parses it with Lucene's classic parser and
//! compiles each regex. What Graylog adds is checked here:
//!
//! - `graylog_leading_wildcard`: `allow_leading_wildcard_searches` is off by
//!   default, and Graylog refuses `*x`, `?x`, and `f:*` ("'*' or '?' not
//!   allowed as first character in WildcardQuery"). opentide filters it per
//!   tenant; the engine reports it unconditionally.
//! - `graylog_regex_unsupported`: PCRE-only regex syntax. `(?i)`, `(?:`,
//!   lookarounds and backreferences are literal text to Lucene, so the regex
//!   silently matches nothing; `\b` and `\B` are refused.
//! - `graylog_regex_operator`, `graylog_regex_quote`: characters Lucene reads
//!   as regex operators (`#`, `&`, `~`, `<`, `>`) or as a quoted literal
//!   (`"`), which Graylog's validator still calls OK.
//! - `graylog_double_backslash`: `\\` is one literal backslash in a Graylog
//!   query, so `\\\\` matches two.
//! - `graylog_analyzed_field`: `message`, `full_message` and the schema's
//!   `text/standard` fields are tokenised.
//! - `graylog_schema_field`: a near miss of a Graylog Schema field
//!   ([`crate::graylog_schema`]).
//!
//! Verified on Graylog 7.2.2 and 6.3.5 (`crates/testdata/oracles/graylog/`).

use crate::check::Cx;
use crate::syntax::SyntaxKind as K;
use crate::tree::Node;
use opentide_core::{ByteSpan, CompletionItem, CompletionKind, Diagnostic, codes};
#[cfg(verus_keep_ghost)]
use opentide_spec::{lemma_encode_scalar, lemma_encode_utf8_len, lemma_prefix_monotonic, utf8_len};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// Graylog's built-in message fields, with what each holds.
pub const MESSAGE_FIELDS: [(&str, &str); 8] = [
    (
        "message",
        "The message text. Analysed: tokenised and lower-cased, so a regex, wildcard, or range matches single tokens.",
    ),
    (
        "full_message",
        "The full message text (GELF). Analysed like `message`.",
    ),
    (
        "source",
        "The host that sent the message. A lower-cased keyword.",
    ),
    ("timestamp", "When the message was created."),
    (
        "streams",
        "The ids of the streams the message is routed to.",
    ),
    (
        "gl2_source_input",
        "The id of the input that received the message.",
    ),
    (
        "gl2_source_node",
        "The id of the Graylog node that received the message.",
    ),
    ("gl2_message_id", "Graylog's unique id of the message."),
];

/// The fields Graylog tokenises, where a regex, wildcard, or range sees
/// single tokens.
const ANALYZED: [&str; 2] = ["message", "full_message"];

const DOCS: &str =
    "https://go2docs.graylog.org/current/making_sense_of_your_log_data/writing_search_queries.html";

fn range(cx: Cx<'_>, start: usize, end: usize) -> opentide_core::Range {
    cx.range(ByteSpan::new(start, end))
}

/// `graylog_leading_wildcard` on a `term_query` whose term starts with `*`
/// or `?`.
pub(crate) fn leading_wildcard(node: &Node, cx: Cx<'_>, out: &mut Vec<Diagnostic>) {
    let source = cx.source;
    let Some(term) = node.term() else {
        return;
    };
    if !matches!(term.kind(), K::Star | K::WildcardTerm) {
        return;
    }
    let word = term.text(source);
    let Some(first) = word.chars().next().filter(|c| matches!(c, '*' | '?')) else {
        return;
    };
    let field = node
        .parent()
        .filter(|p| p.kind() == K::FieldQuery)
        .and_then(|p| p.field())
        .map(|f| f.text(source));
    let advice = match field {
        Some("*") | None if word == "*" => {
            "to match messages that have a field, write `_exists_:<field>`".to_string()
        }
        Some(f) if word == "*" => format!("to match any value, write `_exists_:{f}`"),
        Some(f) => format!(
            "a regex with a leading `.*` is the portable form (`{f}:/{}/`)",
            regex_for(word)
        ),
        None => "a regex with a leading `.*` on a field is the portable form".to_string(),
    };
    out.push(Diagnostic::error(
        codes::GRAYLOG_LEADING_WILDCARD,
        format!(
            "`{word}` starts with `{first}`: Graylog refuses a leading wildcard (\"'*' or '?' not allowed as first character\") unless the server sets `allow_leading_wildcard_searches`; {advice}"
        ),
        range(cx, term.start(), term.end()),
    ));
}

/// `graylog_open_range` on each `*` bound of a `range_query`: Graylog's
/// validator refuses it, so deploy cannot save the definition.
pub(crate) fn open_range(node: &Node, cx: Cx<'_>, out: &mut Vec<Diagnostic>) {
    let source = cx.source;
    let field = node
        .parent()
        .filter(|p| p.kind() == K::FieldQuery)
        .and_then(|p| p.field())
        .map_or("field", |f| f.text(source));
    let token = |name: &str| {
        let kinds = if name == "open" {
            [K::LBracket, K::LBrace]
        } else {
            [K::RBracket, K::RBrace]
        };
        node.token(&kinds).map(|n| n.text(source))
    };
    let (Some(lower), Some(upper)) = (node.bound(false), node.bound(true)) else {
        return;
    };
    let advice = match (lower.text(source), upper.text(source)) {
        ("*", "*") => format!("to match any value, write `_exists_:{field}`"),
        ("*", value) => {
            let op = if token("close") == Some("]") {
                "<="
            } else {
                "<"
            };
            format!("write `{field}:{op}{value}`")
        }
        (value, "*") => {
            let op = if token("open") == Some("[") {
                ">="
            } else {
                ">"
            };
            format!("write `{field}:{op}{value}`")
        }
        _ => return,
    };
    for star in [lower, upper].into_iter().filter(|b| b.text(source) == "*") {
        out.push(Diagnostic::error(
            codes::GRAYLOG_OPEN_RANGE,
            format!(
                "Graylog's query validator refuses `*` as a range bound, so deploy cannot save the definition; {advice}"
            ),
            range(cx, star.start(), star.end()),
        ));
    }
}

/// A wildcard term as the Lucene regex that matches the same values.
fn regex_for(word: &str) -> String {
    let mut out = String::new();
    let mut chars = word.chars();
    while let Some(c) = chars.next() {
        match c {
            '*' => out.push_str(".*"),
            '?' => out.push('.'),
            '\\' => {
                if let Some(next) = chars.next() {
                    push_literal(&mut out, next);
                }
            }
            c => push_literal(&mut out, c),
        }
    }
    out
}

fn push_literal(out: &mut String, c: char) {
    if ".?+*|{}[]()\"\\#@&<>~/".contains(c) {
        out.push('\\');
    }
    out.push(c);
}

/// `graylog_analyzed_field`: a regex, wildcard, or range under
/// `message:` or `full_message:`. `node` is a `regexp_query`, `term_query`,
/// or `range_query`.
pub(crate) fn analyzed_field(
    node: &Node,
    ancestors: &[Node],
    cx: Cx<'_>,
    out: &mut Vec<Diagnostic>,
) {
    let source = cx.source;
    let what = match node.kind() {
        K::RegexpQuery => "a regex",
        K::RangeQuery => "a range",
        K::TermQuery => {
            let Some(term) = node.term() else {
                return;
            };
            let word = term.text(source);
            if matches!(term.kind(), K::Star | K::WildcardTerm) {
                "a wildcard"
            } else if word.len() > 1 && word.starts_with(['<', '>']) {
                "a range"
            } else {
                return;
            }
        }
        _ => return,
    };
    let Some(field) = ancestors
        .iter()
        .rev()
        .find(|n| n.kind() == K::FieldQuery)
        .and_then(Node::field)
        .map(|f| f.text(source))
    else {
        return;
    };
    // `message` and `full_message`, and the fields the standard analyser
    // tokenises: a field the workspace declares by its declared type (`text`),
    // else the schema's.
    if !ANALYZED.contains(&field) {
        let analyzed = match crate::graylog_schema::declared(field) {
            Some(declared) if declared.kind.is_some() => declared.analyzed(),
            _ => crate::graylog_schema::field(field).is_some_and(|f| f.analyzed),
        };
        if !analyzed {
            return;
        }
    }
    out.push(Diagnostic::warning(
        codes::GRAYLOG_ANALYZED_FIELD,
        format!(
            "`{field}` is analysed (tokenised and lower-cased), so {what} on it matches single tokens, never the whole value; match a keyword field, or a lower-cased copy a pipeline writes"
        ),
        range(cx, node.start(), node.end()),
    ));
}

/// `graylog_double_backslash`: each run of four or more backslashes.
pub(crate) fn double_backslash(cx: Cx<'_>, out: &mut Vec<Diagnostic>) {
    let source = cx.source;
    let bytes = source.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] != b'\\' {
            i += 1;
            continue;
        }
        let start = i;
        while i < bytes.len() && bytes[i] == b'\\' {
            i += 1;
        }
        if i - start >= 4 {
            out.push(Diagnostic::warning(
                codes::GRAYLOG_DOUBLE_BACKSLASH,
                "`\\\\` is already one literal backslash in a Graylog query, so four backslashes match two; write `\\\\` for one",
                range(cx, start, i),
            ));
        }
    }
}

/// One finding inside a regex body: byte offset and length in the body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct BodyFinding {
    pub at: usize,
    pub len: usize,
    pub message: String,
}

/// What the scan of a regex body found.
#[derive(Debug, Default)]
pub(crate) struct RegexScan {
    /// `graylog_regex_unsupported`.
    pub unsupported: Vec<BodyFinding>,
    /// `graylog_regex_operator`.
    pub operators: Vec<BodyFinding>,
    /// `graylog_regex_quote`: each quoted literal.
    pub quotes: Vec<BodyFinding>,
    /// The body with the unsupported syntax replaced by `.` (same length in
    /// characters and bytes), for Lucene's own check, so one construct is
    /// not reported twice.
    pub masked: String,
}

// The scan of a regex body is proved with Verus (#2647,
// `.agents/skills/verus/SKILL.md`), over the body's characters: no body
// panics it (every index stays inside the body, and the cursor only moves
// forward, a character at a time, so always onto a char boundary); every
// finding is whole characters of the body, with its byte offset and length
// in the body; the masked copy replaces only ASCII characters, with `.`, so
// it has the body's length and every character's byte offset; and the scans
// for a numeric interval read each character at most once in all (#2647).
// The messages are written outside the proof, from what it found.

/// What the scan found: the finding's kind, for its message.
#[verus_verify]
pub(crate) enum Found {
    /// `\b` or `\B` outside a class: PCRE's word boundary, masked.
    WordBoundary,
    /// `\1` to `\9`: PCRE's backreference.
    Backreference,
    /// `\b` or `\B` inside a class, masked.
    ClassBoundary,
    /// `"…"`: a quoted literal.
    Quote,
    /// `(?…)`: a group's prefix, its `?…` masked up to the character `end`.
    Group { end: usize },
    /// `#`, `&`, `@`, `~`, `>`, or a `<` that starts no numeric interval.
    Operator,
}

/// A finding: the characters `from..to` of the body, which are its bytes
/// `at..at + len`.
#[verus_verify]
pub(crate) struct Event {
    /// What was found.
    pub found: Found,
    /// Its first character.
    pub from: usize,
    /// The character after its last.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(dead_code, reason = "the proof reads it, a build does not")
    )]
    pub to: usize,
    /// Its byte offset in the body.
    pub at: usize,
    /// Its length in bytes.
    pub len: usize,
}

/// A character of a group's prefix after its `?`: ASCII.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus reads comparisons, not `RangeInclusive::contains`"
)]
#[verus_spec(r => ensures r == in_prefix(c), r ==> (c as u32) < 0x80)]
fn prefix_char(c: char) -> bool {
    ('a' <= c && c <= 'z')
        || ('A' <= c && c <= 'Z')
        || ('0' <= c && c <= '9')
        || c == '_'
        || c == '<'
        || c == '>'
        || c == '='
        || c == '!'
        || c == ':'
        || c == '-'
}

/// What the scan of a body gives: the findings in order, the masked copy,
/// and the characters the interval scans read (a work count).
#[verus_verify]
pub(crate) struct Scanned {
    /// The findings, in the body's order.
    pub events: Vec<Event>,
    /// The body with PCRE-only syntax replaced by `.`.
    pub masked: Vec<char>,
    /// The characters the scans for a numeric interval read.
    #[cfg_attr(
        not(any(test, verus_keep_ghost)),
        expect(dead_code, reason = "a work count the proof bounds and the tests read")
    )]
    pub reads: usize,
    /// The characters every other scan read (a ghost count, #2711): at most 12 for each
    /// character the cursor passes.
    #[cfg(verus_keep_ghost_body)]
    pub work: Ghost<int>,
}

/// Records the finding over the characters `from..to`.
#[verus_spec(
    with
        Ghost(chars): Ghost<Seq<char>>,
        Tracked(work): Tracked<&mut Ghost<int>>
    requires
        from < to <= chars.len(),
        offsets_ok(chars, offs@),
        fits(found, to as int, chars.len() as int),
        all_placed(chars, old(events)@),
    ensures
        all_placed(chars, final(events)@),
        marks(final(events)@) == marks(old(events)@).push((found, from as int, to as int)),
        final(work)@ == old(work)@ + 2,
)]
fn emit(events: &mut Vec<Event>, found: Found, from: usize, to: usize, offs: &[usize]) {
    proof! { *work = Ghost(work@ + 2); }
    proof! {
        lemma_prefix_monotonic(chars, from as int, to as int);
        assert(offs@[from as int] == utf8_len(chars.take(from as int)));
        assert(offs@[to as int] == utf8_len(chars.take(to as int)));
    }
    let at = offs[from];
    let len = offs[to] - at;
    events.push(Event {
        found,
        from,
        to,
        at,
        len,
    });
    proof! {
        assert(marks(events@) =~= marks(old(events)@).push((found, from as int, to as int)));
        assert forall|e: int| 0 <= e < events@.len() implies placed(
            chars,
            #[trigger] events@[e],
        ) by {
            if e < old(events)@.len() {
                assert(events@[e] == old(events)@[e]);
            }
        }
    };
}

/// Counts the three reads of a step: the character and the tests of the branches.
#[verus_spec(with Tracked(work): Tracked<&mut Ghost<int>> ensures final(work)@ == old(work)@ + 3)]
fn tick() {
    proof! { *work = Ghost(work@ + 3); }
}

/// Masks the ASCII character `k`.
#[expect(clippy::ptr_arg, reason = "Verus specifies indexing a `Vec` in place")]
#[verus_spec(
    with
        Ghost(chars): Ghost<Seq<char>>,
        Tracked(work): Tracked<&mut Ghost<int>>
    requires
        k < chars.len(),
        (chars[k as int] as u32) < 0x80,
        masking(chars, old(masked)@),
    ensures
        masking(chars, final(masked)@),
        final(masked)@ == old(masked)@.update(k as int, '.'),
        final(work)@ == old(work)@ + 1,
)]
fn mask(masked: &mut Vec<char>, k: usize) {
    proof! { *work = Ghost(work@ + 1); }
    masked[k] = '.';
    proof! {
        assert forall|j: int| 0 <= j < chars.len() implies masks_as(
            chars[j],
            #[trigger] masked@[j],
        ) by {
            if j != k {
                assert(masked@[j] == old(masked)@[j]);
            }
        }
    };
}

/// Whether `chars[a..b]` is a number of a numeric interval: digits, after one
/// `+` or none.
#[verus_spec(r =>
    with
        Tracked(work): Tracked<&mut Ghost<int>>
    requires
        from <= b <= chars@.len(),
    ensures
        r == number_at(chars@, from as int, b as int),
        final(work)@ <= old(work)@ + (b - from) + 2,
)]
fn int_at(chars: &[char], from: usize, b: usize) -> bool {
    proof! { *work = Ghost(work@ + 1); }
    let a = if from < b && chars[from] == '+' {
        from + 1
    } else {
        from
    };
    if a >= b {
        return false;
    }
    let mut k = a;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= a <= k <= b <= chars@.len(),
            a <= from + 1,
            a == from + if from < b && chars@[from as int] == '+' {
                1int
            } else {
                0int
            },
            forall|j: int| a <= j < k ==> '0' <= #[trigger] chars@[j] && chars@[j] <= '9',
            work@ <= old(work)@ + 1 + (k - a),
        decreases b - k,
    ))]
    while k < b {
        proof! { *work = Ghost(work@ + 1); }
        if !('0' <= chars[k] && chars[k] <= '9') {
            return false;
        }
        k += 1;
    }
    true
}

/// Whether `chars[lo..hi]` is a numeric interval's `n-m`: split at its
/// first `-`.
#[verus_spec(r =>
    with
        Tracked(work): Tracked<&mut Ghost<int>>
    requires
        lo <= hi <= chars@.len(),
    ensures
        r == two_numbers(chars@, lo as int, hi as int),
        final(work)@ <= old(work)@ + 3 * (hi - lo) + 6,
)]
fn numeric_interval(chars: &[char], lo: usize, hi: usize) -> bool {
    let mut d = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= d <= hi <= chars@.len(),
            forall|j: int| lo <= j < d ==> #[trigger] chars@[j] != '-',
            work@ <= old(work)@ + (d - lo),
        decreases hi - d,
    ))]
    while d < hi && chars[d] != '-' {
        proof! { *work = Ghost(work@ + 1); }
        d += 1;
    }
    proof! { *work = Ghost(work@ + 1); }
    let mut both = false;
    if d < hi {
        proof_with! { Tracked(work) }
        let first = int_at(chars, lo, d);
        if first {
            proof_with! { Tracked(work) }
            let second = int_at(chars, d + 1, hi);
            both = second;
        }
    }
    proof! {
        lemma_first_dash(chars@, lo as int, hi as int, d as int);
    }
    both
}

/// A `\` at `i` with a character after it; the position after the escape.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus reads comparisons, not `RangeInclusive::contains`"
)]
#[verus_spec(r =>
    with
        Tracked(work): Tracked<&mut Ghost<int>>
    requires
        i + 1 < chars@.len(),
        offsets_ok(chars@, offs@),
        state_ok(chars@, old(events)@, old(masked)@),
        masked_as(chars@, marks(old(events)@), old(masked)@),
    ensures
        state_ok(chars@, final(events)@, final(masked)@),
        marks(final(events)@) == marks(old(events)@) + escape_marks(chars@, i as int),
        masked_as(chars@, marks(final(events)@), final(masked)@),
        r == i + 2,
        final(work)@ <= old(work)@ + 5,
)]
fn escape(
    chars: &[char],
    offs: &[usize],
    events: &mut Vec<Event>,
    masked: &mut Vec<char>,
    i: usize,
) -> usize {
    proof! { *work = Ghost(work@ + 1); }
    let next = chars[i + 1];
    if next == 'b' || next == 'B' {
        proof_with! { Ghost(chars@), Tracked(work) }
        emit(events, Found::WordBoundary, i, i + 2, offs);
        proof_with! { Ghost(chars@), Tracked(work) }
        mask(masked, i + 1);
        proof! {
            lemma_mask_push(
                chars@,
                marks(old(events)@),
                (Found::WordBoundary, i as int, i + 2),
                old(masked)@,
                masked@,
            );
        }
    } else if '1' <= next && next <= '9' {
        proof_with! { Ghost(chars@), Tracked(work) }
        emit(events, Found::Backreference, i, i + 2, offs);
        proof! {
            lemma_mask_push(
                chars@,
                marks(old(events)@),
                (Found::Backreference, i as int, i + 2),
                old(masked)@,
                masked@,
            );
        }
    }
    proof! {
        assert(marks(events@) =~= marks(old(events)@) + escape_marks(chars@, i as int));
    }
    i + 2
}

/// A `[…]` class at `i`; the position after it (the end, unclosed). Its
/// first member, after `[` or `[^`, may be `]`.
#[verus_spec(r =>
    with
        Tracked(work): Tracked<&mut Ghost<int>>
    requires
        i < chars@.len(),
        offsets_ok(chars@, offs@),
        state_ok(chars@, old(events)@, old(masked)@),
        masked_as(chars@, marks(old(events)@), old(masked)@),
    ensures
        state_ok(chars@, final(events)@, final(masked)@),
        marks(final(events)@) == marks(old(events)@) + class_marks(chars@, class_members(chars@, i as int), true),
        masked_as(chars@, marks(final(events)@), final(masked)@),
        i < r <= chars@.len(),
        r == class_after(chars@, class_members(chars@, i as int), true),
        final(work)@ <= old(work)@ + 7 * (r - i) + 2,
)]
fn class(
    chars: &[char],
    offs: &[usize],
    events: &mut Vec<Event>,
    masked: &mut Vec<char>,
    i: usize,
) -> usize {
    let n = chars.len();
    let mut k = i + 1;
    proof! { *work = Ghost(work@ + 1); }
    if k < n && chars[k] == '^' {
        k += 1;
    }
    let mut first = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == chars@.len(),
            i < k <= n,
            offsets_ok(chars@, offs@),
            state_ok(chars@, events@, masked@),
            class_after(chars@, k as int, first) == class_after(
                chars@,
                class_members(chars@, i as int),
                true,
            ),
            masked_as(chars@, marks(events@), masked@),
            marks(events@) + class_marks(chars@, k as int, first) == marks(old(events)@)
                + class_marks(chars@, class_members(chars@, i as int), true),
            work@ <= old(work)@ + 1 + 7 * (k - i - 1),
        decreases n - k,
    ))]
    while k < n && (first || chars[k] != ']') {
        proof! {
            // A `\` that ends the text escapes nothing: past it is the end.
            if k + 1 == n {
                assert(class_after(chars@, k + 2, false) == n);
            }
        }
        proof_decl! { let ghost was = marks(events@); }
        proof_decl! { let ghost was_masked = masked@; }
        proof_decl! { let ghost rest = class_marks(chars@, k as int, first); }
        proof_decl! { let ghost at = k as int; }
        first = false;
        proof! { *work = Ghost(work@ + 4); }
        if chars[k] == '\\' {
            if k + 1 < n && (chars[k + 1] == 'b' || chars[k + 1] == 'B') {
                proof_with! { Ghost(chars@), Tracked(work) }
                emit(events, Found::ClassBoundary, k, k + 2, offs);
                proof_with! { Ghost(chars@), Tracked(work) }
                mask(masked, k + 1);
                proof! {
                    lemma_mask_push(
                        chars@,
                        was,
                        (Found::ClassBoundary, at, at + 2),
                        was_masked,
                        masked@,
                    );
                }
            }
            k += 1;
        }
        if k < n {
            k += 1;
        }
        proof! {
            if at + 1 == n {
                assert(class_marks(chars@, at + 2, false) =~= Seq::empty());
                assert(class_marks(chars@, at + 1, false) =~= Seq::empty());
            }
            assert(marks(events@) + class_marks(chars@, k as int, false) =~= was + rest);
        }
    }
    proof! {
        assert(class_marks(chars@, k as int, first) =~= Seq::empty());
        assert(marks(events@) + class_marks(chars@, k as int, first) =~= marks(events@));
    }
    if k < n { k + 1 } else { n }
}

/// A `"…"` quoted literal at `i`; the position after it (the end,
/// unclosed).
#[verus_spec(r =>
    with
        Tracked(work): Tracked<&mut Ghost<int>>
    requires
        i < chars@.len(),
        offsets_ok(chars@, offs@),
        all_placed(chars@, old(events)@),
    ensures
        all_placed(chars@, final(events)@),
        i < r <= chars@.len(),
        r == quote_after(chars@, i as int),
        marks(final(events)@) == marks(old(events)@) + quote_marks(chars@, i as int),
        final(work)@ <= old(work)@ + 2 * (r - i) + 3,
)]
fn quoted(chars: &[char], offs: &[usize], events: &mut Vec<Event>, i: usize) -> usize {
    let n = chars.len();
    let mut k = i + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == chars@.len(),
            i < k <= n,
            quote_close(chars@, i + 1) == quote_close(chars@, k as int),
            work@ <= old(work)@ + (k - i - 1),
        decreases n - k,
    ))]
    while k < n && chars[k] != '"' {
        proof! { *work = Ghost(work@ + 1); }
        k += 1;
    }
    proof! { *work = Ghost(work@ + 1); }
    if k < n {
        proof_with! { Ghost(chars@), Tracked(work) }
        emit(events, Found::Quote, i, k + 1, offs);
        proof! {
            assert(marks(events@) =~= marks(old(events)@) + quote_marks(chars@, i as int));
        }
        k + 1
    } else {
        proof! {
            assert(marks(events@) =~= marks(old(events)@) + quote_marks(chars@, i as int));
        }
        n
    }
}

/// A `(?…)` group's prefix at `i`; the position after the prefix, which is
/// masked from its `?`: flags, a non-capturing or named group, or a
/// lookaround.
#[verus_spec(r =>
    with
        Tracked(work): Tracked<&mut Ghost<int>>
    requires
        i + 1 < chars@.len(),
        chars@[i as int + 1] == '?',
        offsets_ok(chars@, offs@),
        state_ok(chars@, old(events)@, old(masked)@),
        masked_as(chars@, marks(old(events)@), old(masked)@),
    ensures
        state_ok(chars@, final(events)@, final(masked)@),
        marks(final(events)@) == marks(old(events)@) + group_marks(chars@, i as int),
        masked_as(chars@, marks(final(events)@), final(masked)@),
        i + 2 <= r <= chars@.len(),
        r == prefix_end(chars@, i + 2),
        final(work)@ <= old(work)@ + 2 * (r - i) + 4,
)]
fn group(
    chars: &[char],
    offs: &[usize],
    events: &mut Vec<Event>,
    masked: &mut Vec<char>,
    i: usize,
) -> usize {
    let n = chars.len();
    let start = i + 1;
    let mut end = start + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == chars@.len(),
            start + 1 <= end <= n,
            prefix_end(chars@, start + 1) == prefix_end(chars@, end as int),
            forall|k: int| start + 1 <= k < end ==> (#[trigger] chars@[k] as u32) < 0x80,
            work@ <= old(work)@ + (end - start - 1),
        decreases n - end,
    ))]
    while end < n && prefix_char(chars[end]) {
        proof! { *work = Ghost(work@ + 1); }
        end += 1;
    }
    proof! { *work = Ghost(work@ + 1); }
    proof_with! { Ghost(chars@), Tracked(work) }
    emit(events, Found::Group { end }, i, start + 1, offs);
    let mut k = start;
    proof_decl! { let ghost before = work@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == chars@.len(),
            start <= k <= end <= n,
            chars@[start as int] == '?',
            forall|j: int| start + 1 <= j < end ==> (#[trigger] chars@[j] as u32) < 0x80,
            masking(chars@, masked@),
            forall|j: int|
                0 <= j < n ==> #[trigger] masked@[j] == (if start <= j < k {
                    '.'
                } else {
                    old(masked)@[j]
                }),
            work@ <= before + (k - start),
        decreases end - k,
    ))]
    while k < end {
        proof_with! { Ghost(chars@), Tracked(work) }
        mask(masked, k);
        k += 1;
    }
    proof! {
        lemma_mask_push(
            chars@,
            marks(old(events)@),
            (Found::Group { end }, i as int, i + 2),
            old(masked)@,
            masked@,
        );
        assert(marks(events@) =~= marks(old(events)@) + group_marks(chars@, i as int));
    }
    end
}

/// A `<` at `i`: a numeric interval `<n-m>` is fine, an operator is not.
/// Gives the position after it and where its scan stopped: an interval
/// holds digits, signs and a `-` alone, so the scan stops at the first
/// other character and reads no character twice.
#[verus_spec(r =>
    with
        Tracked(work): Tracked<&mut Ghost<int>>
    requires
        i < chars@.len(),
        offsets_ok(chars@, offs@),
        all_placed(chars@, old(events)@),
    ensures
        all_placed(chars@, final(events)@),
        i < r.1 <= chars@.len(),
        forall|k: int| i < k < r.1 ==> interval_char(#[trigger] chars@[k]),
        r.0 == r.1 + 1 || r.0 == i + 1,
        i < r.0 <= chars@.len(),
        match interval_after(chars@, i as int) {
            Some(after) => r.0 == after && marks(final(events)@) == marks(old(events)@),
            None => r.0 == i + 1 && marks(final(events)@) == marks(old(events)@).push(
                (Found::Operator, i as int, i + 1),
            ),
        },
        // The interval's check reads only the characters the scan for its end passed, which
        // no other `<` is in: `scan_body` counts them apart, with `reads`.
        final(work)@ <= old(work)@ + 4 * (r.1 - i) + 8,
)]
fn angle(chars: &[char], offs: &[usize], events: &mut Vec<Event>, i: usize) -> (usize, usize) {
    let n = chars.len();
    let mut j = i + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == chars@.len(),
            i < j <= n,
            forall|k: int| i < k < j ==> interval_char(#[trigger] chars@[k]),
        decreases n - j,
    ))]
    while j < n && (('0' <= chars[j] && chars[j] <= '9') || chars[j] == '+' || chars[j] == '-') {
        j += 1;
    }
    proof! {
        lemma_interval_run(chars@, i + 1, j as int);
    }
    proof! { *work = Ghost(work@ + 1); }
    let mut interval = false;
    if j < n && chars[j] == '>' {
        proof_with! { Tracked(work) }
        let fits = numeric_interval(chars, i + 1, j);
        interval = fits;
    }
    if interval {
        (j + 1, j)
    } else {
        proof_with! { Ghost(chars@), Tracked(work) }
        emit(events, Found::Operator, i, i + 1, offs);
        (i + 1, j)
    }
}

/// Scans a `/regex/` body the way Lucene's `RegExp` reads it: `\` escapes
/// the next character, `[...]` is a class (its first member may be `]`),
/// `"..."` a quoted literal, `<n-m>` a numeric interval. `chars` are the
/// body's characters.
#[expect(
    clippy::too_many_lines,
    reason = "the loop's invariants are the proof (#2647, #2711)"
)]
#[verus_spec(r =>
    requires
        chars@ == body@,
    ensures
        masking(chars@, r.masked@),
        forall|k: int|
            0 <= k <= chars@.len() ==> utf8_len(r.masked@.take(k)) == utf8_len(
                #[trigger] chars@.take(k),
            ),
        utf8_len(r.masked@) == utf8_len(chars@) == body.spec_bytes().len(),
        all_placed(chars@, r.events@),
        marks(r.events@) == scan_marks(chars@, 0),
        masked_as(chars@, marks(r.events@), r.masked@),
        r.reads <= chars@.len(),
        r.work@ <= 24 * (chars@.len() as int),
)]
pub(crate) fn scan_body(body: &str, chars: &[char]) -> Scanned {
    let n = chars.len();
    // The body's length in bytes, a `usize`: no offset overflows.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "ghost: the proof reads it, a build does not"
        )
    )]
    #[expect(
        clippy::needless_as_bytes,
        reason = "the slice's length is bounded in the proof"
    )]
    let total = body.as_bytes().len();
    proof! {
        lemma_encode_utf8_len(chars@);
        assert(chars@.take(0) =~= Seq::<char>::empty());
        assert(chars@.take(n as int) =~= chars@);
    }
    // The byte offset of every character, and the copy the scan masks.
    let mut offs: Vec<usize> = Vec::new();
    let mut masked: Vec<char> = Vec::new();
    offs.push(0);
    let mut off: usize = 0;
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == chars@.len(),
            k <= n,
            total == utf8_len(chars@),
            chars@.take(n as int) == chars@,
            off == utf8_len(chars@.take(k as int)),
            offs@.len() == k + 1,
            forall|j: int| 0 <= j <= k ==> #[trigger] offs@[j] == utf8_len(chars@.take(j)),
            masked@ == chars@.take(k as int),
        decreases n - k,
    ))]
    while k < n {
        let c = chars[k];
        proof! {
            lemma_encode_scalar(c);
            assert(chars@.take(k + 1).drop_last() =~= chars@.take(k as int));
            lemma_prefix_monotonic(chars@, k + 1, n as int);
            assert(chars@.take(k + 1) =~= chars@.take(k as int).push(c));
        }
        off += c.len_utf8();
        offs.push(off);
        masked.push(c);
        k += 1;
    }
    let mut events: Vec<Event> = Vec::new();
    let mut reads: usize = 0;
    // The characters the other scans read: at most 12 for each the cursor passes (`work`), and
    // those of the interval checks, at most 12 for each the scans for an interval's end passed
    // (`interval_work`, as `reads`).
    proof_decl! { let tracked mut work: Ghost<int> = Ghost(0); }
    proof_decl! { let tracked mut interval_work: Ghost<int> = Ghost(0); }
    // Where the last interval scan stopped: the characters before it, from
    // the cursor on, are an interval's, which no step but the plain one
    // takes, so the scans read each character once.
    proof_decl! { let ghost mut hi: int = 0; }
    let mut i: usize = 0;
    proof! {
        assert(marks(events@) =~= Seq::<Mark>::empty());
        assert(Seq::<Mark>::empty() + scan_marks(chars@, 0) =~= scan_marks(chars@, 0));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == chars@.len(),
            i <= n,
            0 <= hi <= n,
            offsets_ok(chars@, offs@),
            state_ok(chars@, events@, masked@),
            masked_as(chars@, marks(events@), masked@),
            marks(events@) + scan_marks(chars@, i as int) == scan_marks(chars@, 0),
            forall|k: int| i <= k < hi ==> interval_char(#[trigger] chars@[k]),
            reads <= (if i < hi {
                hi
            } else {
                i as int
            }),
            interval_work@ <= 12 * (if i < hi {
                hi
            } else {
                i as int
            }),
            work@ <= 12 * n,
        invariant_except_break
            work@ <= 12 * i,
        ensures
            work@ <= 12 * n,
            scan_marks(chars@, i as int) == Seq::<Mark>::empty(),
        decreases n - i,
    ))]
    while i < n {
        let c = chars[i];
        proof_decl! { let ghost was = marks(events@); }
        proof_decl! { let ghost was_masked = masked@; }
        proof_decl! { let ghost at = i as int; }
        // The character and the tests of the branches.
        proof_with! { Tracked(&mut work) }
        tick();
        if c == '\\' {
            if i + 1 >= n {
                // A trailing backslash ends the scan.
                break;
            }
            proof_with! { Tracked(&mut work) }
            let call_1 = escape(chars, offs.as_slice(), &mut events, &mut masked, i);
            i = call_1;
        } else if c == '[' {
            proof_with! { Tracked(&mut work) }
            let call_2 = class(chars, offs.as_slice(), &mut events, &mut masked, i);
            i = call_2;
        } else if c == '"' {
            proof_with! { Tracked(&mut work) }
            let call_3 = quoted(chars, offs.as_slice(), &mut events, i);
            i = call_3;
        } else if c == '(' && i + 1 < n && chars[i + 1] == '?' {
            proof_with! { Tracked(&mut work) }
            let call_4 = group(chars, offs.as_slice(), &mut events, &mut masked, i);
            i = call_4;
        } else if c == '#' || c == '&' || c == '@' || c == '~' || c == '>' {
            proof_with! { Ghost(chars@), Tracked(&mut work) }
            emit(&mut events, Found::Operator, i, i + 1, offs.as_slice());
            i += 1;
        } else if c == '<' {
            proof_with! { Tracked(&mut interval_work) }
            let (next, stop) = angle(chars, offs.as_slice(), &mut events, i);
            reads += stop - i;
            proof! {
                hi = stop as int;
            }
            i = next;
        } else {
            i += 1;
        }
        proof! {
            assert(marks(events@) =~= was + step_marks(chars@, at)->Some_0.0);
            lemma_scan_step(chars@, was, marks(events@), at, i as int);
            if masked@ == was_masked && c != '\\' && c != '[' && c != '(' {
                lemma_mask_kept(chars@, was, marks(events@), at, masked@);
            }
        }
    }
    proof! {
        assert(marks(events@) + Seq::<Mark>::empty() =~= marks(events@));
        lemma_masking_offsets(chars@, masked@, n as int);
        assert(masked@.take(n as int) =~= masked@);
        assert forall|k: int| 0 <= k <= chars@.len() implies utf8_len(masked@.take(k)) == utf8_len(
            #[trigger] chars@.take(k),
        ) by {
            lemma_masking_offsets(chars@, masked@, k);
        }
    }
    proof_decl! { let ghost total = work@ + interval_work@; }
    proof_with! { work: Ghost(total) }
    Scanned {
        events,
        masked,
        reads,
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// What the masked copy may hold where the body holds `c`: `c`, or a `.`
/// over an ASCII character, which is one byte as the `.` is.
pub(crate) open spec fn masks_as(c: char, m: char) -> bool {
    m == c || (m == '.' && (c as u32) < 0x80)
}

/// `masked` is `chars` with some ASCII characters replaced by `.`.
pub(crate) open spec fn masking(chars: Seq<char>, masked: Seq<char>) -> bool {
    &&& masked.len() == chars.len()
    &&& forall|k: int| 0 <= k < chars.len() ==> masks_as(chars[k], #[trigger] masked[k])
}

/// A masked copy has the body's byte offset at every character.
proof fn lemma_masking_offsets(chars: Seq<char>, masked: Seq<char>, k: int)
    requires
        masking(chars, masked),
        0 <= k <= chars.len(),
    ensures
        utf8_len(masked.take(k)) == utf8_len(chars.take(k)),
    decreases k,
{
    if k > 0 {
        lemma_masking_offsets(chars, masked, k - 1);
        assert(masked.take(k).drop_last() =~= masked.take(k - 1));
        assert(chars.take(k).drop_last() =~= chars.take(k - 1));
        assert(masks_as(chars[k - 1], masked[k - 1]));
    }
}

/// `offs[j]` is the byte offset of character `j`, for every `j` up to the
/// end.
pub(crate) open spec fn offsets_ok(chars: Seq<char>, offs: Seq<usize>) -> bool {
    &&& offs.len() == chars.len() + 1
    &&& forall|j: int| 0 <= j <= chars.len() ==> #[trigger] offs[j] == utf8_len(chars.take(j))
}

/// A group's mask ends inside the body, after the finding.
pub(crate) open spec fn fits(found: Found, to: int, n: int) -> bool {
    match found {
        Found::Group { end } => to <= end <= n,
        _ => true,
    }
}

/// `e` is whole characters of the body, at their byte offset.
pub(crate) open spec fn placed(chars: Seq<char>, e: Event) -> bool {
    &&& e.from < e.to <= chars.len()
    &&& e.at == utf8_len(chars.take(e.from as int))
    &&& e.at + e.len == utf8_len(chars.take(e.to as int))
    &&& fits(e.found, e.to as int, chars.len() as int)
}

/// Every finding is placed.
pub(crate) open spec fn all_placed(chars: Seq<char>, events: Seq<Event>) -> bool {
    forall|e: int| 0 <= e < events.len() ==> placed(chars, #[trigger] events[e])
}

/// A character a numeric interval holds: a digit, a sign or the `-`.
pub(crate) open spec fn interval_char(c: char) -> bool {
    ('0' <= c && c <= '9') || c == '+' || c == '-'
}

/// The scan's state: what it found so far.
pub(crate) open spec fn state_ok(chars: Seq<char>, events: Seq<Event>, masked: Seq<char>) -> bool {
    masking(chars, masked) && all_placed(chars, events)
}

/// A finding without its offsets: what it is, its first character and the one after its last.
#[cfg(verus_keep_ghost)]
pub(crate) type Mark = (Found, int, int);

/// The findings as [`Mark`]s.
pub(crate) open spec fn marks(events: Seq<Event>) -> Seq<Mark> {
    events.map_values(|e: Event| (e.found, e.from as int, e.to as int))
}

/// Whether the finding masks the character `k`: the letter of a `\b`, and a group's prefix from
/// its `?` on.
pub(crate) open spec fn hides(m: Mark, k: int) -> bool {
    match m.0 {
        Found::WordBoundary | Found::ClassBoundary => k == m.1 + 1,
        Found::Group { end } => m.1 + 1 <= k < end,
        _ => false,
    }
}

/// `masked` is `chars` with a `.` over exactly what a finding hides.
pub(crate) open spec fn masked_as(chars: Seq<char>, found: Seq<Mark>, masked: Seq<char>) -> bool {
    &&& masked.len() == chars.len()
    &&& forall|k: int|
        0 <= k < chars.len() ==> #[trigger] masked[k] == if hidden(found, k) {
            '.'
        } else {
            chars[k]
        }
}

/// Whether one of the findings masks the character `k`.
pub(crate) open spec fn hidden(found: Seq<Mark>, k: int) -> bool {
    exists|e: int| 0 <= e < found.len() && hides(#[trigger] found[e], k)
}

/// One finding more hides what it hides, and no more.
proof fn lemma_hidden_push(found: Seq<Mark>, m: Mark, k: int)
    ensures
        hidden(found.push(m), k) == (hidden(found, k) || hides(m, k)),
{
    let more = found.push(m);
    if hidden(found, k) {
        let e = choose|e: int| 0 <= e < found.len() && hides(#[trigger] found[e], k);
        assert(more[e] == found[e]);
    }
    if hides(m, k) {
        assert(more[found.len() as int] == m);
    }
    if hidden(more, k) {
        let e = choose|e: int| 0 <= e < more.len() && hides(#[trigger] more[e], k);
        if e < found.len() {
            assert(found[e] == more[e]);
        }
    }
}

/// The mask after one finding more: a `.` over what it hides, the rest as it was.
proof fn lemma_mask_push(
    chars: Seq<char>,
    found: Seq<Mark>,
    m: Mark,
    before: Seq<char>,
    after: Seq<char>,
)
    requires
        masked_as(chars, found, before),
        after.len() == before.len(),
        forall|k: int|
            0 <= k < chars.len() ==> #[trigger] after[k] == if hides(m, k) {
                '.'
            } else {
                before[k]
            },
    ensures
        masked_as(chars, found.push(m), after),
{
    assert forall|k: int| 0 <= k < chars.len() implies #[trigger] after[k] == if hidden(
        found.push(m),
        k,
    ) {
        '.'
    } else {
        chars[k]
    } by {
        lemma_hidden_push(found, m, k);
        assert(before[k] == if hidden(found, k) {
            '.'
        } else {
            chars[k]
        });
    }
}

/// Whether `c` is part of a group's prefix after its `?`.
pub(crate) open spec fn in_prefix(c: char) -> bool {
    ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9') || c == '_' || c
        == '<' || c == '>' || c == '=' || c == '!' || c == ':' || c == '-'
}

/// The end of a group's prefix, read from `k`.
pub(crate) open spec fn prefix_end(chars: Seq<char>, k: int) -> int
    decreases chars.len() - k,
{
    if 0 <= k < chars.len() && in_prefix(chars[k]) {
        prefix_end(chars, k + 1)
    } else {
        k
    }
}

/// The finding of the `(?` at `i`.
pub(crate) open spec fn group_marks(chars: Seq<char>, i: int) -> Seq<Mark> {
    seq![(Found::Group { end: prefix_end(chars, i + 2) as usize }, i, i + 2)]
}

/// The finding of the escape at `i`, if it is one Lucene has not: `\b`, `\B`, `\1` to `\9`.
pub(crate) open spec fn escape_marks(chars: Seq<char>, i: int) -> Seq<Mark> {
    let next = chars[i + 1];
    if next == 'b' || next == 'B' {
        seq![(Found::WordBoundary, i, i + 2)]
    } else if '1' <= next && next <= '9' {
        seq![(Found::Backreference, i, i + 2)]
    } else {
        Seq::empty()
    }
}

/// The findings of a class whose next member is at `k`: each `\b` and `\B`, up to its `]`.
pub(crate) open spec fn class_marks(chars: Seq<char>, k: int, first: bool) -> Seq<Mark>
    decreases chars.len() + 1 - k,
{
    if k < 0 || k >= chars.len() || (chars[k] == ']' && !first) {
        Seq::empty()
    } else if chars[k] == '\\' {
        (if k + 1 < chars.len() && (chars[k + 1] == 'b' || chars[k + 1] == 'B') {
            seq![(Found::ClassBoundary, k, k + 2)]
        } else {
            Seq::<Mark>::empty()
        }) + class_marks(chars, k + 2, false)
    } else {
        class_marks(chars, k + 1, false)
    }
}

/// The first `"` at or after `k`, or the end.
pub(crate) open spec fn quote_close(chars: Seq<char>, k: int) -> int
    decreases chars.len() - k,
{
    if 0 <= k < chars.len() && chars[k] != '"' {
        quote_close(chars, k + 1)
    } else {
        k
    }
}

/// The finding of the `"` at `i`, if another closes it.
pub(crate) open spec fn quote_marks(chars: Seq<char>, i: int) -> Seq<Mark> {
    let close = quote_close(chars, i + 1);
    if close < chars.len() {
        seq![(Found::Quote, i, close + 1)]
    } else {
        Seq::empty()
    }
}

/// Where the scan goes on after the `"` at `i`: after the one that closes it, or at the end.
pub(crate) open spec fn quote_after(chars: Seq<char>, i: int) -> int {
    let close = quote_close(chars, i + 1);
    if close < chars.len() {
        close + 1
    } else {
        chars.len() as int
    }
}

/// Whether `chars[from..to]` is a number of an interval: digits, after one `+` or none.
pub(crate) open spec fn number_at(chars: Seq<char>, from: int, to: int) -> bool {
    let a = if from < to && chars[from] == '+' {
        from + 1
    } else {
        from
    };
    a < to && forall|j: int| a <= j < to ==> '0' <= #[trigger] chars[j] && chars[j] <= '9'
}

/// Whether `chars[lo..hi]` is `n-m`, two numbers.
pub(crate) open spec fn two_numbers(chars: Seq<char>, lo: int, hi: int) -> bool {
    exists|d: int|
        lo <= d < hi && #[trigger] chars[d] == '-' && number_at(chars, lo, d) && number_at(
            chars,
            d + 1,
            hi,
        )
}

/// A number holds no `-`, so two numbers split at the first one.
proof fn lemma_first_dash(chars: Seq<char>, lo: int, hi: int, d: int)
    requires
        0 <= lo <= d <= hi <= chars.len(),
        forall|j: int| lo <= j < d ==> #[trigger] chars[j] != '-',
        d < hi ==> chars[d] == '-',
    ensures
        two_numbers(chars, lo, hi) == (d < hi && number_at(chars, lo, d) && number_at(
            chars,
            d + 1,
            hi,
        )),
{
    if two_numbers(chars, lo, hi) {
        let e = choose|e: int|
            lo <= e < hi && #[trigger] chars[e] == '-' && number_at(chars, lo, e) && number_at(
                chars,
                e + 1,
                hi,
            );
        assert(d <= e);
        if d < e {
            assert(chars[d] == '-');
        }
    }
}

/// The end of the digits and signs from `k`.
pub(crate) open spec fn interval_run(chars: Seq<char>, k: int) -> int
    decreases chars.len() - k,
{
    if 0 <= k < chars.len() && interval_char(chars[k]) {
        interval_run(chars, k + 1)
    } else {
        k
    }
}

/// The run that starts at `k` ends at `to`.
proof fn lemma_interval_run(chars: Seq<char>, k: int, to: int)
    requires
        0 <= k <= to <= chars.len(),
        forall|j: int| k <= j < to ==> interval_char(#[trigger] chars[j]),
        to == chars.len() || !interval_char(chars[to]),
    ensures
        interval_run(chars, k) == to,
    decreases to - k,
{
    if k < to {
        lemma_interval_run(chars, k + 1, to);
    }
}

/// The position after the numeric interval `<n-m>` that the `<` at `i` starts, if it does.
pub(crate) open spec fn interval_after(chars: Seq<char>, i: int) -> Option<int> {
    let end = interval_run(chars, i + 1);
    if end < chars.len() && chars[end] == '>' && two_numbers(chars, i + 1, end) {
        Some(end + 1)
    } else {
        None
    }
}

/// What the construct at `i` is: its findings, and where the scan goes on. `None` at the end, and
/// for a `\` that ends the body.
pub(crate) open spec fn step_marks(chars: Seq<char>, i: int) -> Option<(Seq<Mark>, int)> {
    let operator = seq![(Found::Operator, i, i + 1)];
    if i < 0 || i >= chars.len() {
        None
    } else if chars[i] == '\\' {
        if i + 1 < chars.len() {
            Some((escape_marks(chars, i), i + 2))
        } else {
            None
        }
    } else if chars[i] == '[' {
        let members = class_members(chars, i);
        Some((class_marks(chars, members, true), class_after(chars, members, true)))
    } else if chars[i] == '"' {
        Some((quote_marks(chars, i), quote_after(chars, i)))
    } else if chars[i] == '(' && i + 1 < chars.len() && chars[i + 1] == '?' {
        Some((group_marks(chars, i), prefix_end(chars, i + 2)))
    } else if chars[i] == '#' || chars[i] == '&' || chars[i] == '@' || chars[i] == '~' || chars[i]
        == '>' {
        Some((operator, i + 1))
    } else if chars[i] == '<' {
        match interval_after(chars, i) {
            Some(after) => Some((Seq::empty(), after)),
            None => Some((operator, i + 1)),
        }
    } else {
        Some((Seq::empty(), i + 1))
    }
}

/// Every finding of the body from `i` on, in order: the reference for [`scan_body`].
pub(crate) open spec fn scan_marks(chars: Seq<char>, i: int) -> Seq<Mark>
    decreases chars.len() - i,
{
    match step_marks(chars, i) {
        Some((found, next)) => if i < next <= chars.len() {
            found + scan_marks(chars, next)
        } else {
            found
        },
        None => Seq::empty(),
    }
}

/// One construct read: what it found is next in the reference.
proof fn lemma_scan_step(chars: Seq<char>, was: Seq<Mark>, now: Seq<Mark>, i: int, next: int)
    requires
        0 <= i < next <= chars.len(),
        step_marks(chars, i) is Some,
        step_marks(chars, i)->Some_0.1 == next,
        now == was + step_marks(chars, i)->Some_0.0,
    ensures
        now + scan_marks(chars, next) == was + scan_marks(chars, i),
{
    let found = step_marks(chars, i)->Some_0.0;
    assert((was + found) + scan_marks(chars, next) =~= was + (found + scan_marks(chars, next)));
}

/// A construct whose findings hide nothing leaves the mask as it was.
proof fn lemma_mask_kept(
    chars: Seq<char>,
    was: Seq<Mark>,
    now: Seq<Mark>,
    i: int,
    masked: Seq<char>,
)
    requires
        masked_as(chars, was, masked),
        step_marks(chars, i) is Some,
        now == was + step_marks(chars, i)->Some_0.0,
        chars[i] != '\\' && chars[i] != '[' && chars[i] != '(',
    ensures
        masked_as(chars, now, masked),
{
    let found = step_marks(chars, i)->Some_0.0;
    if found.len() == 0 {
        assert(now =~= was);
    } else {
        assert(now =~= was.push(found[0]));
        lemma_mask_push(chars, was, found[0], masked, masked);
    }
}

/// Where the members of the `[…]` class at `i` start: after `[` or `[^`.
pub(crate) open spec fn class_members(chars: Seq<char>, i: int) -> int {
    if i + 1 < chars.len() && chars[i + 1] == '^' {
        i + 2
    } else {
        i + 1
    }
}

/// The position after the `]` that closes a class whose next member is at `k`, or the end when
/// none does: a `]` that is the first member does not close it, nor does an escaped one.
pub(crate) open spec fn class_after(chars: Seq<char>, k: int, first: bool) -> int
    decreases chars.len() + 1 - k,
{
    if k >= chars.len() {
        chars.len() as int
    } else if chars[k] == ']' && !first {
        k + 1
    } else if chars[k] == '\\' {
        class_after(chars, k + 2, false)
    } else {
        class_after(chars, k + 1, false)
    }
}

} // verus!

/// Scan a `/regex/` body the way Lucene's `RegExp` reads it: the verified
/// kernel `scan_body` finds the constructs over the body's characters, and
/// the messages are written here from what it found.
pub(crate) fn scan_regex(body: &str) -> RegexScan {
    let chars: Vec<char> = body.chars().collect();
    let found = scan_body(body, &chars);
    let at = |i: usize| chars.get(i).copied().unwrap_or_default();
    let mut scan = RegexScan::default();
    for event in &found.events {
        let (start, len) = (event.at, event.len);
        let finding = |message: String| BodyFinding {
            at: start,
            len,
            message,
        };
        let next = at(event.from + 1);
        match event.found {
            Found::WordBoundary => scan.unsupported.push(finding(format!(
                "`\\{next}` is a PCRE word boundary; Lucene regular expressions have none, and Graylog refuses the query (\"invalid character class\"). Lucene regexps match the whole term: drop it, or use `.*` around the word"
            ))),
            Found::Backreference => scan.unsupported.push(finding(format!(
                "`\\{next}` is a PCRE backreference; Lucene reads it as the digit `{next}`, so the regex silently matches something else. Repeat the group's text instead"
            ))),
            Found::ClassBoundary => scan.unsupported.push(finding(format!(
                "`\\{next}` is not a Lucene character class; Graylog refuses the query (\"invalid character class\")"
            ))),
            Found::Quote => scan.quotes.push(finding(
                "`\"` starts a quoted literal in a Lucene regular expression, so the quotes are not matched as characters; escape each as `\\\"`".into(),
            )),
            Found::Group { end } => {
                let i = event.from;
                let prefix: String = chars
                    .get(i..end.min(i + 5))
                    .unwrap_or_default()
                    .iter()
                    .collect();
                let (kind, advice) = match at(i + 2) {
                    '=' | '!' => ("a lookahead", ""),
                    '<' if matches!(at(i + 3), '=' | '!') => ("a lookbehind", ""),
                    ':' => ("a non-capturing group", "; a plain `(…)` group is the same"),
                    '<' | 'P' => ("a named group", "; use a plain `(…)` group"),
                    _ => (
                        "an inline flag",
                        "; Lucene regexps are case-sensitive, so match a lower-cased copy of the field with lower-case text",
                    ),
                };
                scan.unsupported.push(finding(format!(
                    "`{prefix}…` is {kind}, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing{advice}"
                )));
            }
            Found::Operator => scan
                .operators
                .push(operator(at(event.from), start, len)),
        }
    }
    scan.masked = found.masked.into_iter().collect();
    scan
}

fn operator(c: char, at: usize, len: usize) -> BodyFinding {
    let meaning = match c {
        '#' => "the empty language (it matches nothing)",
        '&' => "intersection",
        '@' => "any string",
        '~' => "complement",
        '<' | '>' => "a numeric interval `<n-m>` or a named automaton",
        _ => "an operator",
    };
    BodyFinding {
        at,
        len,
        message: format!(
            "`{c}` is {meaning} in a Lucene regular expression, not the character, and Graylog's validator does not say so; escape it as `\\{c}`"
        ),
    }
}

/// Documentation of a built-in message field, a field the workspace declares
/// in `visibility.toml`, a Graylog Schema field (a declared field wins over a
/// schema field of the same name), or of `_exists_`.
pub fn field_docs(name: &str) -> Option<String> {
    if name == "_exists_" {
        return Some(format!(
            "**`_exists_`** (Graylog)\n\n`_exists_:field` matches messages that have the field.\n\n[Graylog docs]({DOCS})"
        ));
    }
    MESSAGE_FIELDS
        .iter()
        .find(|(n, _)| *n == name)
        .map(|(n, d)| format!("**`{n}`** (Graylog message field)\n\n{d}\n\n[Graylog docs]({DOCS})"))
        .or_else(|| {
            crate::graylog_schema::declared(name)
                .map(|f| crate::graylog_schema::declared_markdown(&f))
        })
        .or_else(|| crate::graylog_schema::field(name).map(crate::graylog_schema::markdown))
}

/// The built-in message fields, the workspace's declared fields, the Graylog
/// Schema's fields and `_exists_`, for completion.
pub fn completions() -> Vec<CompletionItem> {
    MESSAGE_FIELDS
        .iter()
        .map(|(n, d)| {
            CompletionItem::new(*n, CompletionKind::Property)
                .with_detail("Graylog message field")
                .with_docs(*d)
        })
        .chain(crate::graylog_schema::completions())
        .chain(std::iter::once(
            CompletionItem::new("_exists_", CompletionKind::Keyword)
                .with_detail("Graylog")
                .with_docs("`_exists_:field` matches messages that have the field."),
        ))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scan_finds_pcre_syntax_and_masks_it() {
        let s = scan_regex(r"(?i)cmd\b.*");
        assert_eq!(s.unsupported.len(), 2);
        assert_eq!(s.masked, r"(..)cmd\..*");
        let s = scan_regex(r"(?<=a)b(?!c)");
        assert_eq!(s.unsupported.len(), 2);
        assert!(s.unsupported[0].message.contains("lookbehind"));
        assert!(s.unsupported[1].message.contains("lookahead"));
        assert!(
            scan_regex(r"(a)\1").unsupported[0]
                .message
                .contains("backreference")
        );
        // In a class, `(?` and `\1` are members.
        assert!(scan_regex(r"[(?1]x").unsupported.is_empty());
        assert!(scan_regex(r"\\b\(?").unsupported.is_empty());
    }

    #[test]
    fn scan_finds_operators_outside_classes_quotes_and_intervals() {
        let at = |body: &str| -> Vec<usize> {
            scan_regex(body).operators.iter().map(|f| f.at).collect()
        };
        assert_eq!(at(".*f~g.*"), [3]);
        assert_eq!(at("a#b&c"), [1, 3]);
        assert_eq!(at(".*@contoso"), [2]);
        assert_eq!(at(r".*\@contoso[@]"), Vec::<usize>::new());
        assert_eq!(at("a<16-31>b"), Vec::<usize>::new());
        assert_eq!(at("a<+1-5>"), Vec::<usize>::new());
        assert_eq!(at("a<b"), [1]);
        assert_eq!(at("a>b"), [1]);
        assert_eq!(at(r"a\~b[<>#&~]"), Vec::<usize>::new());
        assert_eq!(at("\"a~b\""), Vec::<usize>::new());
        // Byte offsets past multibyte text.
        assert_eq!(at("é~"), [2]);
    }

    #[test]
    fn open_range_bounds_are_refused_with_a_rewrite() {
        let found = |q: &str| {
            crate::analyze_with(q, crate::Dialect::Graylog)
                .diagnostics
                .into_iter()
                .filter(|d| d.code == codes::GRAYLOG_OPEN_RANGE)
                .map(|d| (d.message, d.range))
                .collect::<Vec<_>>()
        };
        let upper = found("bytes:[1 TO *]");
        assert_eq!(upper.len(), 1);
        assert!(upper[0].0.ends_with("write `bytes:>=1`"), "{upper:?}");
        assert_eq!(
            (upper[0].1.start.character, upper[0].1.end.character),
            (12, 13)
        );
        let lower = found("bytes:{* TO 5}");
        assert!(lower[0].0.ends_with("write `bytes:<5`"), "{lower:?}");
        let both = found("é:[* TO *]");
        assert_eq!(both.len(), 2);
        assert!(both[0].0.ends_with("write `_exists_:é`"), "{both:?}");
        assert!(found("bytes:[1 TO 5]").is_empty());
        assert!(
            crate::analyze_with("bytes:[1 TO *]", crate::Dialect::Elastic)
                .diagnostics
                .iter()
                .all(|d| d.code != codes::GRAYLOG_OPEN_RANGE)
        );
    }

    /// The characters the interval scans read over a whole scan of `body`.
    fn angle_reads(body: &str) -> usize {
        let chars: Vec<char> = body.chars().collect();
        scan_body(body, &chars).reads
    }

    #[test]
    fn angles_are_read_in_linear_time() {
        // Each `<` looked for its `>` to the end of the body: `<<<…<` read
        // the body once per `<`.
        for body in [
            "<".repeat(4096),
            "<".repeat(4096) + ">",
            "<1".repeat(2048) + "-2>",
        ] {
            let reads = angle_reads(&body);
            assert!(
                reads <= 2 * body.len(),
                "{reads} reads of {} chars",
                body.len()
            );
        }
        assert_eq!(
            scan_regex("<<1-2><+3-4>x<5-6")
                .operators
                .iter()
                .map(|f| f.at)
                .collect::<Vec<_>>(),
            [0, 13]
        );
    }

    /// The state of one `scan_regex`: the body as characters, what was found, and the
    /// masked copy.
    struct ScannerAsBefore {
        chars: Vec<(usize, char)>,
        body_len: usize,
        scan: RegexScan,
        masked: Vec<char>,
    }

    impl ScannerAsBefore {
        /// The byte offset of character `i` (the body's length past the end).
        fn byte(&self, i: usize) -> usize {
            self.chars.get(i).map_or(self.body_len, |c| c.0)
        }

        /// The bytes between characters `from` and `to`.
        fn width(&self, from: usize, to: usize) -> usize {
            self.byte(to) - self.byte(from)
        }

        /// A `\x` escape at `i`; the position after it, or `None` at the end of the
        /// body (a trailing backslash ends the scan).
        fn escape(&mut self, i: usize) -> Option<usize> {
            let &(_, next) = self.chars.get(i + 1)?;
            match next {
                'b' | 'B' => {
                    self.scan.unsupported.push(BodyFinding {
                        at: self.byte(i),
                        len: self.width(i, i + 2),
                        message: format!(
                            "`\\{next}` is a PCRE word boundary; Lucene regular expressions have none, and Graylog refuses the query (\"invalid character class\"). Lucene regexps match the whole term: drop it, or use `.*` around the word"
                        ),
                    });
                    self.masked[i + 1] = '.';
                }
                '1'..='9' => self.scan.unsupported.push(BodyFinding {
                    at: self.byte(i),
                    len: self.width(i, i + 2),
                    message: format!(
                        "`\\{next}` is a PCRE backreference; Lucene reads it as the digit `{next}`, so the regex silently matches something else. Repeat the group's text instead"
                    ),
                }),
                _ => {}
            }
            Some(i + 2)
        }

        /// A `[...]` class at `i`; the position after it.
        fn class(&mut self, mut i: usize) -> usize {
            // The first member after `[` or `[^` may be `]`.
            i += 1;
            if self.chars.get(i).is_some_and(|c| c.1 == '^') {
                i += 1;
            }
            let mut first = true;
            while i < self.chars.len() && (first || self.chars[i].1 != ']') {
                first = false;
                if self.chars[i].1 == '\\' {
                    if let Some(&(_, n @ ('b' | 'B'))) = self.chars.get(i + 1) {
                        self.scan.unsupported.push(BodyFinding {
                            at: self.byte(i),
                            len: self.width(i, i + 2),
                            message: format!(
                                "`\\{n}` is not a Lucene character class; Graylog refuses the query (\"invalid character class\")"
                            ),
                        });
                        self.masked[i + 1] = '.';
                    }
                    i += 1;
                }
                i += 1;
            }
            i + 1
        }

        /// A `"..."` quoted literal at `i`; the position after it.
        fn quoted(&mut self, mut i: usize) -> usize {
            let open = i;
            i += 1;
            while i < self.chars.len() && self.chars[i].1 != '"' {
                i += 1;
            }
            if i < self.chars.len() {
                self.scan.quotes.push(BodyFinding {
                    at: self.byte(open),
                    len: self.width(open, i + 1),
                    message: "`\"` starts a quoted literal in a Lucene regular expression, so the quotes are not matched as characters; escape each as `\\\"`".into(),
                });
            }
            i + 1
        }

        /// A `(?…)` group prefix at `i`; the position after the prefix.
        fn group_prefix(&mut self, i: usize) -> usize {
            // `(?…)`: flags, a non-capturing or named group, or a
            // lookaround. Mask the `?…` prefix up to the group's body.
            let chars = &self.chars;
            let start = i + 1;
            let mut end = start + 1;
            while end < chars.len()
                && (chars[end].1.is_ascii_alphanumeric()
                    || matches!(chars[end].1, '_' | '<' | '>' | '=' | '!' | ':' | '-'))
            {
                end += 1;
            }
            let prefix: String = chars[i..end.min(i + 5)].iter().map(|c| c.1).collect();
            let (kind, advice) = match chars.get(start + 1).map(|c| c.1) {
                Some('=' | '!') => ("a lookahead", ""),
                Some('<') if matches!(chars.get(start + 2).map(|c| c.1), Some('=' | '!')) => {
                    ("a lookbehind", "")
                }
                Some(':') => ("a non-capturing group", "; a plain `(…)` group is the same"),
                Some('<' | 'P') => ("a named group", "; use a plain `(…)` group"),
                _ => (
                    "an inline flag",
                    "; Lucene regexps are case-sensitive, so match a lower-cased copy of the field with lower-case text",
                ),
            };
            self.scan.unsupported.push(BodyFinding {
                at: self.byte(i),
                len: self.width(i, start + 1),
                message: format!(
                    "`{prefix}…` is {kind}, which Lucene regular expressions do not have: Lucene reads `?` and what follows as text, so the regex silently matches nothing{advice}"
                ),
            });
            for m in self.masked.iter_mut().take(end).skip(start) {
                *m = '.';
            }
            end
        }

        /// A `<` at `i`: a numeric interval `<n-m>` is fine, an operator is not;
        /// the position after it. An interval holds digits, signs and a `-`
        /// alone, so the scan stops at the first other character: looking for the
        /// `>` past it read the rest of the body again for every `<`.
        fn angle(&mut self, i: usize) -> usize {
            let chars = &self.chars;
            let mut j = i + 1;
            while j < chars.len() && matches!(chars[j].1, '0'..='9' | '+' | '-') {
                j += 1;
            }
            let interval = j < chars.len() && chars[j].1 == '>' && {
                let inner: String = chars[i + 1..j].iter().map(|c| c.1).collect();
                numeric_interval_as_before(&inner)
            };
            if interval {
                j + 1
            } else {
                let found = operator('<', self.byte(i), self.width(i, i + 1));
                self.scan.operators.push(found);
                i + 1
            }
        }
    }

    /// The scan as it was before the proof (#2647): `char_indices` and the
    /// messages built where each construct is found. Lucene's `RegExp` reads it: `\` escapes
    /// the next character, `[...]` is a class (its first member may be `]`),
    /// `"..."` a quoted literal, `<n-m>` a numeric interval.
    fn scan_regex_as_before(body: &str) -> RegexScan {
        let chars: Vec<(usize, char)> = body.char_indices().collect();
        let masked: Vec<char> = chars.iter().map(|&(_, c)| c).collect();
        let mut scanner = ScannerAsBefore {
            chars,
            body_len: body.len(),
            scan: RegexScan::default(),
            masked,
        };
        let mut i = 0;
        while i < scanner.chars.len() {
            let c = scanner.chars[i].1;
            i = match c {
                '\\' => {
                    let Some(next) = scanner.escape(i) else {
                        break;
                    };
                    next
                }
                '[' => scanner.class(i),
                '"' => scanner.quoted(i),
                '(' if scanner.chars.get(i + 1).is_some_and(|c| c.1 == '?') => {
                    scanner.group_prefix(i)
                }
                '#' | '&' | '@' | '~' | '>' => {
                    let found = operator(c, scanner.byte(i), scanner.width(i, i + 1));
                    scanner.scan.operators.push(found);
                    i + 1
                }
                '<' => scanner.angle(i),
                _ => i + 1,
            };
        }
        scanner.scan.masked = scanner.masked.into_iter().collect();
        scanner.scan
    }

    fn numeric_interval_as_before(inner: &str) -> bool {
        let Some((lo, hi)) = inner.split_once('-') else {
            return false;
        };
        let whole = |s: &str| {
            let digits = s.strip_prefix('+').unwrap_or(s);
            !digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit())
        };
        whole(lo) && whole(hi)
    }

    /// Bodies over the characters the scan tells apart, every one up to four
    /// long, then longer ones from a fixed generator.
    fn bodies() -> Vec<String> {
        let alphabet = [
            "\\", "b", "B", "1", "[", "]", "^", "\"", "(", "?", "<", "=", "!", ":", "P", ">", "#",
            "-", "2", "+", "é", "😀", "x",
        ];
        let mut all = vec![String::new()];
        let mut frontier = vec![String::new()];
        for _ in 0..4 {
            let mut next = Vec::new();
            for p in &frontier {
                for a in alphabet {
                    next.push(format!("{p}{a}"));
                }
            }
            all.extend(next.iter().cloned());
            frontier = next;
        }
        let mut seed: u64 = 0x2647;
        for _ in 0..20_000 {
            let mut body = String::new();
            for _ in 0..(seed % 24) {
                seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
                body.push_str(alphabet[usize::try_from(seed >> 33).unwrap_or(0) % alphabet.len()]);
            }
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            all.push(body);
        }
        all
    }

    #[test]
    fn the_proved_scan_is_the_scan_before_it() {
        for body in bodies() {
            let (now, before) = (scan_regex(&body), scan_regex_as_before(&body));
            assert_eq!(now.unsupported, before.unsupported, "{body:?}");
            assert_eq!(now.operators, before.operators, "{body:?}");
            assert_eq!(now.quotes, before.quotes, "{body:?}");
            assert_eq!(now.masked, before.masked, "{body:?}");
            assert_eq!(now.masked.len(), body.len(), "{body:?}");
        }
    }

    #[test]
    fn scan_finds_quoted_literals() {
        let s = scan_regex(r#"a"b c"d"#);
        assert_eq!(s.quotes.len(), 1);
        assert_eq!((s.quotes[0].at, s.quotes[0].len), (1, 5));
        assert!(scan_regex(r#"a\"b"#).quotes.is_empty());
        assert!(scan_regex(r#"["]"#).quotes.is_empty());
    }

    #[test]
    fn wildcards_become_regexes() {
        assert_eq!(regex_for("*cmd.exe"), r".*cmd\.exe");
        assert_eq!(regex_for("?a\\*"), r".a\*");
    }

    #[test]
    fn fields_are_documented() {
        assert!(field_docs("message").unwrap().contains("Analysed"));
        assert!(field_docs("_exists_").is_some());
        assert!(field_docs("EventID").is_none());
        assert!(field_docs("source_ip").is_some());
        assert_eq!(
            completions().len(),
            MESSAGE_FIELDS.len() + crate::graylog_schema::fields().len() + 1
        );
    }
}

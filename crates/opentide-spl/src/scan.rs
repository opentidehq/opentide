//! Lexical helpers the SPL checks share: pipeline segments, subsearches,
//! comments, quoted strings and macros. They work on byte offsets into the
//! authored text and never rewrite it.

use super::Catalog;
use crate::lexer::escaped_at;
#[cfg(verus_keep_ghost)]
use crate::lexer::{escaped_quote, lemma_rule, open_tick, pad, pad_start, rule_of};
#[cfg(verus_keep_ghost)]
use opentide_parse::{QuoteRule, lemma_quoted, quoted_ref as kernel_quoted_ref, reach, res};
#[cfg(verus_keep_ghost)]
use opentide_spec::{Work, no_work, paid};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

pub(crate) fn split_segments(source: &str, start: usize, end: usize) -> Vec<(usize, usize)> {
    let bytes = source.as_bytes();
    let mut i = start;
    let mut seg_start = start;
    let mut brackets = 0i32;
    let mut segs = Vec::new();
    while i < end {
        if let Some(next) = skip_hidden(source, i, end) {
            i = next;
            continue;
        }
        match bytes[i] {
            // Parentheses are not counted: Splunk splits on `|` inside them.
            b'|' if brackets == 0 => {
                segs.push((seg_start, i));
                seg_start = i + 1;
            }
            b'[' => brackets += 1,
            b']' if brackets > 0 => brackets -= 1,
            _ => {}
        }
        i += 1;
    }
    if seg_start < end {
        segs.push((seg_start, end));
    }
    segs
}

pub(crate) fn command_word(
    source: &str,
    start: usize,
    end: usize,
) -> (String, Option<(usize, usize)>) {
    let bytes = source.as_bytes();
    // After whitespace and comments: a comment is trivia, so one before the command does not
    // hide it (#2803).
    let i = skip_ws_and_comments(source, start, end);
    if i >= end {
        return (String::new(), None);
    }
    let mut i = i;
    let c = bytes[i];
    if !(c.is_ascii_alphabetic() || c == b'_') {
        return (String::new(), None);
    }
    let word_start = i;
    i += 1;
    while i < end && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
        i += 1;
    }
    (
        cut(source, word_start, i).to_string(),
        Some((word_start, i)),
    )
}

use opentide_core::text::cut;

pub(crate) fn skip_ws_and_comments(source: &str, mut i: usize, end: usize) -> usize {
    let bytes = source.as_bytes();
    loop {
        while i < end && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if let Some(next) = crate::hidden::comment_end_at(source, i, end) {
            i = next;
            continue;
        }
        break;
    }
    i
}

pub(crate) fn read_word(source: &str, i: usize, end: usize) -> Option<(usize, usize)> {
    let bytes = source.as_bytes();
    if i >= end || !(bytes[i].is_ascii_alphabetic() || bytes[i] == b'_') {
        return None;
    }
    let mut j = i + 1;
    while j < end && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
        j += 1;
    }
    Some((i, j))
}

/// `end`, no further than the end of `bytes`: a scan never reads past the
/// text.
#[verus_spec(r => ensures r == stop_at(bytes@, end as int))]
fn within(bytes: &[u8], end: usize) -> usize {
    core::cmp::min(end, bytes.len())
}

/// The end of the hidden text (a comment, a quoted string, a macro) that
/// starts at `i`, before `end`; `None` if none starts there. A quote or a
/// backtick that a backslash escapes is text (#5020); a comment's three
/// backticks are not.
#[verus_spec(r =>
    ensures
        opt(r) == skip_ref(source.spec_bytes(), i as int, end as int),
        r matches Some(next) ==> i < next <= end && i < source.spec_bytes().len() && opens_hidden(
            source.spec_bytes()[i as int],
        ),
)]
pub(crate) fn skip_hidden(source: &str, i: usize, end: usize) -> Option<usize> {
    proof! {
        lemma_skip_ref(source.spec_bytes(), i as int, end as int);
    }
    if let Some(next) = skip_comment(source, i, end) {
        return Some(next);
    }
    let bytes = source.as_bytes();
    let stop = within(bytes, end);
    if i >= stop {
        return None;
    }
    if bytes[i] == b'"' || bytes[i] == b'\'' {
        if escaped_at(bytes, i) {
            return None;
        }
        return Some(end_quoted(bytes, i, stop));
    }
    if bytes[i] == b'`' {
        return macro_end(bytes, i, stop);
    }
    None
}

/// The end of the ```` ``` ```` comment that starts at `i`; `None` if no run of three starts
/// there, or the comment is not closed before `end` (the lexer reads none either: #2840).
#[verus_spec(r =>
    ensures
        opt(r) == comment_ref(source.spec_bytes(), i as int, end as int),
        r matches Some(next) ==> i < next <= end && i < source.spec_bytes().len()
            && source.spec_bytes()[i as int] == 0x60u8,
)]
pub(crate) fn skip_comment(source: &str, i: usize, end: usize) -> Option<usize> {
    let bytes = source.as_bytes();
    let stop = within(bytes, end);
    if stop.saturating_sub(i) >= 3
        && bytes[i] == b'`'
        && bytes[i + 1] == b'`'
        && bytes[i + 2] == b'`'
    {
        let mut j = i + 3;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i + 3 <= j <= stop,
                stop <= bytes@.len(),
                stop == stop_at(bytes@, end as int),
                comment_close(bytes@, j as int, stop as int) == comment_close(
                    bytes@,
                    i + 3,
                    stop as int,
                ),
                comment_shut(bytes@, j as int, stop as int) == comment_shut(
                    bytes@,
                    i as int + 3,
                    stop as int,
                ),
            decreases stop - j,
        ))]
        while stop - j >= 3 && !(bytes[j] == b'`' && bytes[j + 1] == b'`' && bytes[j + 2] == b'`') {
            j += 1;
        }
        proof! {
            lemma_comment_close(bytes@, i + 3, stop as int);
        }
        if stop - j >= 3 {
            // Splunk ends a comment at the first three backticks: a fourth opens a macro (#5018).
            return Some(j + 3);
        }
        // No closing run: no comment (the lexer reads none either).
        return None;
    }
    None
}

/// The end of the quoted string that starts at `start` (its quote, `\`
/// escaping the byte after it), or `end` if it is not closed
/// before.
#[verus_spec(r =>
    ensures
        r == quoted_ref(bytes@, start as int, end as int),
        r <= end,
        start < end && start < bytes@.len() ==> start < r,
)]
pub(crate) fn end_quoted(bytes: &[u8], start: usize, end: usize) -> usize {
    let stop = within(bytes, end);
    if start >= stop {
        return stop;
    }
    let quote = bytes[start];
    let mut i = start + 1;
    proof! {
        lemma_quote_close(bytes@, i as int, stop as int, quote);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start < i <= stop,
            stop <= end,
            stop <= bytes@.len(),
            stop == stop_at(bytes@, end as int),
            quote == bytes@[start as int],
            quote_close(bytes@, i as int, stop as int, quote) == quote_close(
                bytes@,
                start + 1,
                stop as int,
                quote,
            ),
        decreases stop - i,
    ))]
    while i < stop {
        if bytes[i] == b'\\' {
            if stop - i <= 2 {
                return stop;
            }
            i += 2;
        } else if bytes[i] == quote {
            return i + 1;
        } else {
            i += 1;
        }
    }
    stop
}

/// `pad_to`, read: past the spaces and tabs at `i`, no further than `stop`.
#[verus_spec(r =>
    requires
        i <= stop <= bytes@.len(),
    ensures
        i <= r <= stop,
        r == pad_to(bytes@, i as int, stop as int),
)]
fn pad_of(bytes: &[u8], i: usize, stop: usize) -> usize {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= j <= stop,
            stop <= bytes@.len(),
            pad_to(bytes@, j as int, stop as int) == pad_to(bytes@, i as int, stop as int),
        decreases stop - j,
    ))]
    while j < stop && (bytes[j] == b' ' || bytes[j] == b'\t') {
        j += 1;
    }
    j
}

/// The end of the macro that starts at the backtick at `start`, before `end`: the lexer's rule
/// (a name, then a closing backtick or `(` arguments ending in `)` and a closing backtick).
/// `None` for a backtick that opens no macro: the lexer reads it as a stray character, or as text
/// where a backslash escapes it. An escaped backtick does not end the arguments either (#5020).
#[verus_spec(r =>
    ensures
        opt(r) == macro_ref(bytes@, start as int, end as int),
        r matches Some(n) ==> start < n <= end && n <= bytes@.len(),
)]
pub(crate) fn macro_end(bytes: &[u8], start: usize, end: usize) -> Option<usize> {
    let stop = within(bytes, end);
    proof! {
        lemma_macro_ref(bytes@, start as int, end as int);
    }
    if start >= stop || bytes[start] != b'`' || escaped_at(bytes, start) {
        return None;
    }
    let from = pad_of(bytes, start + 1, stop);
    let mut i = from;
    proof! {
        lemma_name_end(bytes@, i as int, stop as int);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= stop,
            stop <= bytes@.len(),
            name_end(bytes@, i as int, stop as int) == name_end(
                bytes@,
                from as int,
                stop as int,
            ),
        decreases stop - i,
    ))]
    while i < stop
        // Lower case first: the common byte of a macro's name ends the test soonest.
        && ((b'a' <= bytes[i] && bytes[i] <= b'z') || bytes[i] == b'_'
            || (b'0' <= bytes[i] && bytes[i] <= b'9') || (b'A' <= bytes[i] && bytes[i] <= b'Z'))
    {
        i += 1;
    }
    if i == from || i >= stop {
        return None;
    }
    if bytes[i] != b'(' {
        let bare = pad_of(bytes, i, stop);
        return if bare < stop && bytes[bare] == b'`' {
            Some(bare + 1)
        } else {
            None
        };
    }
    let open = i;
    let mut j = open + 1;
    proof! {
        lemma_first_tick(bytes@, j as int, stop as int);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            open + 1 <= j <= stop,
            stop <= bytes@.len(),
            first_tick(bytes@, j as int, stop as int) == first_tick(
                bytes@,
                open as int + 1,
                stop as int,
            ),
        decreases stop - j,
    ))]
    while j < stop && (bytes[j] != b'`' || escaped_at(bytes, j)) {
        j += 1;
    }
    if j >= stop {
        return None;
    }
    // Where the arguments end, without the padding before the backtick.
    let mut last = j;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            open + 1 <= last <= j < stop,
            stop <= bytes@.len(),
            pad_start(bytes@, open as int + 1, last as int) == pad_start(
                bytes@,
                open as int + 1,
                j as int,
            ),
        decreases last,
    ))]
    while last > open + 1 && (bytes[last - 1] == b' ' || bytes[last - 1] == b'\t') {
        last -= 1;
    }
    if bytes[last - 1] != b')' {
        return None;
    }
    Some(j + 1)
}

/// What [`quote_scan`] remembers of the window `..stop` of a text, per quote
/// kind: the starts `lo..hi` of a quote of that kind whose string the quote
/// kernel leaves unclosed in the window, at `hi` (`miss_ok`).
#[verus_verify]
#[derive(Clone, Copy)]
pub(crate) struct Miss {
    lo: usize,
    hi: usize,
}

/// Whether the quote at `start` has its closing quote inside the memo's
/// window: [`quote_scan`]'s answer, closed or not.
#[verus_spec(r =>
    requires
        old(memo).wf(bytes@),
        start < bytes@.len(),
        bytes@[start as int] == 0x22u8 || bytes@[start as int] == 0x27u8,
    ensures
        final(memo).wf(bytes@),
        final(memo).stop() == old(memo).stop(),
        r == (start < old(memo).stop() && kernel_quoted_ref(
            window(bytes@, old(memo).stop()),
            rule_of(bytes@[start as int]),
            start + 1,
        ) is Ok),
        old(memo).work().front <= start + 1 ==> paid(
            2,
            old(memo).work(),
            final(memo).work(),
            start as int,
            start as int + 1,
        ),
        old(memo).work().reads <= final(memo).work().reads,
)]
pub(crate) fn quote_closes(bytes: &[u8], start: usize, memo: &mut NoClose) -> bool {
    quote_scan(bytes, start, memo).is_ok()
}

#[cfg(test)]
impl NoClose {
    /// The memo's misses, `(lo, hi)` per kind (`"` then `'`).
    pub(crate) fn misses(&self) -> [(usize, usize); 2] {
        [
            (self.double.lo, self.double.hi),
            (self.single.lo, self.single.hi),
        ]
    }

    /// A memo over `..end` that holds the given misses, true or not: the tests' way to see
    /// that a start in one is answered from it.
    pub(crate) fn with_misses(
        bytes: &[u8],
        end: usize,
        double: (usize, usize),
        single: (usize, usize),
    ) -> Self {
        let mut memo = Self::new(bytes, end);
        memo.double = Miss {
            lo: double.0,
            hi: double.1,
        };
        memo.single = Miss {
            lo: single.0,
            hi: single.1,
        };
        memo
    }
}

/// The end of the `[ ... ]` subsearch that opens at `start` (past its `]`).
pub(crate) fn end_of_brackets(source: &str, start: usize, end: usize) -> usize {
    if let Some(close) = closing_bracket(source, start) {
        return if close < end { close + 1 } else { end };
    }
    count_nested_scan();
    let bytes = source.as_bytes();
    let mut depth = 0i32;
    let mut i = start;
    while i < end {
        if let Some(next) = skip_hidden(source, i, end) {
            i = next;
            continue;
        }
        match bytes[i] {
            b'[' => depth += 1,
            b']' => {
                depth -= 1;
                if depth == 0 {
                    return i + 1;
                }
            }
            _ => {}
        }
        i += 1;
    }
    end
}

/// Whether the stage that starts at byte `start` of the source can run a command. The
/// query's first stage with no leading `|` cannot: it is search terms, whatever its first
/// word is (`transaction=a`, `append *fail`), as the parser reads it (`parser::first_stage`).
/// A later stage, and a subsearch's body, start past byte 0.
pub(crate) fn runs_a_command(start: usize) -> bool {
    start > 0
}

/// The stage that reads the index: the first stage when the pipeline does
/// not start with `|` (Splunk runs it as `search`), in a subsearch one that names no
/// command, or a leading
/// `| search ...`. A leading `| tstats`, `| inputlookup` and the like read no
/// raw events, and every later stage filters results already in the pipeline.
pub(crate) fn base_search(
    source: &str,
    segments: &[(usize, usize)],
    catalog: &Catalog,
) -> Option<(usize, usize)> {
    let blank = |&(s, e): &(usize, usize)| skip_ws_and_comments(source, s, e) >= e;
    let first = *segments.first()?;
    if !blank(&first) {
        if !runs_a_command(first.0) {
            return Some(first);
        }
        let (word, span) = command_word(source, first.0, first.1);
        let is_command = span.is_some_and(|(_, word_end)| {
            catalog.command(&word).is_some() && !is_field(source, word_end, first.1)
        });
        return (!is_command || word.eq_ignore_ascii_case("search")).then_some(first);
    }
    // A leading `|`: only an explicit `search` reads the index.
    let second = *segments.get(1)?;
    let (word, _) = command_word(source, second.0, second.1);
    word.eq_ignore_ascii_case("search").then_some(second)
}

/// Whether the word ending at `at` is a field (`stats=1`), not a command.
pub(crate) fn is_field(source: &str, at: usize, end: usize) -> bool {
    let i = skip_ws_and_comments(source, at, end);
    matches!(source.as_bytes().get(i), Some(b'=' | b'!' | b'<' | b'>'))
}

// The walk's depth cut is the parser's: its `MAX_DEPTH` over what one
// subsearch costs.
const _: () = assert!(
    MAX_SUBSEARCH_DEPTH
        == (crate::parser::MAX_DEPTH / crate::parser::SUBSEARCH_WEIGHT_LEVELS) as usize
);

/// When a stage's subsearches are walked: before its own checks or after.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Order {
    SubsearchesFirst,
    StageFirst,
}

/// What a walk skips as text that cannot open or close a subsearch or end a
/// stage (comments, quoted strings, macros): `skip_hidden`'s shape, as the
/// tests' byte-by-byte references take it.
#[cfg(test)]
pub(crate) type Hidden = fn(&str, usize, usize) -> Option<usize>;

/// The hidden-text rule a walk skips with: `skip_hidden`. A closed set, so
/// the proof reads what each does; tests add the copies they check against.
#[verus_verify]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum HiddenRule {
    /// `skip_hidden`: comments, quoted strings and macros.
    Scan,
    /// The search operators' copy of the rule, as it was.
    #[cfg(test)]
    Own,
    /// `skip_hidden`, counting the bytes it is asked at.
    #[cfg(test)]
    Counting,
}

/// The end of the hidden text `rule` finds at `i`, before `end`.
#[verus_spec(r => ensures opt(r) == skip_ref(source.spec_bytes(), i as int, end as int))]
pub(crate) fn hides(rule: HiddenRule, source: &str, i: usize, end: usize) -> Option<usize> {
    match rule {
        HiddenRule::Scan => skip_hidden(source, i, end),
        #[cfg(test)]
        HiddenRule::Own => crate::search_operators::skip_hidden_own(source, i, end),
        #[cfg(test)]
        HiddenRule::Counting => plan_tests::counting(source, i, end),
    }
}

/// The first byte of `i..end` that `bracket_pairs` stops at, or `end`.
#[verus_spec(r =>
    requires
        i <= end <= bytes@.len(),
    ensures
        i <= r <= end,
        r < end ==> pair_stop(bytes@[r as int]),
        forall|k: int| i <= k < r ==> !pair_stop(#[trigger] bytes@[k]),
)]
fn next_pair_stop(bytes: &[u8], i: usize, end: usize) -> usize {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= j <= end <= bytes@.len(),
            forall|k: int| i <= k < j ==> !pair_stop(#[trigger] bytes@[k]),
        decreases end - j,
    ))]
    while j < end && !matches!(bytes[j], b'"' | b'\'' | b'`' | b'[' | b']') {
        j += 1;
    }
    j
}

/// The first byte of `i..end` that `top_level` stops at, or `end`.
#[verus_spec(r =>
    requires
        i <= end <= bytes@.len(),
    ensures
        i <= r <= end,
        r < end ==> stage_stop(bytes@[r as int]),
        forall|k: int| i <= k < r ==> !stage_stop(#[trigger] bytes@[k]),
)]
fn next_stage_stop(bytes: &[u8], i: usize, end: usize) -> usize {
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= j <= end <= bytes@.len(),
            forall|k: int| i <= k < j ==> !stage_stop(#[trigger] bytes@[k]),
        decreases end - j,
    ))]
    while j < end && !matches!(bytes[j], b'"' | b'\'' | b'`' | b'|' | b'[') {
        j += 1;
    }
    j
}

/// Every `[` of `start..end` and the `]` that closes it, found in one pass;
/// a `[` never closed is absent.
#[verus_spec(r =>
    ensures
        r@ == pairs_ref(source.spec_bytes(), start as int, end as int),
        nested(r@),
        vstd::std_specs::hash::hash_map_inv(&r),
)]
pub(crate) fn bracket_pairs(
    source: &str,
    (start, end): (usize, usize),
    rule: HiddenRule,
) -> std::collections::HashMap<usize, usize> {
    let bytes = source.as_bytes();
    proof_decl! { let ghost b = bytes@; }
    let stop = within(bytes, end);
    let mut open: Vec<usize> = Vec::new();
    let mut pairs = std::collections::HashMap::new();
    let mut i = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b == bytes@,
            b == source.spec_bytes(),
            stop == stop_at(b, end as int),
            stop <= b.len(),
            start <= i,
            vstd::std_specs::hash::hash_map_inv(&pairs),
            pairs_state(open@, pairs@, i as int),
            pairs_scan(b, i as int, stop as int, open@, pairs@) == pairs_ref(b, start as int, end as int),
        decreases stop - i,
    ))]
    while i < stop {
        let j = next_pair_stop(bytes, i, stop);
        proof! {
            lemma_pairs_jump(b, i as int, j as int, stop as int, open@, pairs@);
        }
        i = j;
        if i < stop {
            proof! {
                lemma_skip_ref(b, i as int, stop as int);
            }
            match hides(rule, source, i, stop) {
                Some(next) => {
                    i = next;
                }
                None => {
                    if bytes[i] == b'[' {
                        open.push(i);
                    } else if bytes[i] == b']' {
                        proof_decl! { let ghost was = open@; }
                        proof_decl! { let ghost found = pairs@; }
                        if let Some(at) = open.pop() {
                            pairs.insert(at, i);
                            proof! {
                                assert(pairs@ == found.insert(at, i));
                                assert(at == was.last());
                                assert(open@ == was.drop_last());
                                assert forall|k: int| 0 <= k < was.len() implies #[trigger] was[k] <= at by {
                                    if k < was.len() - 1 {
                                        assert(was[k] < was[was.len() - 1]);
                                    }
                                }
                                assert forall|k: int, a: usize|
                                    0 <= k < open@.len() && #[trigger] pairs@.contains_key(a) implies pairs@[a]
                                    < #[trigger] open@[k] || open@[k] < a by {
                                    assert(open@[k] == was[k]);
                                    assert(was[k] < at);
                                    if a != at {
                                        assert(found.contains_key(a));
                                    }
                                }
                                assert forall|a: usize, c: usize|
                                    #[trigger] pairs@.contains_key(a) && #[trigger] pairs@.contains_key(c)
                                        && a < c implies pairs@[a] < c || pairs@[c] < pairs@[a] by {
                                    if a == at {
                                        assert(found.contains_key(c));
                                    } else if c == at {
                                        assert(found.contains_key(a));
                                    }
                                }
                            };
                        }
                    }
                    i += 1;
                }
            }
        }
    }
    proof! {
        assert(pairs_scan(b, i as int, stop as int, open@, pairs@) == pairs@);
    }
    pairs
}

/// The stages of `start..end` and, with `inner`, the subsearches of it, at
/// its top level (`stages_ref`): a subsearch is jumped over by its pair,
/// never rescanned (each level of a walk read all the text nested inside
/// it). After a `[` never closed nothing splits, and it opens no subsearch,
/// as before.
#[expect(
    clippy::collapsible_match,
    reason = "Verus takes no match guards with bindings here"
)]
#[verus_spec(r =>
    requires
        vstd::std_specs::hash::hash_map_inv(pairs),
    ensures
        r@ == stages_ref(source.spec_bytes(), start, end as int, inner, pairs@),
)]
fn top_level(
    source: &str,
    (start, end): (usize, usize),
    rule: HiddenRule,
    pairs: &std::collections::HashMap<usize, usize>,
    inner: bool,
) -> Vec<(usize, usize)> {
    let bytes = source.as_bytes();
    proof_decl! { let ghost b = bytes@; }
    let stop = within(bytes, end);
    let mut out: Vec<(usize, usize)> = Vec::new();
    let mut stage_start = start;
    let mut i = start;
    // A `[` never closed: nothing after it splits.
    let mut cut = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b == bytes@,
            b == source.spec_bytes(),
            stop == stop_at(b, end as int),
            stop <= b.len(),
            start <= i,
            vstd::std_specs::hash::hash_map_inv(pairs),
            cut ==> i < stop,
            stages_scan(b, start as int, stop as int, inner, pairs@, Seq::empty(), start) == if cut {
                (out@, stage_start)
            } else {
                stages_scan(b, i as int, stop as int, inner, pairs@, out@, stage_start)
            },
        decreases stop - i + if cut { 0int } else { 1int },
    ))]
    while !cut && i < stop {
        let j = next_stage_stop(bytes, i, stop);
        proof! {
            lemma_stages_jump(b, i as int, j as int, stop as int, inner, pairs@, out@, stage_start);
        }
        i = j;
        if i < stop {
            proof! {
                lemma_skip_ref(b, i as int, stop as int);
            }
            match hides(rule, source, i, stop) {
                Some(next) => {
                    i = next;
                }
                None => {
                    if bytes[i] == b'|' && !inner {
                        out.push((stage_start, i));
                        stage_start = i + 1;
                        i += 1;
                    } else if bytes[i] == b'[' {
                        match pairs.get(&i) {
                            Some(&close) => {
                                if i <= close && close < stop {
                                    if inner {
                                        out.push((i + 1, close));
                                    }
                                    i = close + 1;
                                } else {
                                    cut = true;
                                }
                            }
                            None => {
                                cut = true;
                            }
                        }
                    } else {
                        i += 1;
                    }
                }
            }
        }
    }
    if !inner && stage_start < stop {
        out.push((stage_start, stop));
    }
    out
}

/// Subsearches nested deeper than the parser accepts (its `MAX_DEPTH` over
/// what one subsearch costs: 256 levels) are not walked: the parser has
/// reported the query, and every level a walk descends rescans the text
/// inside it.
#[verus_verify]
pub(crate) const MAX_SUBSEARCH_DEPTH: usize = 256;

/// Plans the pipeline `range` at `depth`, its subsearches after it: it is
/// pipeline `frames.len()` on entry. `scans` counts the stage scans.
#[expect(
    clippy::too_many_lines,
    reason = "two loops and the invariants they carry"
)]
#[verus_spec(
    requires
        vstd::std_specs::hash::hash_map_inv(pairs),
        1 <= depth <= MAX_SUBSEARCH_DEPTH + 1,
    ensures
        final(frames)@.len() > old(frames)@.len(),
        forall|i: int| 0 <= i < old(frames)@.len() ==> #[trigger] final(frames)@[i] == old(frames)@[i],
        built(
            source.spec_bytes(),
            pairs@,
            final(frames)@,
            old(frames)@.len() as int,
            range,
            depth as int,
        ),
    decreases MAX_SUBSEARCH_DEPTH + 1 - depth,
)]
fn plan_pipeline(
    source: &str,
    range: (usize, usize),
    rule: HiddenRule,
    pairs: &std::collections::HashMap<usize, usize>,
    depth: usize,
    frames: &mut Vec<Pipeline>,
    scans: &mut usize,
) {
    proof_decl! { let ghost b = source.spec_bytes(); }
    proof_decl! { let ghost start = frames@; }
    let id = frames.len();
    let stages = top_level(source, range, rule, pairs, false);
    if *scans < usize::MAX {
        *scans += 1;
    }
    frames.push((Vec::new(), Vec::new()));
    let mut subs: Vec<Vec<usize>> = Vec::with_capacity(stages.len());
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            vstd::std_specs::hash::hash_map_inv(pairs),
            1 <= depth <= MAX_SUBSEARCH_DEPTH + 1,
            b == source.spec_bytes(),
            id == start.len(),
            k <= stages@.len(),
            subs@.len() == k,
            frames@.len() > id,
            forall|i: int| 0 <= i < id ==> #[trigger] frames@[i] == start[i],
            forall|j: int|
                0 <= j < k ==> #[trigger] subs@[j]@.len() == subs_of(
                    b,
                    pairs@,
                    stages@[j],
                    depth as int,
                ).len(),
            forall|j: int, c: int|
                0 <= j < k && 0 <= c < subs@[j]@.len() ==> {
                    &&& id < #[trigger] subs@[j]@[c] < frames@.len()
                    &&& (depth <= MAX_SUBSEARCH_DEPTH ==> built(
                        b,
                        pairs@,
                        frames@,
                        subs@[j]@[c] as int,
                        subs_of(b, pairs@, stages@[j], depth as int)[c],
                        depth + 1,
                    ))
                },
        decreases stages@.len() - k,
    ))]
    while k < stages.len() {
        let stage = stages[k];
        let inner = if depth > MAX_SUBSEARCH_DEPTH {
            Vec::new()
        } else {
            if *scans < usize::MAX {
                *scans += 1;
            }
            top_level(source, stage, rule, pairs, true)
        };
        proof! {
            assert(inner@ == subs_of(b, pairs@, stage, depth as int));
        }
        let mut ids: Vec<usize> = Vec::with_capacity(inner.len());
        let mut c = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                vstd::std_specs::hash::hash_map_inv(pairs),
                1 <= depth <= MAX_SUBSEARCH_DEPTH + 1,
                b == source.spec_bytes(),
                id == start.len(),
                k < stages@.len(),
                stage == stages@[k as int],
                subs@.len() == k,
                inner@ == subs_of(b, pairs@, stage, depth as int),
                c <= inner@.len(),
                ids@.len() == c,
                frames@.len() > id,
                forall|i: int| 0 <= i < id ==> #[trigger] frames@[i] == start[i],
                forall|j: int|
                    0 <= j < k ==> #[trigger] subs@[j]@.len() == subs_of(
                        b,
                        pairs@,
                        stages@[j],
                        depth as int,
                    ).len(),
                forall|j: int, d: int|
                    0 <= j < k && 0 <= d < subs@[j]@.len() ==> {
                        &&& id < #[trigger] subs@[j]@[d] < frames@.len()
                        &&& (depth <= MAX_SUBSEARCH_DEPTH ==> built(
                            b,
                            pairs@,
                            frames@,
                            subs@[j]@[d] as int,
                            subs_of(b, pairs@, stages@[j], depth as int)[d],
                            depth + 1,
                        ))
                    },
                forall|d: int|
                    0 <= d < c ==> {
                        &&& id < #[trigger] ids@[d] < frames@.len()
                        &&& built(b, pairs@, frames@, ids@[d] as int, inner@[d], depth + 1)
                    },
            decreases inner@.len() - c,
        ))]
        while c < inner.len() {
            proof_decl! { let ghost before = frames@; }
            ids.push(frames.len());
            plan_pipeline(source, inner[c], rule, pairs, depth + 1, frames, scans);
            proof! {
                let after = frames@;
                assert forall|j: int, d: int|
                    0 <= j < k && 0 <= d < subs@[j]@.len() implies {
                        &&& id < #[trigger] subs@[j]@[d] < after.len()
                        &&& (depth <= MAX_SUBSEARCH_DEPTH ==> built(
                            b,
                            pairs@,
                            after,
                            subs@[j]@[d] as int,
                            subs_of(b, pairs@, stages@[j], depth as int)[d],
                            depth + 1,
                        ))
                    } by {
                    if depth <= MAX_SUBSEARCH_DEPTH {
                        lemma_built_kept(
                            b,
                            pairs@,
                            before,
                            after,
                            subs@[j]@[d] as int,
                            subs_of(b, pairs@, stages@[j], depth as int)[d],
                            depth + 1,
                        );
                    }
                }
                assert forall|d: int| 0 <= d < c + 1 implies {
                    &&& id < #[trigger] ids@[d] < after.len()
                    &&& built(b, pairs@, after, ids@[d] as int, inner@[d], depth + 1)
                } by {
                    if d < c {
                        lemma_built_kept(
                            b,
                            pairs@,
                            before,
                            after,
                            ids@[d] as int,
                            inner@[d],
                            depth + 1,
                        );
                    }
                }
            }
            c += 1;
        }
        proof_decl! { let ghost done = subs@; }
        subs.push(ids);
        proof! {
            assert forall|j: int| 0 <= j < k + 1 implies #[trigger] subs@[j]@.len() == subs_of(
                b,
                pairs@,
                stages@[j],
                depth as int,
            ).len() by {
                if j < k {
                    assert(subs@[j] == done[j]);
                }
            }
            assert forall|j: int, d: int| 0 <= j < k + 1 && 0 <= d < subs@[j]@.len() implies {
                &&& id < #[trigger] subs@[j]@[d] < frames@.len()
                &&& (depth <= MAX_SUBSEARCH_DEPTH ==> built(
                    b,
                    pairs@,
                    frames@,
                    subs@[j]@[d] as int,
                    subs_of(b, pairs@, stages@[j], depth as int)[d],
                    depth + 1,
                ))
            } by {
                if j < k {
                    assert(subs@[j] == done[j]);
                }
            }
        }
        k += 1;
    }
    proof_decl! { let ghost before = frames@; }
    frames.set(id, (stages, subs));
    proof! {
        let after = frames@;
        assert(after[id as int].0@ == stages@);
        assert forall|k: int, c: int|
            0 <= k < after[id as int].1@.len() && 0 <= c < after[id as int].1@[k]@.len() implies {
                &&& id < #[trigger] after[id as int].1@[k]@[c] < after.len()
                &&& (depth <= MAX_SUBSEARCH_DEPTH ==> built(
                    b,
                    pairs@,
                    after,
                    after[id as int].1@[k]@[c] as int,
                    subs_of(b, pairs@, after[id as int].0@[k], depth as int)[c],
                    depth + 1,
                ))
            } by {
            if depth <= MAX_SUBSEARCH_DEPTH {
                lemma_built_kept_after(
                    b,
                    pairs@,
                    before,
                    after,
                    after[id as int].1@[k]@[c] as int,
                    subs_of(b, pairs@, after[id as int].0@[k], depth as int)[c],
                    depth + 1,
                    id as int,
                );
            }
        }
    };
}

/// The plan of `start..end` of `source`: its bracket pairs and its
/// pipelines, the outer one first, whose walk in either order hands out
/// what the scanning walk did (`scan_ref`). `scans` counts the stage scans.
#[verus_spec(r =>
    ensures
        r.0@ == pairs_ref(source.spec_bytes(), start as int, end as int),
        r.1@.len() > 0,
        built(source.spec_bytes(), r.0@, r.1@, 0, (start, end), 1),
        forall|first: bool|
            contents(r.1@, #[trigger] walk_ref(r.1@, 0, first)) == scan_ref(
                source.spec_bytes(),
                r.0@,
                (start, end),
                1,
                first,
            ),
)]
fn plan_of(
    source: &str,
    (start, end): (usize, usize),
    rule: HiddenRule,
) -> (
    std::collections::HashMap<usize, usize>,
    Vec<Pipeline>,
    usize,
) {
    let pairs = bracket_pairs(source, (start, end), rule);
    let mut frames = Vec::new();
    let mut scans = 0;
    plan_pipeline(
        source,
        (start, end),
        rule,
        &pairs,
        1,
        &mut frames,
        &mut scans,
    );
    proof! {
        assert forall|first: bool|
            contents(frames@, #[trigger] walk_ref(frames@, 0, first)) == scan_ref(
                source.spec_bytes(),
                pairs@,
                (start, end),
                1,
                first,
            ) by {
            lemma_walk_scans(source.spec_bytes(), pairs@, frames@, 0, (start, end), 1, first);
        }
    }
    (pairs, frames, scans)
}

/// One open pipeline of a walk: its pipeline in the plan, its state, the
/// stage being walked and how many of that stage's subsearches are open
/// already (`None`: the stage is not started).
#[verus_verify]
pub(crate) struct Frame<S> {
    pub(crate) id: usize,
    pub(crate) state: S,
    pub(crate) next: usize,
    pub(crate) inner: Option<usize>,
}

/// What a step of the walk asks of its caller.
#[verus_verify]
pub(crate) enum Step {
    /// The walk is over.
    Done,
    /// The innermost pipeline is walked and closed: step again.
    Leave,
    /// Check stage `at` (its range) with the state of frame `top`.
    Stage(usize, usize, (usize, usize)),
    /// Open pipeline `child` ([`Walker::open`]).
    Enter(usize),
}

/// The walk of a plan, a step at a time, on a stack of its own: the open
/// pipelines, and the events handed out so far (ghost).
#[verus_verify]
pub(crate) struct Walker<S> {
    pub(crate) frames: Vec<Frame<S>>,
    #[cfg(verus_keep_ghost_body)]
    pub(crate) trace: Ghost<Seq<(int, int)>>,
}

#[verus_verify]
impl<S> Walker<S> {
    /// The walk of `plan`, its outer pipeline opened with `state`.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "ghost: the proof reads `plan` and `first`, a build erases them"
        )
    )]
    #[expect(clippy::vec_init_then_push, reason = "Verus reads `push`, not `vec!`")]
    #[verus_spec(w =>
        requires
            plan@.len() > 0,
        ensures
            w.inv(plan@, first),
            w.trace@ == seq![(0int, -1int)],
    )]
    pub(crate) fn new(plan: &[Pipeline], first: bool, state: S) -> Self {
        proof_decl! { let ghost p = plan@; }
        let mut frames = Vec::new();
        frames.push(Frame {
            id: 0,
            state,
            next: 0,
            inner: None,
        });
        proof_decl! { let ghost opened: Seq<(int, int)> = seq![(0int, -1int)]; }
        proof_with! { trace: Ghost(opened) }
        let w = Walker { frames };
        proof! {
            reveal(rest);
            assert(w.frames@.drop_last() =~= Seq::<Frame<S>>::empty());
            assert(left(p, w.frames@.drop_last(), first) == Seq::<(int, int)>::empty());
            assert(left(p, w.frames@, first) == rest(p, 0, 0, None, first) + left(
                p,
                w.frames@.drop_last(),
                first,
            ));
            assert(walk_ref(p, 0, first) == seq![(0int, -1int)] + stages_from(p, 0, 0, first));
            if 0 < stage_count(p, 0) {
                assert(rest(p, 0, 0, None, first) == stages_from(p, 0, 0, first));
            } else {
                assert(stages_from(p, 0, 0, first) =~= Seq::empty());
            }
            assert(w.trace@ + left(p, w.frames@, first) =~= walk_ref(p, 0, first));
        }
        w
    }

    /// One step of the walk. `Stage` adds its event to the trace, `Enter`
    /// asks for one ([`Walker::open`]), `Leave` closes a pipeline; `Done`
    /// ends the walk, its trace the plan's whole walk. Each step hands out
    /// an event or closes a pipeline its caller opened, so a walk ends.
    #[expect(
        clippy::too_many_lines,
        reason = "one loop over a pipeline's steps, and its proof"
    )]
    #[verus_spec(r =>
        requires
            old(self).inv(plan@, first),
        ensures
            match r {
                Step::Done => final(self).trace@ == walk_ref(plan@, 0, first),
                Step::Leave => {
                    &&& final(self).inv(plan@, first)
                    &&& final(self).trace@ == old(self).trace@
                    &&& final(self).frames@.len() < old(self).frames@.len()
                },
                Step::Stage(top, at, range) => {
                    &&& final(self).inv(plan@, first)
                    &&& final(self).frames@.len() == old(self).frames@.len()
                    &&& top < final(self).frames@.len()
                    &&& final(self).frames@[top as int].id < plan@.len()
                    &&& at < plan@[final(self).frames@[top as int].id as int].0@.len()
                    &&& range == plan@[final(self).frames@[top as int].id as int].0@[at as int]
                    &&& final(self).trace@ == old(self).trace@ + seq![
                        (final(self).frames@[top as int].id as int, at as int),
                    ]
                },
                Step::Enter(child) => {
                    &&& child < plan@.len()
                    &&& final(self).trace@ == old(self).trace@
                    &&& final(self).frames@.len() == old(self).frames@.len()
                    &&& final(self).trace@ + seq![(child as int, -1int)] + stages_from(
                        plan@,
                        child as int,
                        0,
                        first,
                    ) + left(plan@, final(self).frames@, first) == walk_ref(plan@, 0, first)
                },
            },
    )]
    pub(crate) fn step(&mut self, plan: &[Pipeline], first: bool) -> Step {
        proof_decl! { let ghost p = plan@; }
        proof_decl! { let ghost before = self.frames@; }
        proof_decl! { let ghost t = self.trace@; }
        let Some(mut frame) = self.frames.pop() else {
            proof! {
                assert(t + Seq::<(int, int)>::empty() =~= t);
            }
            return Step::Done;
        };
        proof_decl! { let ghost below = left(p, self.frames@, first); }
        proof! {
            assert(self.frames@ == before.drop_last());
            assert(frame == before.last());
        }
        let id = frame.id;
        if id >= plan.len() {
            // Not a pipeline of the plan (a walk opens none): nothing to walk.
            proof! {
                lemma_rest_done(p, id as int, frame.next as int, frame.inner, first);
                assert(t + Seq::<(int, int)>::empty() + below =~= t + below);
            }
            return Step::Leave;
        }
        let stages = &plan[id].0;
        let subs = &plan[id].1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                p == plan@,
                id < p.len(),
                stages@ == p[id as int].0@,
                subs@ == p[id as int].1@,
                frame.id == id,
                t == old(self).trace@,
                before == old(self).frames@,
                self.trace@ == t,
                self.frames@ == before.drop_last(),
                before.len() > 0,
                below == left(p, self.frames@, first),
                t + rest(p, id as int, frame.next as int, frame.inner, first) + below == walk_ref(
                    p,
                    0,
                    first,
                ),
            decreases
                stage_count(p, id as int) - frame.next,
                if frame.inner is None {
                    1int
                } else {
                    0int
                },
                children(p, id as int, frame.next as int).len() - match frame.inner {
                    Some(c) => c as int,
                    None => 0int,
                },
        ))]
        loop {
            let next = frame.next;
            if next >= stages.len() {
                // The pipeline is walked: what is left is its parent's.
                proof! {
                    lemma_rest_done(p, id as int, next as int, frame.inner, first);
                    assert(t + Seq::<(int, int)>::empty() + below =~= t + below);
                }
                return Step::Leave;
            }
            let range = stages[next];
            proof_decl! { let ghost now = frame; }
            match frame.inner {
                None => {
                    frame.inner = Some(0);
                    proof! {
                        lemma_rest_open(p, id as int, next as int, first);
                    }
                    if first {
                        self.frames.push(frame);
                        let top = self.frames.len() - 1;
                        proof! { self.trace = Ghost(t + seq![(id as int, next as int)]); }
                        proof! {
                            lemma_left_push(p, before.drop_last(), frame, first);
                            assert(self.trace@ + left(p, self.frames@, first) =~= t + rest(
                                p,
                                id as int,
                                next as int,
                                now.inner,
                                first,
                            ) + below);
                        }
                        return Step::Stage(top, next, range);
                    }
                    proof! {
                        assert(t + rest(p, id as int, next as int, frame.inner, first) + below
                            =~= t + rest(p, id as int, next as int, now.inner, first) + below);
                    };
                }
                Some(c) => {
                    let count = if next < subs.len() {
                        subs[next].len()
                    } else {
                        0
                    };
                    proof! {
                        assert(count == children(p, id as int, next as int).len());
                    }
                    if c < count {
                        let child = subs[next][c];
                        frame.inner = Some(c + 1);
                        proof! {
                            lemma_rest_child(p, id as int, next as int, c, (c + 1) as usize, first);
                        }
                        if id < child && child < plan.len() {
                            self.frames.push(frame);
                            proof! {
                                lemma_left_push(p, before.drop_last(), frame, first);
                                assert(walk_ref(p, child as int, first) == seq![(child as int, -1int)]
                                    + stages_from(p, child as int, 0, first));
                                assert(t + seq![(child as int, -1int)] + stages_from(
                                    p,
                                    child as int,
                                    0,
                                    first,
                                ) + left(p, self.frames@, first) =~= t + rest(
                                    p,
                                    id as int,
                                    next as int,
                                    now.inner,
                                    first,
                                ) + below);
                            }
                            return Step::Enter(child);
                        }
                        proof! {
                            assert(t + rest(p, id as int, next as int, frame.inner, first) + below
                                =~= t + rest(p, id as int, next as int, now.inner, first) + below);
                        };
                    } else {
                        frame.inner = None;
                        frame.next = next + 1;
                        proof! {
                            lemma_rest_close(p, id as int, next as int, c, first);
                        }
                        if !first {
                            self.frames.push(frame);
                            let top = self.frames.len() - 1;
                            proof! { self.trace = Ghost(t + seq![(id as int, next as int)]); }
                            proof! {
                                lemma_left_push(p, before.drop_last(), frame, first);
                                assert(self.trace@ + left(p, self.frames@, first) =~= t + rest(
                                    p,
                                    id as int,
                                    next as int,
                                    now.inner,
                                    first,
                                ) + below);
                            }
                            return Step::Stage(top, next, range);
                        }
                        proof! {
                            assert(t + rest(p, id as int, next as int + 1, None, first) + below
                                =~= t + rest(p, id as int, next as int, now.inner, first) + below);
                        };
                    }
                }
            }
        }
    }

    /// Opens pipeline `child`, as the last step asked, with `state`.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "ghost: the proof reads `plan` and `first`, a build erases them"
        )
    )]
    #[verus_spec(
        requires
            old(self).trace@ + seq![(child as int, -1int)] + stages_from(
                plan@,
                child as int,
                0,
                first,
            ) + left(plan@, old(self).frames@, first) == walk_ref(plan@, 0, first),
        ensures
            final(self).inv(plan@, first),
            final(self).trace@ == old(self).trace@ + seq![(child as int, -1int)],
            final(self).frames@.len() == old(self).frames@.len() + 1,
    )]
    pub(crate) fn open(&mut self, plan: &[Pipeline], first: bool, child: usize, state: S) {
        proof_decl! { let ghost p = plan@; }
        proof_decl! { let ghost below = self.frames@; }
        proof_decl! { let ghost t = self.trace@; }
        self.frames.push(Frame {
            id: child,
            state,
            next: 0,
            inner: None,
        });
        proof! { self.trace = Ghost(t + seq![(child as int, -1int)]); }
        proof! {
            reveal(rest);
            assert(self.frames@.drop_last() == below);
            if 0 <= child < p.len() && 0 < stage_count(p, child as int) {
                assert(rest(p, child as int, 0, None, first) == stages_from(p, child as int, 0, first));
            } else {
                assert(stages_from(p, child as int, 0, first) =~= Seq::empty());
            }
            assert(self.trace@ + left(p, self.frames@, first) =~= t + seq![(child as int, -1int)]
                + stages_from(p, child as int, 0, first) + left(p, below, first));
        };
    }
}

/// The memo of [`quote_scan`] over the window `..stop` of a text: one
/// [`Miss`] per quote kind, and, as a ghost, the bytes its scans have read and
/// how far they have read (`work`).
#[verus_verify]
pub(crate) struct NoClose {
    stop: usize,
    double: Miss,
    single: Miss,
    #[cfg(verus_keep_ghost_body)]
    reads: Ghost<int>,
    #[cfg(verus_keep_ghost_body)]
    front: Ghost<int>,
}

#[verus_verify]
impl NoClose {
    /// The memo of the window `..end` of `bytes` (the text, when `end` is past
    /// it), which says nothing.
    #[verus_spec(r =>
        ensures
            r.wf(bytes@),
            r.stop() == stop_at(bytes@, end as int),
            r.work() == no_work(),
    )]
    pub(crate) fn new(bytes: &[u8], end: usize) -> Self {
        let stop = within(bytes, end);
        proof_with! { reads: Ghost(0), front: Ghost(0) }
        NoClose {
            stop,
            double: Miss { lo: 0, hi: 0 },
            single: Miss { lo: 0, hi: 0 },
        }
    }
}

/// The string from the quote at `start`, inside the memo's window: the quote
/// kernel (`opentide_parse::quoted_body`) under SPL's rule of the quote
/// (`lexer::DOUBLE`, `lexer::SINGLE`), over the window, so the lexer's
/// reading of a string cut at the window's end (#2916): `Ok` with the end
/// after its closing quote, `Err` with where it is left unclosed (`Err` with
/// the window's end for a start past it). A scan that finds no closing quote
/// records the starts it stepped over and where it failed
/// (`lemma_fails_at`: each later quote of its kind before where it failed is
/// escaped in it, so its string fails there too), and a start in them is
/// answered without reading: a text of many unclosed quotes is read once,
/// not once per quote. A scan reads at most to where it answers, and two
/// bytes past where it fails: from a start at or past the front (less one),
/// what the front moves (`paid`, as the kernel's `Skip`).
#[verus_spec(r =>
    requires
        old(memo).wf(bytes@),
        start < bytes@.len(),
        bytes@[start as int] == 0x22u8 || bytes@[start as int] == 0x27u8,
    ensures
        final(memo).wf(bytes@),
        final(memo).stop() == old(memo).stop(),
        start < old(memo).stop() ==> res(r) == kernel_quoted_ref(
            window(bytes@, old(memo).stop()),
            rule_of(bytes@[start as int]),
            start + 1,
        ),
        start >= old(memo).stop() ==> res(r) == Result::<int, int>::Err(old(memo).stop()),
        old(memo).work().front <= start + 1 ==> paid(
            2,
            old(memo).work(),
            final(memo).work(),
            start as int,
            start as int + 1,
        ),
        old(memo).work().reads <= final(memo).work().reads,
)]
pub(crate) fn quote_scan(bytes: &[u8], start: usize, memo: &mut NoClose) -> Result<usize, usize> {
    let stop = memo.stop;
    if start >= stop {
        return Err(stop);
    }
    let quote = bytes[start];
    let m = if quote == b'"' {
        memo.double
    } else {
        memo.single
    };
    if m.lo <= start && start < m.hi {
        proof! {
            assert(bytes@[start as int] == quote);
        }
        return Err(m.hi);
    }
    let rule = if quote == b'"' {
        crate::lexer::DOUBLE
    } else {
        crate::lexer::SINGLE
    };
    proof! {
        lemma_rule(quote);
    }
    let w = vstd::slice::slice_subrange(bytes, 0, stop);
    proof! { assert(w@ == window(bytes@, stop as int)); }
    proof_decl! { let tracked mut scanned: Ghost<int> = Ghost(0); }
    proof_with! { Tracked(&mut scanned) }
    let found = opentide_parse::quoted_body(w, start + 1, rule);
    proof! {
        lemma_quoted(w@, rule, start as int + 1);
    }
    proof_decl! { let ghost reached = reach(stop as int, res(found)); }
    proof! { memo.reads = Ghost(memo.reads@ + scanned@); }
    proof! {
        memo.front = Ghost(
            if memo.front@ < reached {
                reached
            } else {
                memo.front@
            },
        );
    }
    match found {
        Ok(end) => Ok(end),
        Err(failed) => {
            proof! {
                lemma_fails_at(w@, rule, start as int + 1, failed as int);
            }
            let miss = Miss {
                lo: start,
                hi: failed,
            };
            proof! {
                assert forall|k: int|
                    miss.lo <= k < miss.hi && #[trigger] bytes@[k]
                        == quote implies kernel_quoted_ref(
                    window(bytes@, stop as int),
                    rule_of(quote),
                    k + 1,
                ) == Result::<int, int>::Err(miss.hi as int) by {
                    assert(w@[k] == bytes@[k]);
                }
            }
            if quote == b'"' {
                memo.double = miss;
            } else {
                memo.single = miss;
            }
            Err(failed)
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// The scans of hidden text, the stage and bracket scans, and the plan's walk
// are proved with Verus (#2668, `.agents/skills/verus/SKILL.md`). For every
// text and bounds none panics (an `end` past the text is read as its end);
// `skip_hidden` is `skip_ref`, which skips only from a quote or a backtick,
// always forward and no further than `end`.
/// Whether hidden text can start at a byte: a quote, or a backtick (a macro,
/// or a comment's three).
pub open spec fn opens_hidden(c: u8) -> bool {
    c == 0x22u8 || c == 0x27u8 || c == 0x60u8
}

/// `end`, no further than the end of the text.
pub open spec fn stop_at(b: Seq<u8>, end: int) -> int {
    if end < b.len() {
        end
    } else {
        b.len() as int
    }
}

/// Whether three backticks start at `j`.
pub open spec fn ticks(b: Seq<u8>, j: int) -> bool {
    0 <= j && j + 3 <= b.len() && b[j] == 0x60u8 && b[j + 1] == 0x60u8 && b[j + 2] == 0x60u8
}

/// The end of a comment's body from `j`: after the first three backticks that end before `stop`
/// (`tick_ref`), or `stop`.
pub open spec fn comment_close(b: Seq<u8>, j: int, stop: int) -> int
    decreases stop - j,
{
    if stop - j >= 3 && j >= 0 {
        if ticks(b, j) {
            j + 3
        } else {
            comment_close(b, j + 1, stop)
        }
    } else {
        stop
    }
}

/// Whether a closing run of three backticks starts at or after `j`, before `stop`.
pub open spec fn comment_shut(b: Seq<u8>, j: int, stop: int) -> bool
    decreases stop - j,
{
    if stop - j >= 3 && j >= 0 {
        if ticks(b, j) {
            true
        } else {
            comment_shut(b, j + 1, stop)
        }
    } else {
        false
    }
}

/// The reference comment scan at `i`: the end of the ```` ``` ```` comment, and `None` for a
/// comment that never closes: the lexer (`scan_tick`) reads no comment there either, but stray
/// backticks (one of them can still open a macro) and then the text after them as any other
/// (#2840).
pub open spec fn comment_ref(b: Seq<u8>, i: int, end: int) -> Option<int> {
    let stop = stop_at(b, end);
    if 0 <= i && stop - i >= 3 && ticks(b, i) && comment_shut(b, i + 3, stop) {
        Some(comment_close(b, i + 3, stop))
    } else {
        None
    }
}

/// The end of a quoted string's body from `j`, closed by `quote`, `\` escaping the byte after it,
/// as the lexer reads it (`opentide_parse::quoted_ref` under `lexer::DOUBLE` and `lexer::SINGLE`,
/// #2916). An unclosed string runs to `stop`.
pub open spec fn quote_close(b: Seq<u8>, j: int, stop: int, quote: u8) -> int
    decreases stop - j,
{
    if j < 0 || j >= stop || stop > b.len() {
        stop
    } else if b[j] == 0x5Cu8 {
        if stop - j <= 2 {
            stop
        } else {
            quote_close(b, j + 2, stop, quote)
        }
    } else if b[j] == quote {
        j + 1
    } else {
        quote_close(b, j + 1, stop, quote)
    }
}

/// The reference quoted-string scan from the quote at `start`.
pub open spec fn quoted_ref(b: Seq<u8>, start: int, end: int) -> int {
    let stop = stop_at(b, end);
    if start < 0 || start >= stop {
        stop
    } else {
        quote_close(b, start + 1, stop, b[start])
    }
}

/// Whether `c` is a byte of a macro's name (`[A-Za-z0-9_]`).
pub open spec fn is_name_byte(c: u8) -> bool {
    (0x30u8 <= c && c <= 0x39u8) || (0x41u8 <= c && c <= 0x5Au8) || (0x61u8 <= c && c <= 0x7Au8)
        || c == 0x5Fu8
}

/// The end of the run of name bytes that starts at `j`, no further than `stop`.
pub open spec fn name_end(b: Seq<u8>, j: int, stop: int) -> int
    decreases stop - j,
{
    if 0 <= j < stop && stop <= b.len() && is_name_byte(b[j]) {
        name_end(b, j + 1, stop)
    } else {
        j
    }
}

/// The first backtick at or after `j` and before `stop` that no backslash escapes, or `stop`.
pub open spec fn first_tick(b: Seq<u8>, j: int, stop: int) -> int
    decreases stop - j,
{
    if 0 <= j < stop && stop <= b.len() {
        if open_tick(b, j) {
            j
        } else {
            first_tick(b, j + 1, stop)
        }
    } else {
        stop
    }
}

/// The first byte at or after `j` and before `stop` that is no space and no tab, or `stop`.
pub open spec fn pad_to(b: Seq<u8>, j: int, stop: int) -> int
    decreases stop - j,
{
    if 0 <= j < stop && stop <= b.len() && pad(b[j]) {
        pad_to(b, j + 1, stop)
    } else {
        j
    }
}

/// The reference macro scan at the backtick at `start`, the lexer's rule (`tick_ref`): a name
/// (`[A-Za-z0-9_]+`), maybe `(` arguments with no backtick but an escaped one that end in `)`, and
/// a closing backtick, with spaces and tabs allowed before the name and before the closing backtick. `None`
/// where the lexer reads no macro (a stray backtick).
pub open spec fn macro_ref(b: Seq<u8>, start: int, end: int) -> Option<int> {
    let stop = stop_at(b, end);
    if start < 0 || start >= stop || !open_tick(b, start) {
        None
    } else {
        let from = pad_to(b, start + 1, stop);
        let n = name_end(b, from, stop);
        if n == from || n >= stop {
            None
        } else if b[n] == 0x28u8 {
            let c = first_tick(b, n + 1, stop);
            let last = pad_start(b, n + 1, c);
            if c < stop && last > n + 1 && b[last - 1] == 0x29u8 {
                Some(c + 1)
            } else {
                None
            }
        } else {
            let bare = pad_to(b, n, stop);
            if bare < stop && b[bare] == 0x60u8 {
                Some(bare + 1)
            } else {
                None
            }
        }
    }
}

/// The reference hidden-text scan: what `skip_hidden` returns.
pub open spec fn skip_ref(b: Seq<u8>, i: int, end: int) -> Option<int> {
    let stop = stop_at(b, end);
    if comment_ref(b, i, end) is Some {
        comment_ref(b, i, end)
    } else if i < 0 || i >= stop {
        None
    } else if (b[i] == 0x22u8 || b[i] == 0x27u8) && escaped_quote(b, i) {
        None
    } else if b[i] == 0x22u8 || b[i] == 0x27u8 {
        Some(quoted_ref(b, i, stop))
    } else if b[i] == 0x60u8 {
        macro_ref(b, i, stop)
    } else {
        None
    }
}

/// An index the scans return, as an `int`.
pub open spec fn opt(r: Option<usize>) -> Option<int> {
    match r {
        Some(e) => Some(e as int),
        None => None,
    }
}

proof fn lemma_comment_close(b: Seq<u8>, j: int, stop: int)
    requires
        0 <= j <= stop,
    ensures
        j < comment_close(b, j, stop) <= stop || (comment_close(b, j, stop) == stop && stop - j
            < 3),
    decreases stop - j,
{
    if stop - j >= 3 && !ticks(b, j) {
        lemma_comment_close(b, j + 1, stop);
    }
}

proof fn lemma_quote_close(b: Seq<u8>, j: int, stop: int, quote: u8)
    requires
        0 <= j,
    ensures
        j <= stop ==> j <= quote_close(b, j, stop, quote) <= stop,
        j > stop ==> quote_close(b, j, stop, quote) == stop,
    decreases stop - j,
{
    if 0 <= j < stop && stop <= b.len() {
        if b[j] == 0x5Cu8 {
            if stop - j > 2 {
                lemma_quote_close(b, j + 2, stop, quote);
            }
        } else if b[j] != quote {
            lemma_quote_close(b, j + 1, stop, quote);
        }
    }
}

/// `quote_close` is the toolkit's quote kernel under SPL's rule of `quote`
/// (`lexer::rule_of`, which the lexer scans by), over the window `..stop`: the
/// end after the closing quote where the kernel closes the string, `stop`
/// where it leaves it unclosed (#2916). So `end_quoted`, `skip_hidden` and
/// `hidden`'s scans read a string as the lexer does, cut at their bound.
pub(crate) proof fn lemma_quote_close_kernel(b: Seq<u8>, j: int, stop: int, quote: u8)
    requires
        quote == 0x22u8 || quote == 0x27u8,
        0 <= j,
        0 <= stop <= b.len(),
    ensures
        quote_close(b, j, stop, quote) == match kernel_quoted_ref(
            window(b, stop),
            rule_of(quote),
            j,
        ) {
            Ok(e) => e,
            Err(_) => stop,
        },
    decreases stop - j,
{
    lemma_rule(quote);
    let w = window(b, stop);
    if j < stop {
        assert(w[j] == b[j]);
        assert(!rule_of(quote).stops@.contains(w[j]));
        if b[j] == 0x5Cu8 {
            if j + 1 < stop {
                assert(w[j + 1] == b[j + 1]);
                assert(!rule_of(quote).unescaped@.contains(w[j + 1]));
                lemma_quote_close_kernel(b, j + 2, stop, quote);
            }
        } else if b[j] != quote {
            lemma_quote_close_kernel(b, j + 1, stop, quote);
        }
    }
}

/// The kernel's `lemma_fails_from`, and where: a scan that fails from `i` at
/// `f` fails at `f` from after every delimiter in `i..f` too, for the scan from
/// `i` escaped that delimiter and went on from the byte after it, as the scan
/// from there does. So [`quote_scan`] answers a start in a miss with the
/// miss's end without reading.
proof fn lemma_fails_at(b: Seq<u8>, rule: QuoteRule, i: int, f: int)
    requires
        rule.wf(),
        !(rule.escape is Doubled),
        0 <= i,
        kernel_quoted_ref(b, rule, i) == Result::<int, int>::Err(f),
    ensures
        forall|k: int|
            i <= k < f && #[trigger] b[k] == rule.delim ==> kernel_quoted_ref(b, rule, k + 1)
                == Result::<int, int>::Err(f),
    decreases b.len() - i,
{
    if i < b.len() {
        if rule.escape is Backslash && b[i] == 0x5Cu8 {
            if i + 1 < b.len() && !rule.unescaped@.contains(b[i + 1]) {
                lemma_fails_at(b, rule, i + 2, f);
                assert forall|k: int|
                    i <= k < f && #[trigger] b[k] == rule.delim implies kernel_quoted_ref(
                    b,
                    rule,
                    k + 1,
                ) == Result::<int, int>::Err(f) by {
                    if k == i + 1 {
                        assert(kernel_quoted_ref(b, rule, i + 2) == kernel_quoted_ref(
                            b,
                            rule,
                            k + 1,
                        ));
                    }
                }
            }
        } else if !rule.stops@.contains(b[i]) {
            lemma_fails_at(b, rule, i + 1, f);
        }
    }
}

proof fn lemma_name_end(b: Seq<u8>, j: int, stop: int)
    requires
        0 <= j <= stop,
    ensures
        j <= name_end(b, j, stop) <= stop,
    decreases stop - j,
{
    if j < stop && stop <= b.len() && is_name_byte(b[j]) {
        lemma_name_end(b, j + 1, stop);
    }
}

proof fn lemma_first_tick(b: Seq<u8>, j: int, stop: int)
    requires
        0 <= j <= stop,
    ensures
        j <= first_tick(b, j, stop) <= stop,
    decreases stop - j,
{
    if j < stop && stop <= b.len() && !open_tick(b, j) {
        lemma_first_tick(b, j + 1, stop);
    }
}

proof fn lemma_pad_to(b: Seq<u8>, j: int, stop: int)
    requires
        0 <= j <= stop,
    ensures
        j <= pad_to(b, j, stop) <= stop,
    decreases stop - j,
{
    if j < stop && stop <= b.len() && pad(b[j]) {
        lemma_pad_to(b, j + 1, stop);
    }
}

proof fn lemma_macro_ref(b: Seq<u8>, start: int, end: int)
    ensures
        macro_ref(b, start, end) matches Some(r) ==> 0 <= start < r && r <= stop_at(b, end) && r
            <= b.len(),
{
    let stop = stop_at(b, end);
    if 0 <= start < stop && b[start] == 0x60u8 {
        lemma_pad_to(b, start + 1, stop);
        let from = pad_to(b, start + 1, stop);
        lemma_name_end(b, from, stop);
        let n = name_end(b, from, stop);
        if n < stop && n > from {
            lemma_first_tick(b, n + 1, stop);
            lemma_pad_to(b, n, stop);
        }
    }
}

/// `skip_ref` skips only from a quote or a backtick, forward, and no further
/// than `end` (and the text).
pub proof fn lemma_skip_ref(b: Seq<u8>, i: int, end: int)
    ensures
        skip_ref(b, i, end) matches Some(n) ==> 0 <= i < n && n <= end && n <= b.len() && i
            < b.len() && opens_hidden(b[i]),
{
    let stop = stop_at(b, end);
    if 0 <= i && stop - i >= 3 && ticks(b, i) {
        lemma_comment_close(b, i + 3, stop);
    } else if 0 <= i < stop {
        lemma_quote_close(b, i + 1, stop, b[i]);
        lemma_macro_ref(b, i, stop);
    }
}

/// The window `..stop` of the text `b`.
pub open spec fn window(b: Seq<u8>, stop: int) -> Seq<u8> {
    b.subrange(0, stop)
}

/// Every string from a `quote` in `m.lo..m.hi` is unclosed in the window
/// `..stop` (the kernel's reading under `quote`'s rule), where `m.hi` is.
spec fn miss_ok(b: Seq<u8>, stop: int, quote: u8, m: Miss) -> bool {
    &&& m.lo <= m.hi <= stop
    &&& forall|k: int|
        m.lo <= k < m.hi && #[trigger] b[k] == quote ==> kernel_quoted_ref(
            window(b, stop),
            rule_of(quote),
            k + 1,
        ) == Result::<int, int>::Err(m.hi as int)
}

impl NoClose {
    /// The window's end.
    pub(crate) closed spec fn stop(self) -> int {
        self.stop as int
    }

    /// The bytes the scans read and how far they read.
    pub(crate) closed spec fn work(self) -> Work {
        Work { reads: self.reads@, front: self.front@ }
    }

    /// What the memo says of the text `b` is true, and its front is inside the
    /// window.
    pub(crate) closed spec fn wf(self, b: Seq<u8>) -> bool {
        &&& self.stop <= b.len()
        &&& miss_ok(b, self.stop as int, 0x22u8, self.double)
        &&& miss_ok(b, self.stop as int, 0x27u8, self.single)
        &&& 0 <= self.reads@
        &&& 0 <= self.front@ <= self.stop
    }
}

broadcast use {
    vstd::std_specs::hash::group_hash_axioms,
    vstd::std_specs::hash::axiom_usize_obeys_hash_table_key_model,
    vstd::std_specs::hash::axiom_random_state_builds_valid_hashers,
    vstd::laws_eq::group_laws_eq,
};

/// Where `bracket_pairs` stops: hidden text and brackets.
pub open spec fn pair_stop(c: u8) -> bool {
    opens_hidden(c) || c == 0x5Bu8 || c == 0x5Du8
}

/// Where `top_level` stops: hidden text, a stage's `|` and a `[`.
pub open spec fn stage_stop(c: u8) -> bool {
    opens_hidden(c) || c == 0x7Cu8 || c == 0x5Bu8
}

/// The byte-by-byte bracket scan (the tests' `bracket_pairs_bytewise`) from
/// `i`, with the `[`s still open and the pairs found.
pub open spec fn pairs_scan(
    b: Seq<u8>,
    i: int,
    end: int,
    open: Seq<usize>,
    pairs: Map<usize, usize>,
) -> Map<usize, usize>
    decreases end - i,
{
    if i < 0 || i >= end || end > b.len() {
        pairs
    } else {
        match skip_ref(b, i, end) {
            Some(n) => if i < n <= end {
                pairs_scan(b, n, end, open, pairs)
            } else {
                pairs
            },
            None => if b[i] == 0x5Bu8 {
                pairs_scan(b, i + 1, end, open.push(i as usize), pairs)
            } else if b[i] == 0x5Du8 && open.len() > 0 {
                pairs_scan(b, i + 1, end, open.drop_last(), pairs.insert(open.last(), i as usize))
            } else {
                pairs_scan(b, i + 1, end, open, pairs)
            },
        }
    }
}

/// The reference bracket pairs of `start..end`.
pub open spec fn pairs_ref(b: Seq<u8>, start: int, end: int) -> Map<usize, usize> {
    pairs_scan(b, start, stop_at(b, end), Seq::empty(), Map::empty())
}

/// Pairs nest: each closes after it opens, and two pairs are disjoint or
/// one is inside the other.
pub open spec fn nested(pairs: Map<usize, usize>) -> bool {
    &&& forall|a: usize| #[trigger] pairs.contains_key(a) ==> a < pairs[a]
    &&& forall|a: usize, c: usize| #[trigger]
        pairs.contains_key(a) && #[trigger] pairs.contains_key(c) && a < c ==> pairs[a] < c
            || pairs[c] < pairs[a]
}

/// The scan's state: the open `[`s rise, are before `i`, and lie outside
/// every pair found; the pairs found close before `i` and nest.
pub open spec fn pairs_state(open: Seq<usize>, pairs: Map<usize, usize>, i: int) -> bool {
    &&& forall|k: int| 0 <= k < open.len() ==> #[trigger] open[k] < i
    &&& forall|k: int, l: int| 0 <= k < l < open.len() ==> #[trigger] open[k] < #[trigger] open[l]
    &&& nested(pairs)
    &&& forall|a: usize| #[trigger] pairs.contains_key(a) ==> pairs[a] < i
    &&& forall|k: int, a: usize|
        0 <= k < open.len() && #[trigger] pairs.contains_key(a) ==> pairs[a] < #[trigger] open[k]
            || open[k] < a
}

/// Bytes the scan does not stop at change nothing.
proof fn lemma_pairs_jump(
    b: Seq<u8>,
    i: int,
    j: int,
    end: int,
    open: Seq<usize>,
    pairs: Map<usize, usize>,
)
    requires
        0 <= i <= j <= end <= b.len(),
        forall|k: int| i <= k < j ==> !pair_stop(#[trigger] b[k]),
    ensures
        pairs_scan(b, i, end, open, pairs) == pairs_scan(b, j, end, open, pairs),
    decreases j - i,
{
    if i < j {
        lemma_skip_ref(b, i, end);
        assert(!pair_stop(b[i]));
        lemma_pairs_jump(b, i + 1, j, end, open, pairs);
    }
}

/// The byte-by-byte stage scan (the tests' `top_level_bytewise`) from `i`,
/// with the spans found and where the stage being read started; where its
/// loop ends.
pub open spec fn stages_scan(
    b: Seq<u8>,
    i: int,
    end: int,
    inner: bool,
    pairs: Map<usize, usize>,
    out: Seq<(usize, usize)>,
    stage_start: usize,
) -> (Seq<(usize, usize)>, usize)
    decreases end - i,
{
    if i < 0 || i >= end || end > b.len() {
        (out, stage_start)
    } else {
        match skip_ref(b, i, end) {
            Some(n) => if i < n <= end {
                stages_scan(b, n, end, inner, pairs, out, stage_start)
            } else {
                (out, stage_start)
            },
            None => if b[i] == 0x7Cu8 && !inner {
                stages_scan(
                    b,
                    i + 1,
                    end,
                    inner,
                    pairs,
                    out.push((stage_start, i as usize)),
                    (i + 1) as usize,
                )
            } else if b[i] == 0x5Bu8 {
                if pairs.contains_key(i as usize) && i <= pairs[i as usize] < end {
                    stages_scan(
                        b,
                        pairs[i as usize] + 1,
                        end,
                        inner,
                        pairs,
                        if inner {
                            out.push(((i + 1) as usize, pairs[i as usize]))
                        } else {
                            out
                        },
                        stage_start,
                    )
                } else {
                    (out, stage_start)
                }
            } else {
                stages_scan(b, i + 1, end, inner, pairs, out, stage_start)
            },
        }
    }
}

/// The reference stages (or, with `inner`, subsearches) of `start..end`.
pub open spec fn stages_ref(
    b: Seq<u8>,
    start: usize,
    end: int,
    inner: bool,
    pairs: Map<usize, usize>,
) -> Seq<(usize, usize)> {
    let stop = stop_at(b, end);
    let (out, stage_start) = stages_scan(b, start as int, stop, inner, pairs, Seq::empty(), start);
    if !inner && stage_start < stop {
        out.push((stage_start, stop as usize))
    } else {
        out
    }
}

proof fn lemma_stages_jump(
    b: Seq<u8>,
    i: int,
    j: int,
    end: int,
    inner: bool,
    pairs: Map<usize, usize>,
    out: Seq<(usize, usize)>,
    stage_start: usize,
)
    requires
        0 <= i <= j <= end <= b.len(),
        forall|k: int| i <= k < j ==> !stage_stop(#[trigger] b[k]),
    ensures
        stages_scan(b, i, end, inner, pairs, out, stage_start) == stages_scan(
            b,
            j,
            end,
            inner,
            pairs,
            out,
            stage_start,
        ),
    decreases j - i,
{
    if i < j {
        lemma_skip_ref(b, i, end);
        assert(!stage_stop(b[i]));
        lemma_stages_jump(b, i + 1, j, end, inner, pairs, out, stage_start);
    }
}

/// A pipeline of a [`Plan`]: its stages, and for each stage the pipelines of
/// its subsearches.
pub(crate) type Pipeline = (Vec<(usize, usize)>, Vec<Vec<usize>>);

/// The subsearches of `stage` in a pipeline at `depth`: none past
/// `MAX_SUBSEARCH_DEPTH`.
pub(crate) open spec fn subs_of(
    b: Seq<u8>,
    pairs: Map<usize, usize>,
    stage: (usize, usize),
    depth: int,
) -> Seq<(usize, usize)> {
    if depth > MAX_SUBSEARCH_DEPTH {
        Seq::empty()
    } else {
        stages_ref(b, stage.0, stage.1 as int, true, pairs)
    }
}

/// Pipeline `id` of plan `p` is the pipeline `range` at `depth`: its stages
/// are the range's, each stage's subsearches are later pipelines of the plan,
/// each built from its subsearch.
pub(crate) open spec fn built(
    b: Seq<u8>,
    pairs: Map<usize, usize>,
    p: Seq<Pipeline>,
    id: int,
    range: (usize, usize),
    depth: int,
) -> bool
    decreases MAX_SUBSEARCH_DEPTH + 1 - depth,
{
    &&& 0 <= id < p.len()
    &&& p[id].0@ == stages_ref(b, range.0, range.1 as int, false, pairs)
    &&& p[id].1@.len() == p[id].0@.len()
    &&& forall|k: int|
        0 <= k < p[id].1@.len() ==> #[trigger] p[id].1@[k]@.len() == subs_of(
            b,
            pairs,
            p[id].0@[k],
            depth,
        ).len()
    &&& forall|k: int, c: int|
        0 <= k < p[id].1@.len() && 0 <= c < p[id].1@[k]@.len() ==> {
            &&& id < #[trigger] p[id].1@[k]@[c] < p.len()
            &&& (depth <= MAX_SUBSEARCH_DEPTH ==> built(
                b,
                pairs,
                p,
                p[id].1@[k]@[c] as int,
                subs_of(b, pairs, p[id].0@[k], depth)[c],
                depth + 1,
            ))
        }
}

/// The scanning walk of the pipeline `range` at `depth`, as the tests'
/// `walk_scanning` makes it: `(stages, -1)` opens a pipeline with its
/// stages, `(stages, k)` checks its stage `k`, the subsearches after the
/// stage (`first`) or before it.
pub(crate) open spec fn scan_ref(
    b: Seq<u8>,
    pairs: Map<usize, usize>,
    range: (usize, usize),
    depth: int,
    first: bool,
) -> Seq<(Seq<(usize, usize)>, int)>
    decreases MAX_SUBSEARCH_DEPTH + 1 - depth, 3int, 0int,
{
    let stages = stages_ref(b, range.0, range.1 as int, false, pairs);
    seq![(stages, -1int)] + scan_stages(b, pairs, stages, 0, depth, first)
}

/// The scanning walk's events of `stages` from stage `k` on.
pub(crate) open spec fn scan_stages(
    b: Seq<u8>,
    pairs: Map<usize, usize>,
    stages: Seq<(usize, usize)>,
    k: int,
    depth: int,
    first: bool,
) -> Seq<(Seq<(usize, usize)>, int)>
    decreases MAX_SUBSEARCH_DEPTH + 1 - depth, 2int, stages.len() - k,
{
    if 0 <= k < stages.len() {
        let subs = scan_subs(b, pairs, subs_of(b, pairs, stages[k], depth), 0, depth, first);
        (if first {
            seq![(stages, k)] + subs
        } else {
            subs + seq![(stages, k)]
        }) + scan_stages(b, pairs, stages, k + 1, depth, first)
    } else {
        Seq::empty()
    }
}

/// The scanning walks of subsearches `subs` from the `c`th on.
pub(crate) open spec fn scan_subs(
    b: Seq<u8>,
    pairs: Map<usize, usize>,
    subs: Seq<(usize, usize)>,
    c: int,
    depth: int,
    first: bool,
) -> Seq<(Seq<(usize, usize)>, int)>
    decreases MAX_SUBSEARCH_DEPTH + 1 - depth, 1int, subs.len() - c,
{
    if 0 <= c < subs.len() && depth <= MAX_SUBSEARCH_DEPTH {
        scan_ref(b, pairs, subs[c], depth + 1, first) + scan_subs(
            b,
            pairs,
            subs,
            c + 1,
            depth,
            first,
        )
    } else {
        Seq::empty()
    }
}

/// How many stages pipeline `id` of a plan has.
pub(crate) open spec fn stage_count(p: Seq<Pipeline>, id: int) -> int {
    if 0 <= id < p.len() {
        p[id].0@.len() as int
    } else {
        0
    }
}

/// The pipelines of the subsearches of stage `k` of pipeline `id`.
pub(crate) open spec fn children(p: Seq<Pipeline>, id: int, k: int) -> Seq<usize> {
    if 0 <= id < p.len() && 0 <= k < p[id].1@.len() {
        p[id].1@[k]@
    } else {
        Seq::empty()
    }
}

/// The plan's walk of pipeline `id`, a recursion over its subsearches:
/// `(id, -1)` opens it, `(id, k)` checks its stage `k`, the subsearches'
/// walks after the stage (`first`) or before it. A subsearch that is not a
/// later pipeline of the plan is not walked (a built plan has none).
pub(crate) open spec fn walk_ref(p: Seq<Pipeline>, id: int, first: bool) -> Seq<(int, int)>
    decreases p.len() - id, 3int, 0int,
{
    if 0 <= id < p.len() {
        seq![(id, -1int)] + stages_from(p, id, 0, first)
    } else {
        Seq::empty()
    }
}

/// The events of the stages of pipeline `id` from stage `k` on.
pub(crate) open spec fn stages_from(p: Seq<Pipeline>, id: int, k: int, first: bool) -> Seq<
    (int, int),
>
    decreases p.len() - id, 2int, stage_count(p, id) - k,
{
    if 0 <= id < p.len() && 0 <= k < stage_count(p, id) {
        stage_events(p, id, k, first) + stages_from(p, id, k + 1, first)
    } else {
        Seq::empty()
    }
}

/// The events of stage `k` of pipeline `id`: the stage and its subsearches.
pub(crate) open spec fn stage_events(p: Seq<Pipeline>, id: int, k: int, first: bool) -> Seq<
    (int, int),
>
    decreases p.len() - id, 1int, 0int,
{
    if 0 <= id < p.len() {
        if first {
            seq![(id, k)] + children_from(p, id, k, 0, first)
        } else {
            children_from(p, id, k, 0, first) + seq![(id, k)]
        }
    } else {
        Seq::empty()
    }
}

/// The walks of the subsearches of stage `k` of pipeline `id` from the
/// `c`th on.
pub(crate) open spec fn children_from(
    p: Seq<Pipeline>,
    id: int,
    k: int,
    c: int,
    first: bool,
) -> Seq<(int, int)>
    decreases p.len() - id, 0int, children(p, id, k).len() - c,
{
    if 0 <= id < p.len() && 0 <= c < children(p, id, k).len() {
        let child = children(p, id, k)[c] as int;
        (if id < child < p.len() {
            walk_ref(p, child, first)
        } else {
            Seq::empty()
        }) + children_from(p, id, k, c + 1, first)
    } else {
        Seq::empty()
    }
}

/// What a plan's walk hands its callbacks: the stages of the pipeline, and
/// the stage (`-1`: the pipeline opens).
pub(crate) open spec fn contents(p: Seq<Pipeline>, events: Seq<(int, int)>) -> Seq<
    (Seq<(usize, usize)>, int),
> {
    events.map_values(|e: (int, int)| (p[e.0].0@, e.1))
}

proof fn lemma_contents_add(p: Seq<Pipeline>, a: Seq<(int, int)>, c: Seq<(int, int)>)
    ensures
        contents(p, a + c) == contents(p, a) + contents(p, c),
{
    assert(contents(p, a + c) =~= contents(p, a) + contents(p, c));
}

/// A built pipeline stays built in a plan that only adds pipelines after
/// its own subtree or changes ones before it.
proof fn lemma_built_kept(
    b: Seq<u8>,
    pairs: Map<usize, usize>,
    p: Seq<Pipeline>,
    q: Seq<Pipeline>,
    id: int,
    range: (usize, usize),
    depth: int,
)
    requires
        built(b, pairs, p, id, range, depth),
        p.len() <= q.len(),
        forall|i: int| 0 <= i < p.len() ==> #[trigger] q[i] == p[i],
    ensures
        built(b, pairs, q, id, range, depth),
    decreases MAX_SUBSEARCH_DEPTH + 1 - depth,
{
    assert(q[id] == p[id]);
    assert forall|k: int, c: int| 0 <= k < q[id].1@.len() && 0 <= c < q[id].1@[k]@.len() implies {
        &&& id < #[trigger] q[id].1@[k]@[c] < q.len()
        &&& (depth <= MAX_SUBSEARCH_DEPTH ==> built(
            b,
            pairs,
            q,
            q[id].1@[k]@[c] as int,
            subs_of(b, pairs, q[id].0@[k], depth)[c],
            depth + 1,
        ))
    } by {
        let child = p[id].1@[k]@[c] as int;
        assert(id < child < p.len());
        if depth <= MAX_SUBSEARCH_DEPTH {
            lemma_built_kept(
                b,
                pairs,
                p,
                q,
                child,
                subs_of(b, pairs, p[id].0@[k], depth)[c],
                depth + 1,
            );
        }
    }
}

/// A built pipeline's walk hands out the scanning walk's events.
proof fn lemma_walk_scans(
    b: Seq<u8>,
    pairs: Map<usize, usize>,
    p: Seq<Pipeline>,
    id: int,
    range: (usize, usize),
    depth: int,
    first: bool,
)
    requires
        built(b, pairs, p, id, range, depth),
    ensures
        contents(p, walk_ref(p, id, first)) == scan_ref(b, pairs, range, depth, first),
    decreases MAX_SUBSEARCH_DEPTH + 1 - depth, 3int, 0int,
{
    let stages = p[id].0@;
    lemma_stages_scan(b, pairs, p, id, range, depth, first, 0);
    lemma_contents_add(p, seq![(id, -1int)], stages_from(p, id, 0, first));
    assert(contents(p, seq![(id, -1int)]) =~= seq![(stages, -1int)]);
}

proof fn lemma_stages_scan(
    b: Seq<u8>,
    pairs: Map<usize, usize>,
    p: Seq<Pipeline>,
    id: int,
    range: (usize, usize),
    depth: int,
    first: bool,
    k: int,
)
    requires
        built(b, pairs, p, id, range, depth),
        0 <= k,
    ensures
        contents(p, stages_from(p, id, k, first)) == scan_stages(
            b,
            pairs,
            p[id].0@,
            k,
            depth,
            first,
        ),
    decreases MAX_SUBSEARCH_DEPTH + 1 - depth, 2int, p[id].0@.len() - k,
{
    let stages = p[id].0@;
    assert(stage_count(p, id) == stages.len());
    if k < stages.len() {
        assert(stages_from(p, id, k, first) == stage_events(p, id, k, first) + stages_from(
            p,
            id,
            k + 1,
            first,
        ));
        lemma_stages_scan(b, pairs, p, id, range, depth, first, k + 1);
        lemma_subs_scan(b, pairs, p, id, range, depth, first, k, 0);
        let kids = children_from(p, id, k, 0, first);
        let me = seq![(id, k)];
        assert(contents(p, me) =~= seq![(stages, k)]);
        if first {
            lemma_contents_add(p, me, kids);
            lemma_contents_add(p, me + kids, stages_from(p, id, k + 1, first));
        } else {
            lemma_contents_add(p, kids, me);
            lemma_contents_add(p, kids + me, stages_from(p, id, k + 1, first));
        }
    } else {
        assert(contents(p, stages_from(p, id, k, first)) =~= Seq::empty());
    }
}

proof fn lemma_subs_scan(
    b: Seq<u8>,
    pairs: Map<usize, usize>,
    p: Seq<Pipeline>,
    id: int,
    range: (usize, usize),
    depth: int,
    first: bool,
    k: int,
    c: int,
)
    requires
        built(b, pairs, p, id, range, depth),
        0 <= k < p[id].0@.len(),
        0 <= c,
    ensures
        contents(p, children_from(p, id, k, c, first)) == scan_subs(
            b,
            pairs,
            subs_of(b, pairs, p[id].0@[k], depth),
            c,
            depth,
            first,
        ),
    decreases MAX_SUBSEARCH_DEPTH + 1 - depth, 1int, p[id].1@[k]@.len() - c,
{
    let subs = subs_of(b, pairs, p[id].0@[k], depth);
    let kids = children(p, id, k);
    assert(kids.len() == subs.len());
    if c < kids.len() {
        let child = kids[c] as int;
        assert(id < child < p.len());
        // Past the depth cut a pipeline has no subsearches.
        assert(depth <= MAX_SUBSEARCH_DEPTH);
        lemma_walk_scans(b, pairs, p, child, subs[c], depth + 1, first);
        lemma_subs_scan(b, pairs, p, id, range, depth, first, k, c + 1);
        lemma_contents_add(p, walk_ref(p, child, first), children_from(p, id, k, c + 1, first));
    } else {
        assert(contents(p, children_from(p, id, k, c, first)) =~= Seq::empty());
    }
}

/// A built pipeline stays built when a pipeline before it changes.
proof fn lemma_built_kept_after(
    b: Seq<u8>,
    pairs: Map<usize, usize>,
    p: Seq<Pipeline>,
    q: Seq<Pipeline>,
    id: int,
    range: (usize, usize),
    depth: int,
    changed: int,
)
    requires
        built(b, pairs, p, id, range, depth),
        changed < id,
        q.len() == p.len(),
        forall|i: int| 0 <= i < p.len() && i != changed ==> #[trigger] q[i] == p[i],
    ensures
        built(b, pairs, q, id, range, depth),
    decreases MAX_SUBSEARCH_DEPTH + 1 - depth,
{
    assert(q[id] == p[id]);
    assert forall|k: int, c: int| 0 <= k < q[id].1@.len() && 0 <= c < q[id].1@[k]@.len() implies {
        &&& id < #[trigger] q[id].1@[k]@[c] < q.len()
        &&& (depth <= MAX_SUBSEARCH_DEPTH ==> built(
            b,
            pairs,
            q,
            q[id].1@[k]@[c] as int,
            subs_of(b, pairs, q[id].0@[k], depth)[c],
            depth + 1,
        ))
    } by {
        if depth <= MAX_SUBSEARCH_DEPTH {
            lemma_built_kept_after(
                b,
                pairs,
                p,
                q,
                p[id].1@[k]@[c] as int,
                subs_of(b, pairs, p[id].0@[k], depth)[c],
                depth + 1,
                changed,
            );
        }
    }
}

/// What is left of the walk of an open pipeline.
#[verifier::opaque]
pub(crate) open spec fn rest(
    p: Seq<Pipeline>,
    id: int,
    next: int,
    inner: Option<usize>,
    first: bool,
) -> Seq<(int, int)> {
    if 0 <= id < p.len() && 0 <= next < stage_count(p, id) {
        match inner {
            None => stage_events(p, id, next, first) + stages_from(p, id, next + 1, first),
            Some(c) => children_from(p, id, next, c as int, first) + (if first {
                Seq::empty()
            } else {
                seq![(id, next)]
            }) + stages_from(p, id, next + 1, first),
        }
    } else {
        Seq::empty()
    }
}

/// What is left of a walk whose open pipelines are `frames`, the innermost
/// last.
pub(crate) open spec fn left<S>(p: Seq<Pipeline>, frames: Seq<Frame<S>>, first: bool) -> Seq<
    (int, int),
>
    decreases frames.len(),
{
    if frames.len() == 0 {
        Seq::empty()
    } else {
        let f = frames.last();
        rest(p, f.id as int, f.next as int, f.inner, first) + left(p, frames.drop_last(), first)
    }
}

/// What is left of a pipeline's walk once its stage `next` starts.
proof fn lemma_rest_open(p: Seq<Pipeline>, id: int, next: int, first: bool)
    requires
        0 <= id < p.len(),
        0 <= next < stage_count(p, id),
    ensures
        rest(p, id, next, None, first) == (if first {
            seq![(id, next)]
        } else {
            Seq::empty()
        }) + rest(p, id, next, Some(0usize), first),
{
    reveal(rest);
    assert(rest(p, id, next, None, first) =~= (if first {
        seq![(id, next)]
    } else {
        Seq::empty()
    }) + rest(p, id, next, Some(0usize), first));
}

/// What is left of a pipeline's walk once its stage's `c`th subsearch opens.
proof fn lemma_rest_child(p: Seq<Pipeline>, id: int, next: int, c: usize, d: usize, first: bool)
    requires
        0 <= id < p.len(),
        0 <= next < stage_count(p, id),
        c < children(p, id, next).len(),
        d == c + 1,
    ensures
        ({
            let child = children(p, id, next)[c as int] as int;
            rest(p, id, next, Some(c), first) == (if id < child < p.len() {
                walk_ref(p, child, first)
            } else {
                Seq::empty()
            }) + rest(p, id, next, Some(d), first)
        }),
{
    reveal(rest);
    let child = children(p, id, next)[c as int] as int;
    let walked = if id < child < p.len() {
        walk_ref(p, child, first)
    } else {
        Seq::empty()
    };
    assert(children_from(p, id, next, c as int, first) == walked + children_from(
        p,
        id,
        next,
        d as int,
        first,
    ));
    assert(rest(p, id, next, Some(c), first) =~= walked + rest(p, id, next, Some(d), first));
}

/// What is left of a pipeline's walk once its stage's subsearches are done.
proof fn lemma_rest_close(p: Seq<Pipeline>, id: int, next: int, c: usize, first: bool)
    requires
        0 <= id < p.len(),
        0 <= next < stage_count(p, id),
        c >= children(p, id, next).len(),
    ensures
        rest(p, id, next, Some(c), first) == (if first {
            Seq::empty()
        } else {
            seq![(id, next)]
        }) + rest(p, id, next + 1, None, first),
{
    reveal(rest);
    assert(children_from(p, id, next, c as int, first) =~= Seq::empty());
    if next + 1 < stage_count(p, id) {
        assert(rest(p, id, next + 1, None, first) == stages_from(p, id, next + 1, first));
    } else {
        assert(stages_from(p, id, next + 1, first) =~= Seq::empty());
        assert(rest(p, id, next + 1, None, first) =~= Seq::empty());
    }
    assert(rest(p, id, next, Some(c), first) =~= (if first {
        Seq::empty()
    } else {
        seq![(id, next)]
    }) + rest(p, id, next + 1, None, first));
}

/// Nothing is left of a pipeline walked to its end.
proof fn lemma_rest_done(p: Seq<Pipeline>, id: int, next: int, inner: Option<usize>, first: bool)
    requires
        !(0 <= id < p.len() && 0 <= next < stage_count(p, id)),
    ensures
        rest(p, id, next, inner, first) == Seq::<(int, int)>::empty(),
{
    reveal(rest);
}

/// What is left of a walk with one more open pipeline.
proof fn lemma_left_push<S>(p: Seq<Pipeline>, frames: Seq<Frame<S>>, f: Frame<S>, first: bool)
    ensures
        left(p, frames.push(f), first) == rest(p, f.id as int, f.next as int, f.inner, first)
            + left(p, frames, first),
{
    assert(frames.push(f).drop_last() =~= frames);
}

impl<S> Walker<S> {
    /// The events so far and those left make the plan's walk.
    pub(crate) open spec fn inv(&self, p: Seq<Pipeline>, first: bool) -> bool {
        self.trace@ + left(p, self.frames@, first) == walk_ref(p, 0, first)
    }
}

} // verus!

#[cfg(debug_assertions)]
thread_local! {
    static NESTED_SCANS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Notes a scan into a subsearch's text by a check that could not jump over
/// it (outside a walk, or a `[` never closed). Debug builds only.
#[inline]
pub(crate) fn count_nested_scan() {
    #[cfg(debug_assertions)]
    NESTED_SCANS.set(NESTED_SCANS.get() + 1);
}

/// How many scans into a subsearch's text this thread made byte by byte
/// ([`count_nested_scan`]); within an analysis of closed subsearches, none.
/// Debug builds only, for `tests/subsearch_depth.rs`. Not API.
#[cfg(debug_assertions)]
#[doc(hidden)]
pub fn nested_scans() -> usize {
    NESTED_SCANS.get()
}

/// The source and bracket pairs of the walk running on this thread.
type Pairs = (
    usize,
    usize,
    std::rc::Rc<std::collections::HashMap<usize, usize>>,
);

thread_local! {
    static PAIRS: std::cell::RefCell<Option<Pairs>> = const { std::cell::RefCell::new(None) };
}

/// Installs a walk's pairs for its stages, and puts back the ones before it.
struct Installed(Option<Pairs>);

impl Installed {
    fn new(source: &str, pairs: std::rc::Rc<std::collections::HashMap<usize, usize>>) -> Self {
        let mine = (source.as_ptr() as usize, source.len(), pairs);
        Installed(PAIRS.with(|p| p.replace(Some(mine))))
    }
}

impl Drop for Installed {
    fn drop(&mut self) {
        let before = self.0.take();
        PAIRS.with(|p| *p.borrow_mut() = before);
    }
}

/// The `]` that closes the `[` at `open`, from the walk running on this
/// thread over `source`; `None` outside a walk or for a `[` never closed, and
/// the caller scans. A stage checked within a walk then reads a subsearch's
/// text once, not once per level above it.
pub(crate) fn closing_bracket(source: &str, open: usize) -> Option<usize> {
    PAIRS.with(|p| match &*p.borrow() {
        Some((at, len, pairs)) if *at == source.as_ptr() as usize && *len == source.len() => {
            pairs.get(&open).copied()
        }
        _ => None,
    })
}

/// Walks the pipeline `start..end` and every subsearch in it, depth first and
/// in order, as a recursion over the subsearches would, but on a stack of its
/// own: a recursion per `[` overflowed a 1 MB stack on a query nested 1,000
/// deep. `enter` opens a pipeline (its stages given) and returns its state;
/// `stage` checks one stage (its index in the pipeline) with that state.
pub(crate) fn walk_pipelines<S>(
    source: &str,
    (start, end): (usize, usize),
    hidden: HiddenRule,
    order: Order,
    enter: impl FnMut(&[(usize, usize)]) -> S,
    stage: impl FnMut(&mut S, usize, (usize, usize)),
) {
    // The plan an analysis installed for this text and range, else one of
    // this walk's own (ADR 0014 §5: the analysis's walks that read the text
    // alike, perf, CIM, declared datasets and the search operators, each
    // scanned it again).
    let installed = PLAN.with(|p| {
        p.borrow()
            .as_ref()
            .filter(|plan| plan.serves(source, (start, end), hidden))
            .map(std::rc::Rc::clone)
    });
    let plan =
        installed.unwrap_or_else(|| std::rc::Rc::new(Plan::new(source, (start, end), hidden)));
    plan.walk(source, order, enter, stage);
}

/// The pipelines of a text, its stages and their subsearches, scanned once:
/// what [`walk_pipelines`] walks, in either [`Order`].
pub(crate) struct Plan {
    at: usize,
    len: usize,
    range: (usize, usize),
    hidden: HiddenRule,
    pairs: std::rc::Rc<std::collections::HashMap<usize, usize>>,
    /// Each pipeline: its stages, and for each stage the pipelines of its
    /// subsearches (indices into `frames`). The first is the outer one.
    frames: Vec<Pipeline>,
}

impl Plan {
    /// Scans `start..end` of `source` as [`walk_pipelines`] does, every
    /// subsearch to [`MAX_SUBSEARCH_DEPTH`] (`plan_of`).
    fn new(source: &str, (start, end): (usize, usize), hidden: HiddenRule) -> Self {
        let (pairs, frames, scans) = plan_of(source, (start, end), hidden);
        #[cfg(test)]
        TOP_LEVELS.set(TOP_LEVELS.get() + scans);
        #[cfg(not(test))]
        let _ = scans;
        Self {
            at: source.as_ptr() as usize,
            len: source.len(),
            range: (start, end),
            // Another rule (the tests' copies) only misses the plan and scans
            // again, to the same result (the plan tests hold that).
            hidden,
            pairs: std::rc::Rc::new(pairs),
            frames,
        }
    }

    /// Whether this plan is of `range` of this very `source` (its address
    /// and length, while the analysis that installed it borrows it).
    fn serves(&self, source: &str, range: (usize, usize), hidden: HiddenRule) -> bool {
        self.at == source.as_ptr() as usize
            && self.len == source.len()
            && self.range == range
            && self.hidden == hidden
    }

    /// The walk: `enter` opens a pipeline, `stage` checks a stage, depth
    /// first and in order, the subsearches before or after their stage. The
    /// steps are `Walker`'s, proved to hand out the plan's walk; this keeps
    /// the callbacks and the pairs the stages read.
    fn walk<S>(
        &self,
        source: &str,
        order: Order,
        mut enter: impl FnMut(&[(usize, usize)]) -> S,
        mut stage: impl FnMut(&mut S, usize, (usize, usize)),
    ) {
        // The stages' own scans jump over a subsearch by it too ([`closing_bracket`]).
        let _installed = Installed::new(source, std::rc::Rc::clone(&self.pairs));
        let Some((outer, _)) = self.frames.first() else {
            return;
        };
        let first = order == Order::StageFirst;
        let mut walker = Walker::new(&self.frames, first, enter(outer));
        loop {
            match walker.step(&self.frames, first) {
                Step::Done => return,
                Step::Leave => {}
                Step::Stage(top, at, range) => {
                    if let Some(frame) = walker.frames.get_mut(top) {
                        stage(&mut frame.state, at, range);
                    }
                }
                Step::Enter(child) => {
                    if let Some((stages, _)) = self.frames.get(child) {
                        let entered = enter(stages);
                        walker.open(&self.frames, first, child, entered);
                    }
                }
            }
        }
    }
}

thread_local! {
    static PLAN: std::cell::RefCell<Option<std::rc::Rc<Plan>>> =
        const { std::cell::RefCell::new(None) };
}

/// A plan installed for the walks of one analysis of `source`, and the one
/// before it put back on drop.
#[must_use = "the plan is installed while the scope lives"]
pub(crate) struct PlanScope<'a> {
    before: Option<std::rc::Rc<Plan>>,
    /// The text's hidden spans, installed beside the plan and put back with it (`hidden`).
    _spans: crate::hidden::Scope<'a>,
}

/// Scans the whole of `source` once for the analysis's walks, which read it
/// alike (perf, CIM, declared datasets and the search operators). The scope
/// borrows `source`, so the plan, keyed by its address, cannot outlive it.
pub(crate) fn plan_scope(source: &str) -> PlanScope<'_> {
    let plan = std::rc::Rc::new(Plan::new(source, (0, source.len()), HiddenRule::Scan));
    PlanScope {
        before: PLAN.with(|p| p.replace(Some(plan))),
        _spans: crate::hidden::scope(source),
    }
}

impl Drop for PlanScope<'_> {
    fn drop(&mut self) {
        let before = self.before.take();
        PLAN.with(|p| *p.borrow_mut() = before);
    }
}

#[cfg(test)]
thread_local! {
    /// The pipeline scans on this thread: [`top_levels`].
    static TOP_LEVELS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many times this thread split a pipeline's text into stages or
/// subsearches (ADR 0014 §7).
#[cfg(test)]
pub(crate) fn top_levels() -> usize {
    TOP_LEVELS.get()
}

#[cfg(test)]
mod plan_tests {
    use super::*;

    fn installed_plan() -> Option<std::rc::Rc<Plan>> {
        PLAN.with(|p| p.borrow().clone())
    }

    /// Outside a walk the `]` is found by a scan, nested pairs counted: the end is just past it.
    #[test]
    fn a_subsearch_scanned_alone_ends_past_its_closing_bracket() {
        let source = "[a [b] c] d";
        assert_eq!(end_of_brackets(source, 0, source.len()), 9);
        assert_eq!(end_of_brackets(source, 3, source.len()), 6);
        // Never closed: the end of the range.
        assert_eq!(end_of_brackets("[a [b", 0, 5), 5);
    }

    /// Within a walk the pair it installed answers, cut at the range's end.
    #[test]
    fn a_walk_s_pair_ends_a_subsearch_past_its_bracket_or_at_the_range_s_end() {
        let source = "[a [b] c] d";
        let pairs = std::rc::Rc::new(std::collections::HashMap::from([(0, 8), (3, 5)]));
        let _installed = Installed::new(source, pairs);
        assert_eq!(closing_bracket(source, 0), Some(8));
        assert_eq!(end_of_brackets(source, 0, source.len()), 9);
        assert_eq!(end_of_brackets(source, 3, source.len()), 6);
        // A `]` at the range's end or past it: the range's end.
        assert_eq!(end_of_brackets(source, 0, 8), 8);
        assert_eq!(end_of_brackets(source, 0, 7), 7);
    }

    #[test]
    fn a_word_followed_by_a_comparison_is_a_field() {
        for (source, at) in [("stats=1", 5), ("stats != 1", 5), ("x<2", 1), ("x >2", 1)] {
            assert!(is_field(source, at, source.len()), "{source}");
        }
        for (source, at) in [("stats count", 5), ("stats", 5), ("x (y)", 1)] {
            assert!(!is_field(source, at, source.len()), "{source}");
        }
    }

    #[test]
    fn a_dropped_plan_scope_puts_the_plan_before_it_back() {
        assert!(installed_plan().is_none());
        let outer = plan_scope("a | b");
        let outer_plan = installed_plan().expect("the outer plan");
        {
            let _inner = plan_scope("c | d | e");
            let inner_plan = installed_plan().expect("the inner plan");
            assert!(!std::rc::Rc::ptr_eq(&outer_plan, &inner_plan));
        }
        let back = installed_plan().expect("the outer plan again");
        assert!(std::rc::Rc::ptr_eq(&outer_plan, &back));
        drop(back);
        drop(outer);
        assert!(installed_plan().is_none());
    }

    // [`bracket_pairs`] and [`top_level`] as they were: `hidden` asked at
    // every byte. The scanning walk below reads them, as it did.
    /// Every `[` of `start..end` and the `]` that closes it, found in one pass;
    /// a `[` never closed is absent.
    fn bracket_pairs_bytewise(
        source: &str,
        (start, end): (usize, usize),
        hidden: Hidden,
    ) -> std::collections::HashMap<usize, usize> {
        let bytes = source.as_bytes();
        let (mut open, mut pairs) = (Vec::new(), std::collections::HashMap::new());
        let mut i = start;
        while i < end {
            if let Some(next) = hidden(source, i, end) {
                i = next;
                continue;
            }
            match bytes[i] {
                b'[' => open.push(i),
                b']' => {
                    if let Some(at) = open.pop() {
                        pairs.insert(at, i);
                    }
                }
                _ => {}
            }
            i += 1;
        }
        pairs
    }

    /// The stages of `start..end` and, with `inner`, the subsearches of it, at
    /// its top level: a subsearch is jumped over by its pair, never rescanned
    /// (each level of a walk read all the text nested inside it). After a `[`
    /// never closed nothing splits, and it opens no subsearch, as before.
    fn top_level_bytewise(
        source: &str,
        (start, end): (usize, usize),
        hidden: Hidden,
        pairs: &std::collections::HashMap<usize, usize>,
        inner: bool,
    ) -> Vec<(usize, usize)> {
        let bytes = source.as_bytes();
        let (mut out, mut stage_start, mut i) = (Vec::new(), start, start);
        while i < end {
            if let Some(next) = hidden(source, i, end) {
                i = next;
                continue;
            }
            match bytes[i] {
                b'|' if !inner => {
                    out.push((stage_start, i));
                    stage_start = i + 1;
                }
                b'[' => match pairs.get(&i) {
                    Some(&close) if close < end => {
                        if inner {
                            out.push((i + 1, close));
                        }
                        i = close + 1;
                        continue;
                    }
                    _ => break,
                },
                _ => {}
            }
            i += 1;
        }
        if !inner && stage_start < end {
            out.push((stage_start, end));
        }
        out
    }

    /// [`walk_pipelines`] as it was before plans: every pipeline scanned as
    /// the walk reaches it.
    fn walk_scanning<S>(
        source: &str,
        (start, end): (usize, usize),
        hidden: Hidden,
        order: Order,
        mut enter: impl FnMut(&[(usize, usize)]) -> S,
        mut stage: impl FnMut(&mut S, usize, (usize, usize)),
    ) {
        struct Frame<S> {
            stages: Vec<(usize, usize)>,
            state: S,
            next: usize,
            inner: Option<std::vec::IntoIter<(usize, usize)>>,
        }
        let pairs = std::rc::Rc::new(bracket_pairs_bytewise(source, (start, end), hidden));
        let _installed = Installed::new(source, std::rc::Rc::clone(&pairs));
        let stages = |range| top_level_bytewise(source, range, hidden, &pairs, false);
        let mut open = |stages: Vec<(usize, usize)>| {
            let entered = enter(&stages);
            Frame {
                stages,
                state: entered,
                next: 0,
                inner: None,
            }
        };
        let mut frames = vec![open(stages((start, end)))];
        while let Some(top) = frames.len().checked_sub(1) {
            let depth = frames.len();
            let frame = &mut frames[top];
            let Some(&range) = frame.stages.get(frame.next) else {
                frames.pop();
                continue;
            };
            let at = frame.next;
            let inner = frame.inner.get_or_insert_with(|| {
                if order == Order::StageFirst {
                    stage(&mut frame.state, at, range);
                }
                if depth > MAX_SUBSEARCH_DEPTH {
                    Vec::new().into_iter()
                } else {
                    top_level_bytewise(source, range, hidden, &pairs, true).into_iter()
                }
            });
            if let Some(sub) = inner.next() {
                let child = open(stages(sub));
                frames.push(child);
                continue;
            }
            frame.inner = None;
            if order == Order::SubsearchesFirst {
                stage(&mut frame.state, at, range);
            }
            frame.next += 1;
        }
    }

    /// Searches like the corpus's, written here: an engine crate reads no file
    /// (`check-io-free.sh`).
    const SAMPLES: &[&str] = &[
        "index=main sourcetype=access_combined status>=500 | stats count by host | where count > 10 | sort - count",
        "index=web [search index=threat | fields src_ip | rename src_ip as clientip] | table _time clientip uri",
        "search index=a \"quoted | pipe\" `macro(arg)` | eval x=if(a==\"[\", 1, 2) | append [| makeresults | eval y=1 [inner]]",
        "| tstats count from datamodel=Endpoint.Processes where Processes.process_name=cmd.exe by Processes.dest | `drop_dm_object_name(Processes)`",
        "index=main | join type=left host [search index=other | stats latest(_time) as t by host] | lookup assets ip as src",
        "index=x ``` a comment | with pipes [ ] ``` | stats count",
        "index=x [search index=y [search index=z [search index=w | head 1] | head 2] | head 3]",
        "index=main | eval a=\"unclosed [ | stats count",
        "index=main [search index=b | ",
        "",
    ];

    fn texts() -> Vec<String> {
        let mut out: Vec<String> = SAMPLES.iter().map(|s| (*s).to_owned()).collect();
        let cut: Vec<String> = SAMPLES
            .iter()
            .flat_map(|t| {
                t.char_indices()
                    .step_by(2)
                    .map(|(i, _)| t.get(..i).unwrap().to_owned())
            })
            .collect();
        out.extend(cut);
        let depth = MAX_SUBSEARCH_DEPTH + 3;
        out.push(format!(
            "index=a {}index=b{}",
            "[search ".repeat(depth),
            "]".repeat(depth)
        ));
        out
    }

    type Event = (char, usize, (usize, usize), Vec<(usize, usize)>);

    fn record(
        source: &str,
        order: Order,
        walk: impl Fn(
            &str,
            Order,
            &mut dyn FnMut(&[(usize, usize)]) -> usize,
            &mut dyn FnMut(&mut usize, usize, (usize, usize)),
        ),
    ) -> Vec<Event> {
        let events = std::cell::RefCell::new(Vec::new());
        let opened = std::cell::Cell::new(0);
        walk(
            source,
            order,
            &mut |stages| {
                opened.set(opened.get() + 1);
                events
                    .borrow_mut()
                    .push(('e', opened.get(), (0, 0), stages.to_vec()));
                opened.get()
            },
            &mut |pipeline, index, range| {
                let bracket = closing_bracket(source, range.0);
                events.borrow_mut().push((
                    's',
                    *pipeline,
                    range,
                    vec![(index, bracket.unwrap_or(0))],
                ));
            },
        );
        events.into_inner()
    }

    /// A plan walks the pipelines, in each order, exactly as the scanning walk
    /// did: the same pipelines opened, the same stages checked, in the same
    /// order, with the same subsearch brackets installed (ADR 0014 §5).
    #[test]
    fn a_plan_walks_as_the_scanning_walk() {
        let rules: [(Hidden, HiddenRule); 2] = [
            (skip_hidden, HiddenRule::Scan),
            (crate::search_operators::skip_hidden_own, HiddenRule::Own),
        ];
        for source in texts() {
            for (hidden, rule) in rules {
                for order in [Order::StageFirst, Order::SubsearchesFirst] {
                    let scanned = record(&source, order, |s, o, e, st| {
                        walk_scanning(s, (0, s.len()), hidden, o, e, st);
                    });
                    let planned = record(&source, order, |s, o, e, st| {
                        Plan::new(s, (0, s.len()), rule).walk(s, o, e, st);
                    });
                    assert_eq!(planned, scanned, "{source:?}");
                    // Installed for the analysis's rule: another rule's walk
                    // misses it and scans its own, to the same result.
                    let _scope = plan_scope(&source);
                    let installed = record(&source, order, |s, o, e, st| {
                        walk_pipelines(s, (0, s.len()), rule, o, e, st);
                    });
                    assert_eq!(installed, scanned, "{source:?}");
                }
            }
        }
    }

    /// An installed plan serves only a walk of its own text, range and rule:
    /// the same text at another address, another range, or another rule scans
    /// for itself (and a narrower range finds its own stages, not the plan's).
    #[test]
    fn an_installed_plan_serves_only_its_own_text_range_and_rule() {
        let source = SAMPLES[1];
        let scans = |text: &str, range: (usize, usize), rule: HiddenRule| {
            let before = top_levels();
            let events = record(text, Order::StageFirst, |s, o, e, st| {
                walk_pipelines(s, range, rule, o, e, st);
            });
            (top_levels() - before, events)
        };
        let whole = (0, source.len());
        let narrow = (0, source.find(" | table").unwrap_or(source.len()));
        assert!(narrow.1 < whole.1);
        let fresh_narrow = scans(source, narrow, HiddenRule::Scan).1;

        let _scope = plan_scope(source);
        // Its own text, range and rule: the installed plan, no scan.
        assert_eq!(scans(source, whole, HiddenRule::Scan).0, 0);
        // The same text and rule over a narrower range: a scan of its own.
        let (n, events) = scans(source, narrow, HiddenRule::Scan);
        assert!(n > 0, "the plan of another range was used");
        assert_eq!(events, fresh_narrow);
        // The same text and range under another rule.
        assert!(scans(source, whole, HiddenRule::Own).0 > 0);
        // The same bytes at another address.
        let copy = source.to_owned();
        assert!(scans(&copy, whole, HiddenRule::Scan).0 > 0);
    }

    /// A plan scans each pipeline's text into stages once, and each stage once for its
    /// subsearches: a pipeline of `n` stages costs `n + 1` scans, its subsearches theirs.
    #[test]
    fn a_plan_scans_each_pipeline_and_each_stage_once() {
        let scans = |source: &str| {
            let before = top_levels();
            let _ = Plan::new(source, (0, source.len()), HiddenRule::Scan);
            top_levels() - before
        };
        assert_eq!(scans("search a"), 2);
        assert_eq!(scans("search a | stats count"), 3);
        assert_eq!(scans("search a [search b | head 1] | stats count"), 6);
    }

    /// An analysis scans its pipelines once, for every walk that reads them
    /// (perf, CIM, declared datasets and the search operators share one
    /// rule): the search operators' copy of the rule scanned them a second
    /// time (ADR 0014 §7).
    #[test]
    fn an_analysis_scans_its_pipelines_once() {
        let source = SAMPLES[1];
        let before = top_levels();
        let _ = Plan::new(source, (0, source.len()), HiddenRule::Scan);
        let once = top_levels() - before;
        let before = top_levels();
        crate::analyze(source);
        assert_eq!(top_levels() - before, once);
    }

    /// The rule finds hidden text only where [`next_stop`] stops: at a quote
    /// or a backtick, `None` at every other byte, which a scan jumps over
    /// (the [`Hidden`] contract).
    #[test]
    fn hidden_text_starts_only_at_a_stop() {
        let text: String = (0u8..=127)
            .map(char::from)
            .chain(['é', '\u{1F600}'])
            .collect();
        for source in texts().iter().chain([&text]) {
            for (i, byte) in source.bytes().enumerate() {
                if !matches!(byte, b'"' | b'\'' | b'`') {
                    assert_eq!(skip_hidden(source, i, source.len()), None, "{source:?} {i}");
                }
            }
        }
    }

    /// The search operators' rule is the scan's: the same end of hidden text
    /// at every byte of the samples, their prefixes and generated texts.
    #[test]
    fn the_search_operators_rule_is_the_scans() {
        let mut probes = texts();
        let mut seed: u32 = 11;
        for _ in 0..400 {
            let mut t = String::new();
            for _ in 0..(seed >> 16) % 24 {
                seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
                t.push(b"\"'`\\a |["[((seed >> 16) % 8) as usize] as char);
            }
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            probes.push(t);
        }
        for source in &probes {
            for end in 0..=source.len() {
                for i in 0..=end {
                    assert_eq!(
                        skip_hidden(source, i, end),
                        crate::search_operators::skip_hidden_own(source, i, end),
                        "{source:?} {i} {end}"
                    );
                }
            }
        }
    }

    thread_local! {
        static ASKED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    pub(super) fn counting(source: &str, i: usize, end: usize) -> Option<usize> {
        ASKED.set(ASKED.get() + 1);
        skip_hidden(source, i, end)
    }

    /// A scan asks its rule only at the bytes hidden text or a stage's
    /// structure starts with, where it asked at every byte (ADR 0014 §4, §7):
    /// and finds the same stages and pairs.
    #[test]
    fn a_scan_asks_its_rule_only_where_hidden_text_can_start() {
        for source in texts() {
            let range = (0, source.len());
            let pairs = bracket_pairs(&source, range, HiddenRule::Scan);
            assert_eq!(
                pairs,
                bracket_pairs_bytewise(&source, range, skip_hidden),
                "{source:?}"
            );
            for inner in [false, true] {
                assert_eq!(
                    top_level(&source, range, HiddenRule::Scan, &pairs, inner),
                    top_level_bytewise(&source, range, skip_hidden, &pairs, inner),
                    "{source:?}"
                );
            }
            let stops = source
                .bytes()
                .filter(|&b| matches!(b, b'"' | b'\'' | b'`' | b'[' | b']' | b'|'))
                .count();
            ASKED.set(0);
            let _ = Plan::new(&source, range, HiddenRule::Counting);
            let asked = ASKED.get();
            assert!(
                asked <= 3 * stops.max(1),
                "{source:?}: {asked} asks, {stops} stops"
            );
            if source.len() > 40 {
                ASKED.set(0);
                let _ = bracket_pairs_bytewise(&source, range, counting);
                assert!(ASKED.get() > asked, "{source:?}");
            }
        }
    }
}

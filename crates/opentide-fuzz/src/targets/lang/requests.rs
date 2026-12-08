//! The editor's requests on a document (#2768): each at offsets drawn from the
//! text, each answer held to what a client needs of it.

use opentide_analysis::{HighlightToken, LanguageId, MemoryWorkspace};
use opentide_core::{ByteSpan, Position, Range};

use super::Setting;
use crate::oracles::{self, Cover};

/// `count` offsets of `text`, drawn from the text itself: the same text gives
/// the same offsets, so a saved input stays one input. The ends, the edges of
/// the tokens (where an editor's cursor is: after a name, before a bracket)
/// and offsets from a hash of the bytes, each on a character boundary. The
/// places an editor's column arithmetic goes wrong are aimed at, not left to
/// the text the fuzzer happens to have: just before and after a character of
/// four bytes (two UTF-16 units: a surrogate pair), and before and after the
/// `\r` of a CRLF pair (between its two bytes).
#[must_use]
pub fn offsets(text: &str, tokens: &[HighlightToken], count: usize) -> Vec<usize> {
    let mut state = oracles::fingerprint(text.as_bytes()) | 1;
    let mut next = move || {
        // xorshift64: a draw is a function of the text alone.
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let edges: Vec<usize> = tokens
        .iter()
        .flat_map(|token| [token.span.start, token.span.end])
        .collect();
    // The four the targets asked before the offsets were drawn stay: the saved
    // inputs that found crashes at them still reach them.
    let mut found = vec![0, text.len(), text.len() / 3, text.len() / 2];
    let mut sharp: Vec<usize> = Vec::new();
    for (at, ch) in text.char_indices() {
        if ch.len_utf8() == 4 {
            sharp.extend([at, at + ch.len_utf8()]);
        } else if ch == '\r' && text.as_bytes().get(at + 1) == Some(&b'\n') {
            sharp.extend([at, at + 1]);
        }
    }
    // Up to four of them, drawn.
    for _ in 0..sharp.len().min(4) {
        let pick = usize::try_from(next() % sharp.len() as u64).unwrap_or(0);
        found.push(sharp.swap_remove(pick));
    }
    while found.len() < count {
        let draw = next();
        let at = match (draw & 3, edges.is_empty()) {
            (0, _) | (_, true) => (draw >> 8) as usize % (text.len() + 1),
            _ => edges
                .get((draw >> 8) as usize % edges.len().max(1))
                .copied()
                .unwrap_or(0),
        };
        found.push(at);
    }
    found.truncate(count);
    found
        .into_iter()
        .map(|offset| text.floor_char_boundary(offset.min(text.len())))
        .collect()
}

/// Hover, completion and signature help at `offset` through the document API,
/// which has no platform of its own: the default dialect.
pub fn positional_document(
    host: &MemoryWorkspace,
    language: LanguageId,
    text: &str,
    offset: usize,
) {
    let _ = opentide_analysis::hover(host, language, text, offset);
    let _ = opentide_analysis::completions(host, language, text, offset);
    let _ = opentide_analysis::signature_help(host, language, text, offset);
}

/// The same three through the engine under the drawn setting, which reaches
/// the dialects the document API does not.
pub fn positional_engine(language: LanguageId, text: &str, offset: usize, setting: &Setting) {
    if let Some(engine) = opentide_analysis::engines::engine(language) {
        let setting = setting.engine();
        let _ = engine.hover(text, offset, &setting);
        let _ = engine.completions(text, offset, &setting);
        let _ = engine.signature_help(text, offset, &setting);
    }
}

/// The requests that are about the whole document: semantic tokens,
/// the compiled forms and, for YARA, the editing requests.
pub fn whole(language: LanguageId, text: &str) {
    semantic_tokens(language, text);
    match language {
        LanguageId::Kql if parses(language, text) => {
            for tenant in ["", "tenant-a"] {
                oracles::reparses(language, &opentide_analysis::compiled_kql(text, tenant));
            }
        }
        LanguageId::Spl if parses(language, text) => {
            oracles::reparses(language, &opentide_analysis::compiled_spl(text));
        }
        LanguageId::Yara => yara(text),
        _ => {}
    }
}

/// Whether `text` has no syntax error: only then is what is written from it
/// held to parse.
fn parses(language: LanguageId, text: &str) -> bool {
    oracles::syntax_errors(language, text).is_empty()
}

/// The LSP semantic tokens are the highlight tokens the legend keeps, in
/// order: their starts are positions in the text, increase, and each is the
/// start of a highlight token; a token on one line has its length.
fn semantic_tokens(language: LanguageId, text: &str) {
    let encoded = opentide_analysis::semantic_tokens(language, text);
    let highlight = opentide_analysis::highlight(language, text);
    check_semantic_tokens(text, &encoded.data, &highlight.tokens);
}

/// The check of [`semantic_tokens`] on the encoded `data` and the highlight
/// `tokens` of `text`.
fn check_semantic_tokens(text: &str, data: &[u32], tokens: &[HighlightToken]) {
    let mut starts: Vec<Position> = Vec::new();
    let mut lengths: Vec<u32> = Vec::new();
    let (mut line, mut character) = (0u32, 0u32);
    for &[delta_line, delta_start, length, _, _] in data.as_chunks::<5>().0 {
        line = line.saturating_add(delta_line);
        character = if delta_line == 0 {
            character.saturating_add(delta_start)
        } else {
            delta_start
        };
        starts.push(Position { line, character });
        lengths.push(length);
    }
    let points: Vec<Range> = starts
        .iter()
        .map(|&start| Range { start, end: start })
        .collect();
    oracles::ranges_valid(text, &points);
    for (index, pair) in starts.windows(2).enumerate() {
        if let [before, after] = pair {
            assert!(
                (before.line, before.character) < (after.line, after.character),
                "semantic tokens: token {index} starts at {before:?} and the next at {after:?}"
            );
        }
    }
    // The highlight tokens come sorted by start: each start is looked up by
    // bisection (the first token that has it), not by a scan of them all.
    let by_start: Vec<(u32, u32)> = tokens
        .iter()
        .map(|t| (t.range.start.line, t.range.start.character))
        .collect();
    let sorted = by_start.windows(2).all(|pair| pair[0] <= pair[1]);
    for (start, length) in starts.iter().zip(&lengths) {
        let key = (start.line, start.character);
        let token = if sorted {
            // The first token that starts here, as the scan found it.
            let at = by_start.partition_point(|k| *k < key);
            by_start
                .get(at)
                .filter(|k| **k == key)
                .and_then(|_| tokens.get(at))
        } else {
            tokens.iter().find(|t| t.range.start == *start)
        }
        .unwrap_or_else(|| panic!("semantic tokens: a token at {start:?} is no highlight token"));
        if token.range.end.line == start.line {
            let want = token
                .range
                .end
                .character
                .saturating_sub(start.character)
                .max(1);
            assert_eq!(
                *length, want,
                "semantic tokens: the token at {start:?} has length {length}, its range {want}"
            );
        }
    }
    // The highlight tokens the legend keeps tile the text, as the analysis's do.
    let spans: Vec<ByteSpan> = tokens.iter().map(|t| t.span).collect();
    oracles::tokens_tile(text, &spans, Cover::Sparse);
}

/// Names a rename is asked for.
const NAMES: [&str; 3] = ["renamed", "$renamed", "é"];

/// YARA's own requests: `format` (idempotent, and what it writes parses),
/// `rename` (edits that change only the places they name), `references`,
/// `definition` and `folding` (spans in the text).
fn yara(text: &str) {
    let language = LanguageId::Yara;
    if let Some(formatted) = opentide_analysis::format(language, text) {
        // `format` is `None` for a text that does not parse, so an editor never
        // rewrites a broken buffer: a text the analysis refuses is its own class
        // (#2961), and what it wrote is not held to the reparse.
        if parses(language, text) {
            oracles::reparses(language, &formatted);
            oracles::idempotent(
                |t: &String| opentide_analysis::format(language, t).unwrap_or_else(|| t.clone()),
                &formatted,
            );
        } else {
            crate::known::fail(
                "format_of_broken_text",
                &format!("format wrote a text the analysis refuses: {text:?}"),
            );
        }
    }
    if let Some(folds) = opentide_analysis::folding(language, text) {
        oracles::spans_valid(text, &folds);
    }
    let tokens = opentide_analysis::highlight(language, text).tokens;
    for offset in offsets(text, &tokens, 6) {
        if let Some(span) = opentide_analysis::definition(language, text, offset) {
            oracles::spans_valid(text, &[span]);
        }
        for with_definition in [false, true] {
            let spans = opentide_analysis::references(language, text, offset, with_definition);
            oracles::spans_valid(text, &spans);
        }
        let name = NAMES
            .get(offset % NAMES.len())
            .copied()
            .unwrap_or("renamed");
        if let Ok(edits) = opentide_analysis::rename(language, text, offset, name) {
            let edits: Vec<(ByteSpan, &str)> = edits
                .iter()
                .map(|(span, with)| (*span, with.as_str()))
                .collect();
            let after = applied(text, &edits);
            oracles::edits_in_spans(text, &edits, &after);
            if parses(language, text) {
                oracles::reparses(language, &after);
            }
        }
    }
}

/// `edits` applied to `text`, the ones that are out of place left out: the
/// check that is handed the result names the first edit that is.
fn applied(text: &str, edits: &[(ByteSpan, &str)]) -> String {
    let mut out = String::new();
    let mut at = 0usize;
    for (span, with) in edits {
        if span.start < at || span.start > span.end || span.end > text.len() {
            continue;
        }
        out.push_str(text.get(at..span.start).unwrap_or_default());
        out.push_str(with);
        at = span.end;
    }
    out.push_str(text.get(at..).unwrap_or_default());
    out
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use opentide_core::{Position, Range};

    use super::*;

    fn token(start: usize, end: usize) -> HighlightToken {
        let at = |offset: usize| Position {
            line: 0,
            character: u32::try_from(offset).unwrap_or(0),
        };
        HighlightToken {
            span: ByteSpan::new(start, end),
            range: Range {
                start: at(start),
                end: at(end),
            },
            capture: "keyword".to_string(),
            token_type: 0,
        }
    }

    /// A text's own tokens, as the analysis encodes them.
    fn real(text: &str) -> (Vec<u32>, Vec<HighlightToken>) {
        let tokens = opentide_analysis::highlight(LanguageId::Kql, text).tokens;
        let data = opentide_analysis::semantic_tokens(LanguageId::Kql, text).data;
        (data, tokens)
    }

    /// The target asks the analysis for the tokens of the text it is given.
    #[test]
    fn the_check_reads_the_text_it_is_given() {
        let before = opentide_kql::inspect::parse_count();
        semantic_tokens(LanguageId::Kql, "T | take 5");
        assert!(opentide_kql::inspect::parse_count() > before);
    }

    #[test]
    fn the_real_tokens_of_a_text_pass() {
        let text = "T\n| where a == 1\n| take 5";
        let (data, tokens) = real(text);
        assert!(!data.is_empty());
        check_semantic_tokens(text, &data, &tokens);
    }

    #[test]
    #[should_panic(expected = "has length")]
    fn a_token_on_one_line_with_the_wrong_length_is_refused() {
        let text = "T | take 5";
        let (mut data, tokens) = real(text);
        assert_eq!(tokens[0].range.end.line, tokens[0].range.start.line);
        data[2] += 1;
        check_semantic_tokens(text, &data, &tokens);
    }

    /// Only a token on one line is held to a length: for one over lines the
    /// range's end column is on another line.
    #[test]
    fn a_token_over_lines_is_not_held_to_a_length() {
        let text = "T | take 5";
        let (mut data, mut tokens) = real(text);
        data[2] += 7;
        tokens[0].range.end.line += 1;
        check_semantic_tokens(text, &data, &tokens);
    }

    /// The tokens out of order are searched whole, and the first with a start wins.
    #[test]
    fn tokens_out_of_order_are_still_found() {
        let text = "T | take 5";
        let (data, mut tokens) = real(text);
        assert!(tokens.len() > 1);
        // The ranges in reverse order, the spans left: the starts descend, and
        // each is looked up by a scan, not by bisection.
        let mut ranges: Vec<Range> = tokens.iter().map(|t| t.range).collect();
        ranges.reverse();
        for (token, range) in tokens.iter_mut().zip(ranges) {
            token.range = range;
        }
        check_semantic_tokens(text, &data, &tokens);
    }

    #[test]
    #[should_panic(expected = "is no highlight token")]
    fn a_start_that_is_no_token_is_refused() {
        let text = "T | take 5";
        let (data, mut tokens) = real(text);
        tokens.remove(0);
        check_semantic_tokens(text, &data, &tokens);
    }

    /// `applied` keeps an edit that ends exactly at the end of the text, and
    /// leaves out the ones that overlap, run backwards or reach past it.
    #[test]
    fn an_edit_ending_at_the_end_of_the_text_is_applied() {
        assert_eq!(applied("abc", &[(ByteSpan::new(2, 3), "X")]), "abX");
        assert_eq!(applied("abc", &[(ByteSpan::new(0, 3), "X")]), "X");
        assert_eq!(applied("abc", &[(ByteSpan::new(1, 4), "X")]), "abc");
        // An insertion (an empty span) is applied; a span that runs backwards is not.
        assert_eq!(
            applied("abc", &[(ByteSpan { start: 1, end: 1 }, "X")]),
            "aXbc"
        );
        assert_eq!(
            applied("abc", &[(ByteSpan { start: 2, end: 1 }, "X")]),
            "abc"
        );
        assert_eq!(
            applied(
                "abc",
                &[(ByteSpan::new(1, 2), "X"), (ByteSpan::new(0, 1), "Y")]
            ),
            "aXc"
        );
    }

    /// A token that spans lines is not held to a length on its first line: the
    /// check is for tokens on one line only.
    #[test]
    fn a_token_over_several_lines_is_not_held_to_a_length() {
        let text = "T\n/* a\nb */\n| take 1";
        let found = opentide_analysis::highlight(LanguageId::Kql, text)
            .tokens
            .iter()
            .any(|t| t.range.end.line != t.range.start.line);
        let text = if found { text } else { "print \"a\nb\"" };
        let found = opentide_analysis::highlight(LanguageId::Kql, text)
            .tokens
            .iter()
            .any(|t| t.range.end.line != t.range.start.line);
        assert!(found, "a text with a token over several lines");
        semantic_tokens(LanguageId::Kql, text);
    }

    /// The four offsets the targets asked before the others were drawn come
    /// first and stay: the ends and the third and the half of the text.
    #[test]
    fn the_first_four_offsets_are_the_ends_the_third_and_the_half() {
        let text = "x".repeat(30);
        assert_eq!(offsets(&text, &[], 4), [0, 30, 10, 15]);
        assert_eq!(offsets(&text, &[], 2), [0, 30]);
        assert_eq!(offsets(&text, &[], 0), [] as [usize; 0]);
    }

    /// Just before and after a character of four bytes, and either side of the
    /// `\r` of a CRLF pair, are asked, each: the places a column is miscounted.
    #[test]
    fn the_edges_of_a_wide_character_and_of_a_crlf_are_asked() {
        // a(0) 😀(1..5) b(5) \r(6) \n(7) c(8)
        let text = "a😀b\r\nc";
        let found = offsets(text, &[], 8);
        assert_eq!(found.len(), 8);
        let found: BTreeSet<usize> = found.into_iter().collect();
        // The ends, the third and the half (0, 9, 3 and 4: inside the wide character,
        // so both are its start, 1), and its two edges and the two of the CRLF.
        assert_eq!(found, BTreeSet::from([0, 1, 5, 6, 7, 9]));
        // The same text, the same offsets.
        assert_eq!(offsets(text, &[], 12), offsets(text, &[], 12));
    }

    /// Offsets are drawn from the edges of the tokens, and from the whole text:
    /// in a long run each edge and a place that is none are asked.
    #[test]
    fn offsets_are_drawn_from_the_edges_of_the_tokens_and_the_text() {
        let text = "a".repeat(1000);
        let tokens = [token(10, 20), token(500, 510), token(700, 703)];
        let found: BTreeSet<usize> = offsets(&text, &tokens, 400).into_iter().collect();
        for edge in [10, 20, 500, 510, 700, 703] {
            assert!(found.contains(&edge), "the edge {edge} is never asked");
        }
        let known: BTreeSet<usize> = [0, 1000, 333, 500, 10, 20, 510, 700, 703].into();
        assert!(
            found.difference(&known).count() > 5,
            "a text with tokens is asked at places that are no edge: {found:?}"
        );
        // With no token there is no edge: the places are all drawn from the text.
        let bare: BTreeSet<usize> = offsets(&text, &[], 400).into_iter().collect();
        assert!(bare.len() > 100, "{}", bare.len());
        assert!(bare.iter().all(|&at| at <= 1000));
    }

    /// An offset is on a character boundary, however the text is cut.
    #[test]
    fn an_offset_is_on_a_character_boundary() {
        let text = "é😀é\r\n😀".repeat(40);
        for at in offsets(&text, &[], 64) {
            assert!(text.is_char_boundary(at), "{at}");
        }
    }
    /// The offsets a saved input asks are fixed: pinned for a text with tokens
    /// and for one with wide characters, a CRLF and none of either's tokens.
    #[test]
    fn the_offsets_of_a_text_are_pinned() {
        let text = "a".repeat(1000);
        let tokens = [token(10, 20), token(500, 510), token(700, 703)];
        assert_eq!(
            offsets(&text, &tokens, 12),
            [0, 1000, 333, 500, 700, 10, 20, 892, 213, 703, 589, 700]
        );
        assert_eq!(
            offsets("a\nb\nc\n", &[], 12),
            [0, 6, 2, 3, 3, 5, 1, 4, 0, 0, 6, 4]
        );
        assert_eq!(
            offsets("a😀b\r\nc é\r\n😀", &[], 12),
            [0, 18, 6, 9, 13, 18, 7, 6, 13, 10, 10, 13]
        );
    }
}

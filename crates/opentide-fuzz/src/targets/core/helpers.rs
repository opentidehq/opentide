//! The small functions of `opentide-core` the engines lean on, each held to a
//! reference: `word_start`, `strip_bom_at`, `nonempty_range`,
//! `end_on_last_line`, `CharLines` and the masking functions, and `shell_word`
//! against a POSIX unquoter.

use arbitrary::{Result, Unstructured};
use opentide_core::mask::{mask_identifiers, mask_secrets};
use opentide_core::text::{shell_line, shell_word};
use opentide_core::{
    CharLines, end_on_last_line, nonempty_range, strip_bom, strip_bom_at, word_start,
};

use crate::input::text;

pub fn run(u: &mut Unstructured<'_>) -> Result<()> {
    match u.arbitrary::<u8>()? % 6 {
        0 => words(u),
        1 => ranges(u),
        2 => lines(u),
        3 => secrets(u),
        4 => identifiers(u),
        _ => shell(u),
    }
}

/// A text made of what these functions tell apart.
fn piece(u: &mut Unstructured<'_>, max: usize) -> Result<String> {
    let mut out = String::new();
    for _ in 0..u.int_in_range(0..=max)? {
        out.push_str(match u.int_in_range(0..=9)? {
            0 => "a",
            1 => "b1",
            2 => "é",
            3 => "😀",
            4 => " ",
            5 => "\n",
            6 => "-",
            7 => "_",
            8 => "\u{feff}",
            _ => "*",
        });
    }
    Ok(out)
}

/// What a word is made of, three ways: letters and digits, ASCII ones and
/// `_`, anything but blanks.
fn predicates() -> [fn(char) -> bool; 3] {
    [
        char::is_alphanumeric,
        |c| c.is_ascii_alphanumeric() || c == '_',
        |c| !c.is_whitespace(),
    ]
}

/// The offset a BOM strip moves: the far end, or a small one.
fn bom_offset(u: &mut Unstructured<'_>) -> Result<usize> {
    Ok(match u.int_in_range(0..=2)? {
        0 => usize::MAX,
        _ => usize::from(u.arbitrary::<u8>()?),
    })
}

fn words(u: &mut Unstructured<'_>) -> Result<()> {
    let text = piece(u, 16)?;
    let keep = predicates()[usize::from(u.int_in_range(0..=2u8)?)];
    let start = word_start(&text, keep);
    assert!(text.is_char_boundary(start), "{start} in {text:?}");
    assert!(text[start..].chars().all(keep), "{start} in {text:?}");
    assert!(
        text[..start].chars().next_back().is_none_or(|c| !keep(c)),
        "{start} in {text:?}: the run goes on to the left"
    );

    // The mark of a mark: a BOM is not a column.
    let offset = bom_offset(u)?;
    let (stripped, moved) = strip_bom_at(&text, offset);
    assert_eq!(stripped, strip_bom(&text));
    let shift = if text.starts_with('\u{feff}') { 3 } else { 0 };
    assert_eq!(stripped, &text[shift..]);
    assert_eq!(moved, offset.saturating_sub(shift));
    Ok(())
}

/// A coordinate: small, at the edge, or anywhere.
fn coordinate(u: &mut Unstructured<'_>) -> Result<usize> {
    Ok(match u.int_in_range(0..=3)? {
        0 => usize::MAX - usize::from(u.int_in_range(0..=2u8)?),
        1 => usize::from(u.int_in_range(0..=3u8)?),
        2 => usize::from(u.arbitrary::<u8>()?),
        _ => u.arbitrary::<usize>()?,
    })
}

/// Whether `(line, column)` comes after `(start_line, start_column)`.
fn after(line: usize, column: usize, start_line: usize, start_column: usize) -> bool {
    (line, column) > (start_line, start_column)
}

fn ranges(u: &mut Unstructured<'_>) -> Result<()> {
    let [line, column, end_line, end_column] = [
        coordinate(u)?,
        coordinate(u)?,
        coordinate(u)?,
        coordinate(u)?,
    ];
    // A range that marks at least one character.
    check_nonempty(
        (line, column, end_line, end_column),
        nonempty_range(line, column, end_line, end_column),
    );

    // The end of a span on the line of its last character.
    let last_length = if u.arbitrary::<bool>()? {
        Some(coordinate(u)?)
    } else {
        None
    };
    check_last_line(
        (line, column, end_line, end_column),
        last_length,
        end_on_last_line(line, column, end_line, end_column, last_length),
    );
    Ok(())
}

/// What holds of `nonempty_range` of `(line, column, end_line, end_column)`:
/// it starts where the range does, ends where the range does when that is
/// after the start and one column on otherwise, and is after its start.
fn check_nonempty(
    (line, column, end_line, end_column): (usize, usize, usize, usize),
    (l, c, el, ec): (usize, usize, usize, usize),
) {
    assert_eq!((l, c), (line, column));
    if after(end_line, end_column, line, column) {
        assert_eq!((el, ec), (end_line, end_column));
    } else {
        assert_eq!((el, ec), (line, column.saturating_add(1)));
    }
    if column < usize::MAX {
        assert!(after(el, ec, line, column));
    }
}

/// What holds of `end_on_last_line` of the same span and `last_length`: its
/// line is not past the span's, it is the span's end unless that is column 1
/// of a later line, and it is after the start.
fn check_last_line(
    (line, column, end_line, end_column): (usize, usize, usize, usize),
    last_length: Option<usize>,
    (rl, rc): (usize, usize),
) {
    assert!(
        rl <= end_line,
        "{line} {column} {end_line} {end_column} {last_length:?}"
    );
    if end_column != 1 || end_line <= line {
        assert_eq!((rl, rc), (end_line, end_column));
    }
    if after(end_line, end_column, line, column) && column < usize::MAX {
        assert!(
            after(rl, rc, line, column),
            "{line} {column} {end_line} {end_column} {last_length:?}: {rl} {rc}"
        );
    }
}

/// How many line numbers are asked of a table of `starts` lines: each, and
/// two past the last.
fn lines_asked(starts: usize) -> usize {
    starts + 2
}

/// The offsets asked of a text: each up to two past its end, the asked one
/// and the far end.
fn offsets_asked(source: &str, asked: usize) -> Vec<usize> {
    (0..=source.len() + 2).chain([asked, usize::MAX]).collect()
}

/// `CharLines`, held to a pass over the characters.
fn lines(u: &mut Unstructured<'_>) -> Result<()> {
    let source = piece(u, 24)?;
    let table = CharLines::new(&source);
    let starts: Vec<usize> = std::iter::once(0)
        .chain(source.match_indices('\n').map(|(at, _)| at + 1))
        .collect();
    for line in 0..lines_asked(starts.len()) {
        let expected = starts.get(line).copied().unwrap_or(0);
        assert_eq!(
            table.line_start_byte(line),
            expected,
            "line {line} of {source:?}"
        );
    }
    let asked = usize::from(u.arbitrary::<u8>()?);
    for offset in offsets_asked(&source, asked) {
        let (index, line, column) = table.mark(&source, offset);
        let end = source.floor_char_boundary(offset.min(source.len()));
        let before = &source[..end];
        assert_eq!(
            index,
            before.chars().count(),
            "offset {offset} of {source:?}"
        );
        // The line and column are the ones the editor reads: lines end at
        // `\n`, `\r\n` or a lone `\r`, and the offset between a `\r` and its
        // `\n` reads as the start of the break.
        let mut clamped = end;
        if before.ends_with('\r') && source[end..].starts_with('\n') {
            clamped -= 1;
        }
        let ranges = crate::oracles::lsp_line_ranges(&source[..clamped]);
        assert_eq!(line, ranges.len() - 1, "offset {offset} of {source:?}");
        let (start, last) = ranges.last().copied().unwrap_or_default();
        let line_chars = source[start..last].chars().count();
        assert_eq!(column, line_chars, "offset {offset} of {source:?}");
    }
    Ok(())
}

/// Secrets, and what masking them says.
fn secrets(u: &mut Unstructured<'_>) -> Result<()> {
    let body = piece(u, 20)?;
    let mut secrets: Vec<String> = Vec::new();
    for _ in 0..u.int_in_range(0..=3)? {
        secrets.push(piece(u, 4)?);
    }
    let mask = ["***", "*", "", "é", "<x>"][usize::from(u.int_in_range(0..=4u8)?)];
    let refs: Vec<&str> = secrets.iter().map(String::as_str).collect();
    let out = mask_secrets(&body, &refs, mask);

    check_secrets(&body, &refs, mask, &out);
    assert_eq!(mask_secrets(&body, &[], mask), body);
    Ok(())
}

/// What holds of `out`, `body` with `refs` masked by `mask`.
fn check_secrets(body: &str, refs: &[&str], mask: &str, out: &str) {
    // A secret longer than the mask cannot be formed again from what is left:
    // none of them is in the output (an empty secret is none). The exception
    // is a secret made of the mask's own bytes (`**` under the mask `*`): the
    // masks written next to one another spell it, so no text can hide it.
    // `mask_secrets` promises nothing then (`scrub`'s `made_of_mask`, proved in
    // `opentide_core::mask`), so this check asks nothing of it either (#2997).
    let live: Vec<&&str> = refs.iter().filter(|s| !s.is_empty()).collect();
    let spelled_by_mask = |secret: &str| secret.bytes().all(|b| mask.as_bytes().contains(&b));
    if refs.iter().all(|s| s.len() > mask.len()) && !live.iter().any(|s| spelled_by_mask(s)) {
        for secret in &live {
            assert!(
                !out.contains(**secret),
                "{secret:?} is in {out:?} (from {body:?}, masked by {mask:?}, {refs:?})"
            );
        }
    }
    // Nothing to mask, nothing changed.
    if live.iter().all(|secret| !body.contains(**secret)) {
        assert_eq!(out, body, "{refs:?}");
    }
}

/// Whether `c` is a character a word is made of.
fn word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '-'
}

/// `mask_identifiers`, read by hand: each identifier found on its own, where
/// no word character comes before it and none after it; what two that overlap
/// cover is replaced as one.
fn masked_by_hand(text: &str, identifiers: &[&str], mask: &str) -> String {
    let mut found: Vec<(usize, usize)> = Vec::new();
    for id in identifiers.iter().filter(|id| !id.is_empty()) {
        for (at, _) in text.char_indices() {
            let end = at + id.len();
            if text[at..].starts_with(id)
                && !text[..at].chars().next_back().is_some_and(word_char)
                && !text[end..].chars().next().is_some_and(word_char)
            {
                found.push((at, end));
            }
        }
    }
    found.sort_unstable();
    let mut out = String::new();
    let mut done = 0;
    let mut runs = found.into_iter().peekable();
    while let Some((start, mut end)) = runs.next() {
        while let Some((_, further)) = runs.next_if(|(next, _)| *next < end) {
            end = end.max(further);
        }
        out.push_str(&text[done..start]);
        out.push_str(mask);
        done = end;
    }
    out.push_str(&text[done..]);
    out
}

/// Up to three identifiers, none empty.
fn drawn_identifiers(u: &mut Unstructured<'_>) -> Result<Vec<String>> {
    let mut ids: Vec<String> = Vec::new();
    for _ in 0..u.int_in_range(0..=3)? {
        let id = piece(u, 3)?;
        if !id.is_empty() {
            ids.push(id);
        }
    }
    Ok(ids)
}

fn identifiers(u: &mut Unstructured<'_>) -> Result<()> {
    let body = piece(u, 20)?;
    let ids = drawn_identifiers(u)?;
    let mask = ["***", "*", "", "é"][usize::from(u.int_in_range(0..=3u8)?)];
    let refs: Vec<&str> = ids.iter().map(String::as_str).collect();
    assert_eq!(
        mask_identifiers(&body, &refs, mask),
        masked_by_hand(&body, &refs, mask),
        "{refs:?} in {body:?} by {mask:?}"
    );
    Ok(())
}

/// A POSIX shell's reading of a line into words: whitespace separates,
/// single quotes keep everything, double quotes keep everything but `\` before
/// `"`, `\`, `$`, backtick or a newline, and `\` outside quotes keeps the next
/// character. `None` for a line with an open quote.
fn unquote(line: &str) -> Option<Vec<String>> {
    let mut words = Vec::new();
    let mut word: Option<String> = None;
    let mut chars = line.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            c if c.is_whitespace() => words.extend(word.take()),
            '\'' => {
                let current = word.get_or_insert_with(String::new);
                loop {
                    match chars.next()? {
                        '\'' => break,
                        c => current.push(c),
                    }
                }
            }
            '"' => {
                let current = word.get_or_insert_with(String::new);
                loop {
                    match chars.next()? {
                        '"' => break,
                        '\\' => match chars.next()? {
                            c @ ('"' | '\\' | '$' | '`') => current.push(c),
                            '\n' => {}
                            c => {
                                current.push('\\');
                                current.push(c);
                            }
                        },
                        c => current.push(c),
                    }
                }
            }
            '\\' => match chars.next()? {
                '\n' => {}
                c => word.get_or_insert_with(String::new).push(c),
            },
            c => word.get_or_insert_with(String::new).push(c),
        }
    }
    words.extend(word);
    Some(words)
}

/// One to four words to quote: the empty word, one with every quote and
/// substitution in it, one with blanks, a made-up piece, or the input's text.
fn shell_words(u: &mut Unstructured<'_>) -> Result<Vec<String>> {
    let mut words: Vec<String> = Vec::new();
    for _ in 0..u.int_in_range(1..=4)? {
        words.push(shell_word_for(u.int_in_range(0..=5)?, u)?);
    }
    Ok(words)
}

/// The word a draw picks.
fn shell_word_for(choice: u32, u: &mut Unstructured<'_>) -> Result<String> {
    Ok(match choice {
        0 => String::new(),
        1 => "it's \"quoted\" $HOME `x` \\ end".to_owned(),
        2 => " lead\ttab\nline ".to_owned(),
        3 => piece(u, 6)?,
        _ => text(u).chars().filter(|c| *c != '\0').take(24).collect(),
    })
}

fn shell(u: &mut Unstructured<'_>) -> Result<()> {
    let words = shell_words(u)?;
    for word in &words {
        assert_eq!(
            unquote(&shell_word(word)),
            Some(vec![word.clone()]),
            "{word:?} quoted as {}",
            shell_word(word)
        );
    }
    let line = shell_line(words.iter().map(String::as_str));
    assert_eq!(unquote(&line), Some(words.clone()), "{words:?} as {line}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Bytes a seed draws from.
    fn bytes_of(seed: u32) -> Vec<u8> {
        let mut state = seed.wrapping_mul(2_654_435_761).wrapping_add(12345);
        (0..300)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 17;
                state ^= state << 5;
                state.to_le_bytes()[1]
            })
            .collect()
    }

    type Facet = fn(&mut Unstructured<'_>) -> Result<()>;

    fn left_by(run: Facet, bytes: &[u8]) -> (bool, usize) {
        let mut u = Unstructured::new(bytes);
        let outcome = run(&mut u).is_ok();
        (outcome, u.len())
    }

    #[test]
    fn the_first_byte_picks_the_facet_by_its_remainder_by_six() {
        let facets: [Facet; 6] = [words, ranges, lines, secrets, identifiers, shell];
        for seed in 0..12 {
            let tail = bytes_of(seed);
            for (index, facet) in facets.iter().enumerate() {
                for lap in [0_u8, 6, 12, 240] {
                    let mut bytes = vec![index as u8 + lap];
                    bytes.extend_from_slice(&tail);
                    assert_eq!(
                        left_by(run, &bytes),
                        left_by(*facet, &tail),
                        "byte {} of seed {seed}: facet {index}",
                        bytes[0]
                    );
                }
            }
        }
    }

    #[test]
    fn a_made_up_text_is_made_of_every_piece_that_the_functions_tell_apart() {
        let mut seen = std::collections::BTreeSet::new();
        for seed in 0..300 {
            let bytes = bytes_of(seed);
            let text = piece(&mut Unstructured::new(&bytes), 16).expect("a piece");
            assert!(text.chars().count() <= 16 * 2, "{text:?}");
            for fragment in ["a", "b1", "é", "😀", " ", "\n", "-", "_", "\u{feff}", "*"] {
                if text.contains(fragment) {
                    seen.insert(fragment);
                }
            }
        }
        assert_eq!(seen.len(), 10, "{seen:?}");
        let empty = piece(&mut Unstructured::new(&[]), 16).expect("a piece");
        assert_eq!(empty, "");
    }

    #[test]
    fn the_words_to_quote_include_the_empty_word_and_every_kind_of_hard_one() {
        let mut empty = false;
        let mut quoted = false;
        let mut blanks = false;
        let mut counts = std::collections::BTreeSet::new();
        for seed in 0..400 {
            let bytes = bytes_of(seed);
            let drawn = shell_words(&mut Unstructured::new(&bytes)).expect("words");
            counts.insert(drawn.len());
            empty |= drawn.iter().any(String::is_empty);
            quoted |= drawn
                .iter()
                .any(|w| w == "it's \"quoted\" $HOME `x` \\ end");
            blanks |= drawn.iter().any(|w| w == " lead\ttab\nline ");
        }
        assert!(empty && quoted && blanks, "{empty} {quoted} {blanks}");
        assert_eq!(counts.into_iter().collect::<Vec<_>>(), [1, 2, 3, 4]);
    }

    #[test]
    fn a_shell_reading_of_a_line_is_the_posix_one() {
        assert_eq!(
            unquote("a  'b c' \"d\\\"e\" f\\ g"),
            Some(vec![
                "a".to_owned(),
                "b c".to_owned(),
                "d\"e".to_owned(),
                "f g".to_owned(),
            ])
        );
        assert_eq!(unquote("''"), Some(vec![String::new()]));
        assert_eq!(unquote("'open"), None);
        assert_eq!(unquote("\"open"), None);
        assert_eq!(unquote("a\\"), None);
    }

    #[test]
    fn a_word_is_made_of_letters_of_ascii_and_an_underscore_or_of_anything_but_blanks() {
        let [letters, ascii, visible] = predicates();
        for (c, expected) in [
            ('a', [true, true, true]),
            ('Z', [true, true, true]),
            ('7', [true, true, true]),
            ('é', [true, false, true]),
            ('_', [false, true, true]),
            ('-', [false, false, true]),
            ('*', [false, false, true]),
            (' ', [false, false, false]),
            ('\n', [false, false, false]),
        ] {
            assert_eq!([letters(c), ascii(c), visible(c)], expected, "{c:?}");
        }
    }

    #[test]
    fn the_words_facet_reads_its_draws() {
        let mut bytes = bytes_of(4);
        let before = bytes.len();
        let mut u = Unstructured::new(&bytes);
        assert!(words(&mut u).is_ok());
        assert!(u.len() < before);
        bytes.clear();
    }

    #[test]
    fn a_bom_strip_asks_about_the_far_end_and_a_small_offset() {
        let (mut far, mut small) = (false, false);
        for seed in 0..100 {
            let bytes = bytes_of(seed);
            let offset = bom_offset(&mut Unstructured::new(&bytes)).expect("an offset");
            far |= offset == usize::MAX;
            small |= offset < 256;
            assert!(offset == usize::MAX || offset < 256, "{offset}");
        }
        assert!(far && small, "{far} {small}");
    }

    #[test]
    fn a_coordinate_is_at_the_edge_small_a_byte_or_anything() {
        let (mut edge, mut tiny, mut byte, mut wide) = (false, false, false, false);
        let mut zero_one = std::collections::BTreeSet::new();
        for seed in 0..600 {
            let bytes = bytes_of(seed);
            let c = coordinate(&mut Unstructured::new(&bytes)).expect("a coordinate");
            edge |= c >= usize::MAX - 2;
            tiny |= c < 4;
            byte |= (4..256).contains(&c);
            wide |= (256..usize::MAX - 2).contains(&c);
            zero_one.insert(c.min(5));
        }
        assert!(edge && tiny && byte && wide, "{edge} {tiny} {byte} {wide}");
        assert!(zero_one.len() >= 4, "{zero_one:?}");
    }

    /// Every facet's checks hold on a spread of inputs: an oracle whose
    /// arithmetic is changed disagrees with the product on some of them.
    #[test]
    fn the_checks_hold_over_a_spread_of_inputs() {
        for seed in 0..1200 {
            for first in 0_u8..6 {
                let mut bytes = vec![first];
                bytes.extend(bytes_of(seed));
                assert!(run(&mut Unstructured::new(&bytes)).is_ok());
            }
        }
    }

    #[test]
    fn a_position_is_after_another_only_when_it_comes_later() {
        assert!(!after(1, 1, 1, 1));
        assert!(after(1, 2, 1, 1));
        assert!(!after(1, 0, 1, 1));
        assert!(after(2, 0, 1, 5));
        assert!(!after(0, 9, 1, 0));
    }

    fn fails(check: impl FnOnce() + std::panic::UnwindSafe) -> bool {
        std::panic::catch_unwind(check).is_err()
    }

    #[test]
    fn a_nonempty_range_is_held_to_its_start_its_end_and_to_marking_a_character() {
        check_nonempty((1, 2, 3, 4), (1, 2, 3, 4));
        check_nonempty((1, 2, 1, 2), (1, 2, 1, 3));
        check_nonempty((1, usize::MAX, 0, 0), (1, usize::MAX, 1, usize::MAX));
        assert!(
            fails(|| check_nonempty((1, 2, 3, 4), (1, 3, 3, 4))),
            "a start"
        );
        assert!(
            fails(|| check_nonempty((1, 2, 3, 4), (1, 2, 3, 5))),
            "an end past"
        );
        assert!(
            fails(|| check_nonempty((1, 2, 1, 2), (1, 2, 1, 2))),
            "an empty one"
        );
        assert!(
            fails(|| check_nonempty((1, 2, 0, 0), (1, 2, 1, 4))),
            "a wrong end"
        );
    }

    #[test]
    fn an_end_on_the_last_line_is_held_to_staying_on_the_span_and_after_its_start() {
        check_last_line((1, 2, 3, 4), None, (3, 4));
        check_last_line((1, 2, 3, 1), Some(5), (2, 5));
        // At the last column there is no after: nothing is asked of it.
        check_last_line((2, usize::MAX, 3, 1), Some(5), (2, 5));
        assert!(
            fails(|| check_last_line((1, 2, 3, 4), None, (4, 4))),
            "past the end line"
        );
        assert!(
            fails(|| check_last_line((1, 2, 3, 4), None, (3, 5))),
            "moved"
        );
        assert!(
            fails(|| check_last_line((1, 2, 3, 1), Some(5), (1, 0))),
            "before the start"
        );
        assert!(
            fails(|| check_last_line((1, 2, 1, 1), None, (1, 2))),
            "a column-1 end on the start line moved"
        );
    }

    #[test]
    fn the_ranges_facet_reads_its_draws() {
        let bytes = bytes_of(8);
        let mut u = Unstructured::new(&bytes);
        assert!(ranges(&mut u).is_ok());
        assert!(u.len() < bytes.len());
    }

    #[test]
    fn the_line_table_is_asked_each_line_and_two_past_and_each_offset_and_two_past() {
        assert_eq!(lines_asked(1), 3);
        assert_eq!(lines_asked(4), 6);
        assert_eq!(offsets_asked("ab", 9), [0, 1, 2, 3, 4, 9, usize::MAX]);
        assert_eq!(offsets_asked("", 0), [0, 1, 2, 0, usize::MAX]);
    }

    #[test]
    fn a_masked_text_is_held_to_hiding_every_secret_a_mask_can_hide() {
        let held = |body: &'static str,
                    refs: &'static [&'static str],
                    mask: &'static str,
                    out: &'static str| {
            !fails(move || check_secrets(body, refs, mask, out))
        };
        assert!(held("a secret x", &["secret"], "***", "a *** x"));
        assert!(
            !held("a secret x", &["secret"], "***", "a secret x"),
            "a secret left"
        );
        // As long as the mask it can be formed again: nothing is asked.
        assert!(held("xabx", &["ab"], "**", "xabx"));
        assert!(!held("xabx", &["ab"], "*", "xabx"));
        // Made of the mask's own bytes: nothing is asked.
        assert!(held("x**x", &["**"], "*", "x**x"));
        // Nothing to mask, nothing changed.
        assert!(!held("abc", &["zzz"], "*", "changed"));
        assert!(held("abc", &["zzz"], "*", "abc"));
    }

    #[test]
    fn the_identifiers_drawn_are_never_empty_and_often_several() {
        let mut several = false;
        for seed in 0..300 {
            let bytes = bytes_of(seed);
            let ids = drawn_identifiers(&mut Unstructured::new(&bytes)).expect("identifiers");
            assert!(ids.iter().all(|id| !id.is_empty()), "{ids:?}");
            assert!(ids.len() <= 3);
            several |= ids.len() >= 2;
        }
        assert!(several);
    }

    #[test]
    fn a_word_to_quote_is_empty_hard_with_blanks_made_up_or_the_inputs_text() {
        let own = [b'q', b'r', b's', 3, 4, 5, 6, 7];
        let pick = |choice| shell_word_for(choice, &mut Unstructured::new(&own)).expect("a word");
        assert_eq!(pick(0), "");
        assert_eq!(pick(1), "it's \"quoted\" $HOME `x` \\ end");
        assert_eq!(pick(2), " lead\ttab\nline ");
        assert_ne!(pick(3), pick(4));
        assert!(!pick(4).is_empty());
    }

    #[test]
    fn each_remaining_facet_reads_its_draws() {
        for first in [2_u8, 3, 4, 5] {
            let mut bytes = vec![first];
            bytes.extend(bytes_of(u32::from(first) + 20));
            let mut u = Unstructured::new(&bytes);
            assert!(run(&mut u).is_ok());
            assert!(u.len() < bytes.len() - 1, "facet {first} read nothing");
        }
    }
}

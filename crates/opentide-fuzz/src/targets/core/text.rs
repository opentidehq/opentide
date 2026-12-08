//! `text` and `text_bound`: hex, line endings, templates, de-duplication,
//! shell words and the length bound.

use std::borrow::Cow;

use arbitrary::{Result, Unstructured};
use opentide_core::text::{
    fill, hex, newline_of, sha256_hex, shell_line, shell_word, unique, universal_newlines,
    with_newlines_of,
};
use opentide_core::text_bound::{self, TEXT_LIMIT};

pub fn run(u: &mut Unstructured<'_>) -> Result<()> {
    match u.arbitrary::<u8>()? % 6 {
        0 => hex_digits(u),
        1 => line_endings(u),
        2 => templates(u),
        3 => uniqueness(u),
        4 => shell(u),
        _ => bound(u),
    }
}

fn hex_digits(u: &mut Unstructured<'_>) -> Result<()> {
    let bytes: Vec<u8> = u.arbitrary()?;
    let digits = hex(&bytes);
    assert_eq!(digits.len(), 2 * bytes.len(), "{bytes:?}");
    assert!(
        digits
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
        "{digits}"
    );
    let back: Vec<u8> = (0..digits.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&digits[at..at + 2], 16).expect("two hex digits"))
        .collect();
    assert_eq!(back, bytes);
    let digest = sha256_hex(&bytes);
    assert_eq!(digest.len(), 64, "{digest}");
    assert!(
        digest
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    );
    assert_eq!(digest, sha256_hex(&bytes), "a digest of the same bytes");
    Ok(())
}

/// A text made of what line endings tell apart: up to 24 of `\r\n`, `\r`,
/// `\n`, a letter, an accented letter, an emoji and a blank.
fn line_piece(u: &mut Unstructured<'_>) -> Result<String> {
    let mut out = String::new();
    for _ in 0..u.int_in_range(0..=24)? {
        out.push_str(line_fragment(u.int_in_range(0..=6)?));
    }
    Ok(out)
}

/// The fragment a draw picks.
fn line_fragment(choice: u32) -> &'static str {
    match choice {
        0 => "\r\n",
        1 => "\r",
        2 => "\n",
        3 => "a",
        4 => "é",
        5 => "😀",
        _ => " ",
    }
}

/// The text `written` and `original` give: lines of `written` in
/// `original`'s ending. The line breaks of a text are `\r\n`, a lone `\r`
/// and `\n`.
fn line_endings(u: &mut Unstructured<'_>) -> Result<()> {
    // Text made of what matters, so that breaks are common.
    let piece = line_piece;
    let written = piece(u)?;
    let original = piece(u)?;
    let ending = newline_of(&original);
    assert_eq!(
        ending,
        if original.contains("\r\n") {
            "\r\n"
        } else {
            "\n"
        },
        "{original:?}"
    );

    let read = universal_newlines(&written);
    let by_hand = written.replace("\r\n", "\n").replace('\r', "\n");
    assert_eq!(read, by_hand, "{written:?}");
    assert!(!read.contains('\r'));
    assert_eq!(
        matches!(read, Cow::Borrowed(_)),
        !written.contains('\r'),
        "borrowed only when there is nothing to change: {written:?}"
    );

    let out = with_newlines_of(written.clone(), &original);
    assert_eq!(
        universal_newlines(&out),
        read,
        "the lines are the same: {written:?} in {original:?} is {out:?}"
    );
    if ending == "\n" {
        assert!(!out.contains('\r'), "{written:?} in {original:?}: {out:?}");
    } else {
        let bytes = out.as_bytes();
        for (at, &b) in bytes.iter().enumerate() {
            assert!(
                b != b'\n' || (at > 0 && bytes[at - 1] == b'\r'),
                "a bare \\n: {written:?} in {original:?}: {out:?}"
            );
            assert!(
                b != b'\r' || bytes.get(at + 1) == Some(&b'\n'),
                "a bare \\r: {written:?} in {original:?}: {out:?}"
            );
        }
    }
    // Written again in the same ending it is what it was.
    assert_eq!(with_newlines_of(out.clone(), &original), out);
    Ok(())
}

/// A name or a value for a template: braces, text and the empty string.
fn word(u: &mut Unstructured<'_>) -> Result<String> {
    let mut out = String::new();
    for _ in 0..u.int_in_range(0..=4)? {
        out.push_str(word_fragment(u.int_in_range(0..=5)?));
    }
    Ok(out)
}

/// The fragment a draw picks: braces, a name in braces, text, or nothing.
fn word_fragment(choice: u32) -> &'static str {
    match choice {
        0 => "{",
        1 => "}",
        2 => "a",
        3 => "bé",
        4 => "{a}",
        _ => "",
    }
}

/// `fill`: each `{name}` up to the first `}` is its value, written as it is
/// and never read again, and a placeholder no value names is kept. The
/// reference here reads the text a character at a time.
fn templates(u: &mut Unstructured<'_>) -> Result<()> {
    let mut values: Vec<(String, String)> = Vec::new();
    for _ in 0..u.int_in_range(0..=3)? {
        values.push((word(u)?, word(u)?));
    }
    let template = {
        let mut out = String::new();
        for _ in 0..u.int_in_range(0..=8)? {
            out.push_str(&word(u)?);
        }
        out
    };
    let pairs: Vec<(&str, &str)> = values
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();
    let filled = fill(&template, &pairs);

    let mut expected = String::new();
    let mut rest = template.as_str();
    while let Some(open) = rest.find('{') {
        expected.push_str(&rest[..open]);
        let after = &rest[open + 1..];
        let Some(close) = after.find('}') else {
            expected.push_str(&rest[open..]);
            rest = "";
            break;
        };
        let name = &after[..close];
        match pairs.iter().find(|(key, _)| *key == name) {
            Some((_, value)) => expected.push_str(value),
            None => {
                expected.push('{');
                expected.push_str(name);
                expected.push('}');
            }
        }
        rest = &after[close + 1..];
    }
    expected.push_str(rest);
    assert_eq!(filled, expected, "{template:?} with {pairs:?}");
    assert_eq!(fill(&template, &[]), template, "no value fills nothing");
    Ok(())
}

/// An item to de-duplicate: the same letter composed, decomposed and in
/// capitals, the empty string, or the input's own.
fn item_for(choice: u32, u: &mut Unstructured<'_>) -> Result<String> {
    Ok(match choice {
        0 => "é".into(),
        1 => "e\u{301}".into(),
        2 => "É".into(),
        3 => String::new(),
        _ => u.arbitrary::<String>()?,
    })
}

fn uniqueness(u: &mut Unstructured<'_>) -> Result<()> {
    let mut items: Vec<String> = Vec::new();
    for _ in 0..u.int_in_range(0..=12)? {
        items.push(item_for(u.int_in_range(0..=5)?, u)?);
    }
    let kept = unique(items.iter().cloned());
    let mut expected: Vec<String> = Vec::new();
    for item in &items {
        if !expected.contains(item) {
            expected.push(item.clone());
        }
    }
    assert_eq!(kept, expected, "each once, in the order each first came");
    assert_eq!(unique(kept.iter().cloned()), kept, "twice is once");
    Ok(())
}

/// A word to quote: a safe one, the empty one, one with a NUL, or the input's.
fn shell_word_for(choice: u32, u: &mut Unstructured<'_>) -> Result<String> {
    Ok(match choice {
        0 => "plain-word_1.txt".into(),
        1 => String::new(),
        2 => "a\0b".into(),
        _ => u.arbitrary::<String>()?,
    })
}

/// Whether a word needs no quoting: letters, digits and `-_./`.
fn is_safe(word: &str) -> bool {
    !word.is_empty()
        && word
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'/'))
}

fn shell(u: &mut Unstructured<'_>) -> Result<()> {
    let mut words: Vec<String> = Vec::new();
    for _ in 0..u.int_in_range(0..=4)? {
        words.push(shell_word_for(u.int_in_range(0..=4)?, u)?);
    }
    for word in &words {
        let quoted = shell_word(word);
        assert!(
            !quoted.is_empty(),
            "a word is never written as nothing: {word:?}"
        );
        if word.contains('\0') {
            // No shell carries it: written as Rust writes a string.
            assert!(
                quoted.starts_with('"') && quoted.ends_with('"'),
                "{word:?}: {quoted}"
            );
        } else if is_safe(word) {
            assert_eq!(quoted, *word, "a safe word is left alone");
        }
    }
    let line = shell_line(words.iter().map(String::as_str));
    let joined = words
        .iter()
        .map(|w| shell_word(w).into_owned())
        .collect::<Vec<_>>();
    assert_eq!(line, joined.join(" "), "{words:?}");
    Ok(())
}

/// A length to check: just under the limit, just over it, any, or small.
fn bound_len(choice: u32, u: &mut Unstructured<'_>) -> Result<u64> {
    Ok(match choice {
        0 => TEXT_LIMIT - u64::from(u.int_in_range(0..=3u8)?),
        1 => TEXT_LIMIT + u64::from(u.int_in_range(0..=3u8)?),
        2 => u.arbitrary::<u64>()?,
        _ => u64::from(u.arbitrary::<u16>()?),
    })
}

fn bound(u: &mut Unstructured<'_>) -> Result<()> {
    // Around the limit, and anywhere.
    let len = bound_len(u.int_in_range(0..=3)?, u)?;
    let fits = len < u64::from(u32::MAX);
    assert_eq!(text_bound::fits(len), fits, "{len}");
    match text_bound::check_len(len) {
        Ok(()) => assert!(fits, "{len}"),
        Err(error) => {
            assert!(!fits, "{len}");
            assert_eq!(error.len, len);
            assert!(error.to_string().contains(&len.to_string()), "{error}");
        }
    }
    let text: String = u.arbitrary()?;
    assert!(
        text_bound::check_text(&text).is_ok(),
        "a text this short is within the bound"
    );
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
        let facets: [Facet; 6] = [
            hex_digits,
            line_endings,
            templates,
            uniqueness,
            shell,
            bound,
        ];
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
    fn a_line_fragment_is_a_break_of_each_kind_or_a_character() {
        let picked: Vec<&str> = (0..=7).map(line_fragment).collect();
        assert_eq!(picked, ["\r\n", "\r", "\n", "a", "é", "😀", " ", " "]);
    }

    #[test]
    fn a_drawn_text_is_made_of_those_fragments() {
        let mut seen = std::collections::BTreeSet::new();
        for seed in 0..200 {
            let bytes = bytes_of(seed);
            let text = line_piece(&mut Unstructured::new(&bytes)).expect("a text");
            assert!(text.chars().count() <= 24 * 2);
            for fragment in ["\r\n", "\n", "é", "😀", " "] {
                if text.contains(fragment) {
                    seen.insert(fragment);
                }
            }
        }
        assert_eq!(seen.len(), 5);
    }

    #[test]
    fn each_facet_reads_what_it_draws_and_all_hold_over_a_spread() {
        for first in 0_u8..6 {
            let mut bytes = vec![first];
            bytes.extend(bytes_of(u32::from(first) + 40));
            let mut u = Unstructured::new(&bytes);
            assert!(run(&mut u).is_ok());
            assert!(u.len() < bytes.len() - 1, "facet {first} read nothing");
        }
        for seed in 0..1000 {
            for first in 0_u8..6 {
                let mut bytes = vec![first];
                bytes.extend(bytes_of(seed));
                assert!(run(&mut Unstructured::new(&bytes)).is_ok());
            }
        }
    }

    #[test]
    fn a_template_word_is_made_of_braces_names_and_text() {
        let picked: Vec<&str> = (0..=6).map(word_fragment).collect();
        assert_eq!(picked, ["{", "}", "a", "bé", "{a}", "", ""]);
        let mut seen = std::collections::BTreeSet::new();
        for seed in 0..300 {
            let bytes = bytes_of(seed);
            let text = word(&mut Unstructured::new(&bytes)).expect("a word");
            for fragment in ["{a}", "bé", "a", "{", "}"] {
                if text.contains(fragment) {
                    seen.insert(fragment);
                }
            }
        }
        assert_eq!(seen.len(), 5);
    }

    #[test]
    fn an_item_to_de_duplicate_is_one_letter_three_ways_nothing_or_the_inputs_own() {
        let own = [b'q', b'r', b's', 3, 4, 5, 6];
        let pick = |choice| item_for(choice, &mut Unstructured::new(&own)).expect("an item");
        assert_eq!(pick(0), "é");
        assert_eq!(pick(1), "e\u{301}");
        assert_eq!(pick(2), "É");
        assert_eq!(pick(3), "");
        assert!(!pick(4).is_empty() && pick(4) == pick(5));
    }

    #[test]
    fn the_templates_and_uniqueness_facets_read_their_draws() {
        for facet in [
            templates as fn(&mut Unstructured<'_>) -> Result<()>,
            uniqueness,
        ] {
            let bytes = bytes_of(11);
            let mut u = Unstructured::new(&bytes);
            assert!(facet(&mut u).is_ok());
            assert!(u.len() < bytes.len());
        }
    }

    #[test]
    fn a_word_to_quote_is_safe_empty_with_a_nul_or_the_inputs_own() {
        let own = [b'q', b'r', b's', 3, 4, 5, 6, 7];
        let pick = |choice| shell_word_for(choice, &mut Unstructured::new(&own)).expect("a word");
        assert_eq!(pick(0), "plain-word_1.txt");
        assert_eq!(pick(1), "");
        assert_eq!(pick(2), "a\0b");
        assert!(!pick(3).is_empty() && pick(3) == pick(4));
    }

    #[test]
    fn a_word_needs_no_quoting_when_it_is_letters_digits_and_a_few_marks() {
        for word in ["a", "plain-word_1.txt", "a/b", "A9"] {
            assert!(is_safe(word), "{word}");
        }
        for word in ["", "a b", "a'b", "é", "a*", "a\0b", "a$"] {
            assert!(!is_safe(word), "{word:?}");
        }
    }

    #[test]
    fn a_length_to_check_is_near_the_limit_any_or_small() {
        let zeros = [0_u8; 16];
        let at = |choice, bytes: &[u8]| {
            bound_len(choice, &mut Unstructured::new(bytes)).expect("a length")
        };
        assert_eq!(at(0, &zeros), TEXT_LIMIT);
        assert_eq!(at(0, &[3]), TEXT_LIMIT - 3);
        assert_eq!(at(1, &zeros), TEXT_LIMIT);
        assert_eq!(at(1, &[3]), TEXT_LIMIT + 3);
        assert!(at(2, &[0xff; 16]) > u64::from(u32::MAX));
        assert!(u16::try_from(at(3, &[0xff; 16])).is_ok());
    }
}

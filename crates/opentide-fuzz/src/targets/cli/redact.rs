//! `redact`: the command line's `Redactor` and the cassette's `Redaction` on
//! text with planted secrets. No byte of a secret reaches the output.
//!
//! The secrets are generated here, not read from the product's own choice of
//! what to hide: each is long enough, not a number or a boolean, and does not
//! start or end in space, so the product must keep every one
//! (`Redactor::secrets` holds them all), and the second is made from the first
//! on purpose (a prefix, a suffix, a middle, a superstring, one that overlaps
//! its end, the same in another case), the longest-first cases.

use arbitrary::Unstructured;
use opentide_cassette::redact::{REDACTED as CASSETTE_MASK, Redaction};
use opentide_cli::redact::{REDACTED as CLI_MASK, Redactor};

use crate::input::rest;
use crate::oracles;

/// What a secret is made of: letters, digits and the symbols of real tokens.
const ALPHABET: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_.:/+=@!#";

/// A secret of 8 to 24 bytes: a letter first, a letter or digit last, so the
/// product keeps it whole (not trimmed, not a number or a boolean).
pub fn secret(u: &mut Unstructured<'_>) -> arbitrary::Result<String> {
    let len = u.int_in_range(8..=24)?;
    let mut text = String::new();
    for at in 0..len {
        let pool = match at {
            0 => &ALPHABET[..52],
            last if last + 1 == len => &ALPHABET[..62],
            _ => ALPHABET,
        };
        text.push(char::from(*u.choose(pool)?));
    }
    Ok(text)
}

/// A second secret made from `first` (8 bytes or more) on purpose.
pub fn derived(u: &mut Unstructured<'_>, first: &str) -> arbitrary::Result<String> {
    let made = derived_from(u, first)?;
    // A part of the first may be all digits and symbols, which the product
    // rightly does not keep as a secret: then the second is independent.
    if made.chars().any(|c| c.is_ascii_alphabetic()) {
        Ok(made)
    } else {
        secret(u)
    }
}

/// The characters of `text` from index `from` to `to` (a secret is ASCII, so
/// these are bytes).
fn part(text: &str, from: usize, to: usize) -> String {
    text.chars().skip(from).take(to - from).collect()
}

fn derived_from(u: &mut Unstructured<'_>, first: &str) -> arbitrary::Result<String> {
    derived_by(u.int_in_range(0..=6)?, u, first)
}

/// The second secret a draw makes from `first`.
fn derived_by(choice: u32, u: &mut Unstructured<'_>, first: &str) -> arbitrary::Result<String> {
    let bytes = first.len();
    Ok(match choice {
        // Independent of the first.
        0 => secret(u)?,
        // A prefix of it, 8 bytes or more.
        1 => part(first, 0, u.int_in_range(8..=bytes)?),
        // A suffix.
        2 => part(first, bytes - u.int_in_range(8..=bytes)?, bytes),
        // A middle part.
        3 => {
            let len = u.int_in_range(8..=bytes)?;
            let from = u.int_in_range(0..=bytes - len)?;
            part(first, from, from + len)
        }
        // Contains it, before or after.
        4 => {
            let extra = secret(u)?;
            if u.arbitrary()? {
                format!("{extra}{first}")
            } else {
                format!("{first}{extra}")
            }
        }
        // Starts with the end of the first and goes on.
        5 => {
            let shared = u.int_in_range(1..=bytes.min(12))?;
            format!("{}{}", part(first, bytes - shared, bytes), secret(u)?)
        }
        // The first, in the other case.
        _ => first
            .chars()
            .map(|c| {
                if c.is_ascii_lowercase() {
                    c.to_ascii_uppercase()
                } else {
                    c.to_ascii_lowercase()
                }
            })
            .collect(),
    })
}

/// The target: two generated secrets, then the rest of the input as pieces of
/// a text, `\0`-separated, each followed by a secret in the style its length
/// picks: bare, quoted, as Rust's `{:?}` writes it, in a URL's user info, in
/// an `Authorization` header, in an assignment, in JSON, in a form body.
pub fn target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let first = secret(u)?;
    let second = derived(u, &first)?;
    let secrets = [first, second];
    let pieces = pieces_of(rest(u));
    let text = plant(&secrets, &pieces);
    cli(&secrets, &text);
    let _masked = cassette(&secrets, &text, &pieces);
    Ok(())
}

/// The pieces of a text: up to twelve `\0`-separated fields, read lossily.
fn pieces_of(data: &[u8]) -> Vec<String> {
    data.split(|b| *b == 0)
        .take(12)
        .map(|field| String::from_utf8_lossy(field).into_owned())
        .collect()
}

/// The text: each piece, then a secret in the style its length picks.
fn plant(secrets: &[String; 2], pieces: &[String]) -> String {
    let mut text = String::new();
    for (index, piece) in pieces.iter().enumerate() {
        let secret = &secrets[index % 2];
        text.push_str(piece);
        match piece.len() % 8 {
            0 => text.push_str(secret),
            1 => text.push_str(&format!("\"{secret}\"")),
            2 => text.push_str(&format!("{secret:?}")),
            3 => text.push_str(&format!("https://user:{secret}@host.example/path?x=1")),
            4 => text.push_str(&format!("Authorization: Bearer {secret}")),
            5 => text.push_str(&format!("password={secret}")),
            6 => text.push_str(&format!("{{\"token\":\"{secret}\"}}")),
            _ => text.push_str(&format!("api_key={secret}&x=1")),
        }
        text.push('\n');
    }
    for secret in secrets {
        text.push_str(&format!("{secret}\n"));
    }
    text
}

/// What the check may hold the output to: a secret the mask itself holds
/// shows up in any output (none of the generated ones can).
fn checkable<'a>(secrets: &'a [String; 2], mask: &str) -> Vec<&'a str> {
    secrets
        .iter()
        .map(String::as_str)
        .filter(|secret| !mask.contains(secret))
        .collect()
}

fn cli(secrets: &[String; 2], text: &str) {
    let redactor = Redactor::new(secrets.iter().cloned(), Vec::new());
    // Every generated secret is one the product must keep: the filter of
    // `Redactor::new` (length, numbers, booleans, trimming) drops none.
    for secret in secrets {
        assert!(
            redactor.secrets.iter().any(|kept| kept == secret),
            "Redactor::new dropped a secret of {} bytes that it must keep",
            secret.len()
        );
    }
    let planted = checkable(secrets, CLI_MASK);
    oracles::no_secret(&planted, &redactor.redact(text));
    // One argument holds the whole text: a line split would cut a secret
    // that holds a newline in two, and no redactor can see that.
    let args = [text.to_owned(), format!("--password={text}")];
    let masked = redactor.argv(&args).join("\n");
    oracles::no_secret(&planted, &masked);
}

fn cassette(secrets: &[String; 2], text: &str, pieces: &[String]) -> String {
    let redaction = Redaction::new(secrets.iter().cloned());
    let planted = checkable(secrets, CASSETTE_MASK);
    let masked = redaction.text(text);
    oracles::no_secret(&planted, &masked);
    oracles::no_secret(
        &planted,
        &redaction.url(text.lines().next().unwrap_or_default()),
    );
    for piece in pieces {
        oracles::no_secret(&planted, &redaction.header(piece, text));
        oracles::no_secret(
            &planted,
            &redaction.url(&format!("https://h/p?{piece}={text}")),
        );
    }
    let body = redaction.body(text.as_bytes());
    oracles::no_secret(&planted, &String::from_utf8_lossy(&body));
    let json = serde_json::json!({"k": text, "token": text}).to_string();
    let body = redaction.body(json.as_bytes());
    oracles::no_secret(&planted, &String::from_utf8_lossy(&body));
    masked
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_generated_secret_is_one_the_product_keeps_whole() {
        for seed in 0_u8..=255 {
            let bytes: Vec<u8> = (0..64)
                .map(|i| seed.wrapping_mul(31).wrapping_add(i))
                .collect();
            let mut u = Unstructured::new(&bytes);
            let Ok(first) = secret(&mut u) else { continue };
            let Ok(second) = derived(&mut u, &first) else {
                continue;
            };
            for text in [&first, &second] {
                assert!(text.len() >= 8, "{text}");
                assert_eq!(text.trim(), text);
                assert!(text.chars().any(|c| c.is_ascii_alphabetic()), "{text}");
                let redactor = Redactor::new([text.clone()], Vec::new());
                assert_eq!(redactor.secrets.len(), 1, "{text} was dropped");
            }
        }
    }

    #[test]
    fn a_check_that_a_secret_is_dropped_by_the_product_would_fire() {
        // A secret the redactor does not keep fails `cli`'s own assertion.
        let dropped = ["12345".to_owned(), "abcdefgh".to_owned()];
        assert!(std::panic::catch_unwind(|| cli(&dropped, "x")).is_err());
    }

    /// The bytes a seed draws from: the same stream the first test reads.
    fn bytes_of(seed: u8) -> Vec<u8> {
        (0..64)
            .map(|i| seed.wrapping_mul(31).wrapping_add(i))
            .collect()
    }

    #[test]
    fn a_derived_secret_takes_every_shape_the_longest_first_cases_need() {
        // What `derived_from` made, read against the first: each shape has a
        // seed, and a shape whose arm is gone is never made.
        let (mut prefix, mut suffix, mut middle, mut contains) = (false, false, false, false);
        let (mut overlaps, mut other_case, mut independent) = (false, false, false);
        for seed in 0_u8..=255 {
            let bytes = bytes_of(seed);
            let mut u = Unstructured::new(&bytes);
            let Ok(first) = secret(&mut u) else { continue };
            let Ok(made) = derived_from(&mut u, &first) else {
                continue;
            };
            if made == first {
                continue;
            }
            let shared = |n: usize| first.as_bytes()[first.len() - n..] == made.as_bytes()[..n];
            if made.len() < first.len() && first.starts_with(&made) {
                prefix = true;
            } else if made.len() < first.len() && first.ends_with(&made) {
                suffix = true;
            } else if made.len() < first.len() && first.contains(&made) {
                middle = true;
            } else if made.len() > first.len() && made.contains(&first) {
                contains = true;
            } else if made.len() > first.len() && (1..=12.min(first.len())).any(shared) {
                overlaps = true;
            } else if made.eq_ignore_ascii_case(&first) {
                other_case = true;
            } else {
                independent = true;
            }
        }
        assert!(prefix, "no prefix of the first");
        assert!(suffix, "no suffix of the first");
        assert!(middle, "no middle part of the first");
        assert!(contains, "no superstring of the first");
        assert!(overlaps, "no secret that starts with the first's end");
        assert!(other_case, "no secret that is the first in the other case");
        assert!(independent, "no independent secret");
    }

    #[test]
    fn the_planted_text_holds_every_secret_in_every_style() {
        let secrets = ["Secret0one".to_owned(), "Secret2two".to_owned()];
        // One piece for each length that picks a style, the second a byte
        // longer each time: 0 to 7 bytes, so every style is drawn.
        let pieces: Vec<String> = (0..8).map(|n| "p".repeat(n)).collect();
        let text = plant(&secrets, &pieces);
        for expected in [
            "Secret0one\n",
            "p\"Secret2two\"\n",
            "pp\"Secret0one\"\n",
            "ppphttps://user:Secret2two@host.example/path?x=1\n",
            "ppppAuthorization: Bearer Secret0one\n",
            "pppppassword=Secret2two\n",
            "pppppp{\"token\":\"Secret0one\"}\n",
            "pppppppapi_key=Secret2two&x=1\n",
        ] {
            assert!(text.contains(expected), "{expected:?} not in {text}");
        }
        // And each secret alone on a line at the end.
        assert!(text.ends_with("Secret0one\nSecret2two\n"), "{text}");
    }

    #[test]
    fn a_secret_is_eight_to_twenty_four_bytes_ending_in_a_letter_or_digit() {
        let (mut symbol_inside, mut lengths) = (false, std::collections::BTreeSet::new());
        for seed in 0..=255 {
            let bytes = bytes_of(seed);
            let Ok(drawn) = secret(&mut Unstructured::new(&bytes)) else {
                continue;
            };
            assert!((8..=24).contains(&drawn.len()), "{drawn}");
            lengths.insert(drawn.len());
            let last = drawn.as_bytes()[drawn.len() - 1];
            assert!(last.is_ascii_alphanumeric(), "{drawn}");
            symbol_inside |= drawn.as_bytes()[..drawn.len() - 1]
                .iter()
                .any(|b| !b.is_ascii_alphanumeric());
        }
        assert!(symbol_inside, "no symbol of a real token was drawn");
        assert!(lengths.len() > 6, "{lengths:?}");
    }

    #[test]
    fn a_part_of_a_secret_is_the_characters_from_one_index_to_another() {
        assert_eq!(part("abcdefghij", 0, 3), "abc");
        assert_eq!(part("abcdefghij", 2, 5), "cde");
        assert_eq!(part("abcdefghij", 7, 10), "hij");
        assert_eq!(part("abcdefghij", 4, 4), "");
    }

    #[test]
    fn a_text_is_cut_into_twelve_nul_separated_pieces_at_most() {
        assert_eq!(pieces_of(b""), [""]);
        assert_eq!(pieces_of(b"a\0b\0\0c"), ["a", "b", "", "c"]);
        assert_eq!(pieces_of(b"\xffx"), ["\u{fffd}x"]);
        let long = b"x\0".repeat(30);
        assert_eq!(pieces_of(&long).len(), 12);
    }

    #[test]
    fn each_way_of_deriving_a_secret_makes_its_own_kind() {
        let first = "Abcdef1234567890";
        for seed in 0..60 {
            let bytes = bytes_of(seed);
            let by = |choice| {
                derived_by(choice, &mut Unstructured::new(&bytes), first).expect("a secret")
            };
            let prefix = by(1);
            assert!(prefix.len() >= 8 && first.starts_with(&prefix), "{prefix}");
            let suffix = by(2);
            assert!(suffix.len() >= 8 && first.ends_with(&suffix), "{suffix}");
            let middle = by(3);
            assert!(middle.len() >= 8 && first.contains(&middle), "{middle}");
            let around = by(4);
            assert!(
                around.len() > first.len() && around.contains(first),
                "{around}"
            );
            let overlap = by(5);
            assert!(
                (1..=12).any(|n| overlap
                    .as_bytes()
                    .starts_with(&first.as_bytes()[first.len() - n..]))
                    && overlap.len() > 1,
                "{overlap}"
            );
            assert_eq!(by(6), "aBCDEF1234567890");
            let independent = by(0);
            assert!((8..=24).contains(&independent.len()), "{independent}");
            assert_ne!(independent, by(6), "independent of the first");
            assert!(
                !first
                    .to_ascii_lowercase()
                    .contains(&independent.to_ascii_lowercase())
            );
        }
    }

    #[test]
    fn the_redact_target_reads_the_whole_input() {
        let mut bytes = bytes_of(2)[..40].to_vec();
        bytes.extend_from_slice(b"piece one\0piece two\0");
        let mut u = Unstructured::new(&bytes);
        assert!(target(&mut u).is_ok());
        assert_eq!(u.len(), 0);
    }

    #[test]
    fn a_piece_of_no_length_is_followed_by_the_secret_bare() {
        let secrets = ["Secret0one".to_owned(), "Secret2two".to_owned()];
        assert_eq!(
            plant(&secrets, &[String::new()]),
            "Secret0one\nSecret0one\nSecret2two\n"
        );
        assert_eq!(plant(&secrets, &[]), "Secret0one\nSecret2two\n");
    }

    #[test]
    fn a_secret_the_mask_spells_is_no_check_for_the_output() {
        let secrets = ["abcdefgh".to_owned(), "zzzzzzzz".to_owned()];
        assert_eq!(checkable(&secrets, "***"), ["abcdefgh", "zzzzzzzz"]);
        assert_eq!(checkable(&secrets, "xxabcdefghxx"), ["zzzzzzzz"]);
        assert!(checkable(&secrets, "abcdefgh zzzzzzzz").is_empty());
    }

    #[test]
    fn the_cassettes_redaction_masks_the_text_it_is_given() {
        let secrets = ["Secret0one".to_owned(), "Secret2two".to_owned()];
        let pieces = vec!["a".to_owned(), "bb".to_owned()];
        let text = plant(&secrets, &pieces);
        let masked = cassette(&secrets, &text, &pieces);
        assert!(masked.contains(CASSETTE_MASK), "{masked}");
        assert!(
            !masked.contains("Secret0one") && !masked.contains("Secret2two"),
            "{masked}"
        );
    }
}

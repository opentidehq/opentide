//! How deploy writes a YAML scalar, for the text a Tide block is assembled into.
//!
//! HarfangLab's Sigma rule is written by the YAML serialiser `opentide-compile` uses
//! (`serde-saphyr`, pinned by `Cargo.lock`, with its YAML 1.1 reading of scalars). This module
//! makes the same decisions, so the language server checks the text deploy sends
//! ([`crate::tide::harfanglab_sigma`]), byte for byte; `harfanglab_sigma_assembly.rs` in
//! `opentide-cli` holds the two equal over a table of strings and every short string of the
//! characters that decide a style. [`style_of`] is the decision for a mapping value or a list
//! item (`serialize_str`), [`key_style_of`] the one for a mapping key (`scalar_key_to_string`):
//!
//! | The string | A value | A key |
//! |------------|---------|-------|
//! | has a line break, and every character can stand in a block scalar | a literal block (`|`, an indentation indicator when it starts, past its line breaks, with a blank, and a chomping one) | double-quoted |
//! | is `-`, `.` or `#` | single-quoted | as below |
//! | no reader could take it for another type or structure | plain | plain, and has none of `:,[]{}` |
//! | else | double-quoted | double-quoted |

/// The line breaks a string ends with decide its block scalar's chomping.
const BLOCK_INDENT_INDICATOR: char = '4';

/// How deploy writes a string.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Style {
    /// As it is.
    Plain,
    /// Between single quotes, which `-`, `.` and `#` alone are written in.
    Single,
    /// Between double quotes, with the escapes of [`escape_of`].
    Double,
    /// A literal block scalar, whose header is `|`, the indicator, the chomping one.
    Block {
        /// The indentation indicator: the string starts, past its leading line breaks, with a
        /// blank.
        indicator: bool,
        /// The chomping indicator: `-` (no line break ends the string), nothing (one does) or
        /// `+` (more do, or it is nothing but line breaks).
        chomp: Chomp,
    },
}

/// A block scalar's chomping.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Chomp {
    /// `-`
    Strip,
    /// Nothing.
    Clip,
    /// `+`
    Keep,
}

impl Style {
    /// The header of a block scalar: `|`, its indentation indicator and its chomping indicator.
    pub(crate) fn header(self) -> Option<String> {
        let Self::Block { indicator, chomp } = self else {
            return None;
        };
        let mut header = String::from("|");
        if indicator {
            header.push(BLOCK_INDENT_INDICATOR);
        }
        match chomp {
            Chomp::Strip => header.push('-'),
            Chomp::Clip => {}
            Chomp::Keep => header.push('+'),
        }
        Some(header)
    }
}

/// How deploy writes `s` as a mapping value or a list item.
pub(crate) fn style_of(s: &str) -> Style {
    if s.contains('\n') && block_safe(s) {
        let content = s.trim_end_matches('\n');
        let breaks = s.len() - content.len();
        let chomp = match breaks {
            0 => Chomp::Strip,
            1 if !content.is_empty() => Chomp::Clip,
            _ => Chomp::Keep,
        };
        return Style::Block {
            indicator: s.trim_start_matches('\n').starts_with([' ', '\t']),
            chomp,
        };
    }
    if matches!(s, "." | "#" | "-") {
        return Style::Single;
    }
    if is_plain_value_safe(s, false, false) {
        Style::Plain
    } else {
        Style::Double
    }
}

/// How deploy writes `s` as a mapping key: plain or double-quoted.
pub(crate) fn key_style_of(s: &str) -> Style {
    if is_plain_safe(s) && is_plain_value_safe(s, false, true) {
        Style::Plain
    } else {
        Style::Double
    }
}

/// Whether `s` is numeric to a YAML reader (`yaml_12`: of YAML 1.2, else 1.1, with its base 60
/// numbers and `_` separators), without the magnitude: an overflow does not make a string
/// plain.
fn is_numeric(s: &str, yaml_12: bool) -> bool {
    if !matches!(
        s.as_bytes().first(),
        Some(b'0'..=b'9' | b'+' | b'-' | b'.' | b'_')
    ) {
        return false;
    }
    let unsigned = s.strip_prefix(['+', '-']).unwrap_or(s);
    if unsigned.eq_ignore_ascii_case(".inf") || unsigned.eq_ignore_ascii_case(".nan") {
        return true;
    }
    if !yaml_12 {
        if is_sexagesimal(s) {
            return true;
        }
        // The radix productions of YAML 1.1 take `_` for a digit, even a run of nothing else.
        if let Some((radix, digits)) = radix_digits(unsigned)
            && is_digit_run(digits, radix, false)
        {
            return true;
        }
    }
    // YAML 1.1 readers drop the `_`s before they read a number.
    let normalized;
    let s = if !yaml_12 && s.contains('_') {
        normalized = s.replace('_', "");
        normalized.as_str()
    } else {
        s
    };
    let unsigned = s.strip_prefix(['+', '-']).unwrap_or(s);
    if let Some((radix, digits)) = radix_digits(unsigned) {
        // A sign after a lowercase `0b` or `0o`, which some readers take.
        let digits = if !yaml_12 && (s.starts_with("0b") || s.starts_with("0o")) {
            digits.strip_prefix(['+', '-']).unwrap_or(digits)
        } else {
            digits
        };
        return is_digit_run(digits, radix, true);
    }
    let mantissa = match unsigned.split_once(['e', 'E']) {
        Some((mantissa, exponent)) => {
            let exponent = exponent.strip_prefix(['+', '-']).unwrap_or(exponent);
            if !is_digit_run(exponent, 10, true) {
                return false;
            }
            mantissa
        }
        None => unsigned,
    };
    match mantissa.split_once('.') {
        Some((whole, fraction)) => {
            if !whole.is_empty() && !is_digit_run(whole, 10, true) {
                return false;
            }
            if !yaml_12 {
                fraction.bytes().all(|b| b.is_ascii_digit() || b == b'.')
            } else if fraction.is_empty() {
                !whole.is_empty()
            } else {
                is_digit_run(fraction, 10, true)
            }
        }
        None => is_digit_run(mantissa, 10, true),
    }
}

/// The radix and digits of a `0b`, `0o` or `0x` number.
fn radix_digits(s: &str) -> Option<(u32, &str)> {
    let digits = s.get(2..)?;
    match s.as_bytes() {
        [b'0', b'b' | b'B', ..] => Some((2, digits)),
        [b'0', b'o' | b'O', ..] => Some((8, digits)),
        [b'0', b'x' | b'X', ..] => Some((16, digits)),
        _ => None,
    }
}

/// Digits of `radix` (and `_`, but a strict run has one only between two digits), at least one.
fn is_digit_run(s: &str, radix: u32, strict_underscores: bool) -> bool {
    let is_digit = |b: u8| b.is_ascii() && char::from(b).is_digit(radix);
    let bytes = s.as_bytes();
    !bytes.is_empty()
        && bytes.iter().enumerate().all(|(i, &b)| {
            is_digit(b)
                || (b == b'_'
                    // At 0 the byte before is the `_` itself, which is no digit.
                    && (!strict_underscores
                        || (is_digit(bytes[i.saturating_sub(1)])
                            && bytes.get(i + 1).is_some_and(|&next| is_digit(next)))))
        })
}

/// `1:30`, `190:20:30.15`: YAML 1.1's base 60 numbers.
fn is_sexagesimal(s: &str) -> bool {
    let unsigned = s.strip_prefix(['+', '-']).unwrap_or(s);
    let (integer, fraction) = match unsigned.split_once('.') {
        Some((integer, fraction)) => (integer, Some(fraction)),
        None => (unsigned, None),
    };
    let Some((first, rest)) = integer.split_once(':') else {
        return false;
    };
    let Some(first_digit) = first.as_bytes().first() else {
        return false;
    };
    if !first_digit.is_ascii_digit()
        || (fraction.is_none() && *first_digit == b'0')
        || !first.bytes().all(|b| b.is_ascii_digit() || b == b'_')
    {
        return false;
    }
    rest.split(':').all(|part| match part.as_bytes() {
        [digit] => digit.is_ascii_digit(),
        [tens, units] => matches!(tens, b'0'..=b'5') && units.is_ascii_digit(),
        _ => false,
    }) && fraction.is_none_or(|part| part.bytes().all(|b| b.is_ascii_digit() || b == b'_'))
}

/// A date, and a time after it: the shape of YAML 1.1's timestamp (the calendar is not
/// checked: a reader tags it before it constructs it).
fn is_timestamp(s: &str) -> bool {
    fn digits(s: &mut &str, min: usize, max: usize) -> bool {
        let len = s.bytes().take_while(u8::is_ascii_digit).count();
        if !(min..=max).contains(&len) {
            return false;
        }
        *s = s.get(len..).unwrap_or_default();
        true
    }
    fn prefix(s: &mut &str, ch: char) -> bool {
        if let Some(rest) = s.strip_prefix(ch) {
            *s = rest;
            true
        } else {
            false
        }
    }
    let mut s = s;
    if !digits(&mut s, 4, 4)
        || !prefix(&mut s, '-')
        || !digits(&mut s, 1, 2)
        || !prefix(&mut s, '-')
        || !digits(&mut s, 1, 2)
    {
        return false;
    }
    if s.is_empty() {
        return true;
    }
    if let Some(rest) = s.strip_prefix(['T', 't']) {
        s = rest;
    } else {
        let rest = s.trim_start_matches([' ', '\t']);
        if rest.len() == s.len() {
            return false;
        }
        s = rest;
    }
    if !digits(&mut s, 1, 2)
        || !prefix(&mut s, ':')
        || !digits(&mut s, 1, 2)
        || !prefix(&mut s, ':')
        || !digits(&mut s, 1, 2)
    {
        return false;
    }
    if prefix(&mut s, '.') || prefix(&mut s, ',') {
        digits(&mut s, 0, usize::MAX);
    }
    s = s.trim_start_matches([' ', '\t']);
    if s.is_empty() || s == "Z" {
        return true;
    }
    if !(prefix(&mut s, '+') || prefix(&mut s, '-')) || !digits(&mut s, 1, 2) {
        return false;
    }
    if prefix(&mut s, ':') && !digits(&mut s, 2, 2) {
        return false;
    }
    s.is_empty()
}

/// Whether a reader that resolves plain scalars could take `s` for something other than a
/// string.
fn is_ambiguous(s: &str, yaml_12: bool) -> bool {
    s.is_empty()
        || s == "~"
        || s.eq_ignore_ascii_case("null")
        || s.eq_ignore_ascii_case("true")
        || s.eq_ignore_ascii_case("false")
        || is_numeric(s, yaml_12)
        || s.eq_ignore_ascii_case("nan")
        || s.eq_ignore_ascii_case("inf")
        || s.eq_ignore_ascii_case("+inf")
        || s.eq_ignore_ascii_case("-inf")
        || (!yaml_12
            && (["yes", "y", "on", "no", "n", "off"].iter().any(|word| {
                s.trim_matches([' ', '\t', '\r', '\n'])
                    .eq_ignore_ascii_case(word)
            }) || is_timestamp(s)
                || matches!(s, "<<" | "=")))
}

/// Whether `c` is a character that cannot stand raw in a plain or single-quoted scalar.
pub(crate) fn needs_escape(c: char) -> bool {
    c.is_control()
        || matches!(
            c,
            '\u{FEFF}' | '\u{2028}' | '\u{2029}' | '\u{FFFE}' | '\u{FFFF}'
        )
}

/// A `#` that starts a comment: after a blank.
fn has_comment_start(s: &str) -> bool {
    s.match_indices('#').any(|(at, _)| {
        s.get(..at)
            .and_then(|before| before.chars().next_back())
            .is_some_and(char::is_whitespace)
    })
}

/// Whether `s` starts as a document marker (`---`, `...`).
fn starts_with_document_marker(s: &str) -> bool {
    s.strip_prefix("---")
        .or_else(|| s.strip_prefix("..."))
        .is_some_and(|rest| rest.is_empty() || rest.starts_with(|c: char| c.is_ascii_whitespace()))
}

/// Whether `s` has a character that needs an escape, or one of `more`.
fn has_any(s: &str, more: &[char]) -> bool {
    s.chars().any(|c| needs_escape(c) || more.contains(&c))
}

/// Whether `s` is a plain scalar as a mapping value (`in_flow`: inside a flow collection,
/// where `,`, `[`, `]`, `{` and `}` are structure).
fn is_plain_value_safe(s: &str, yaml_12: bool, in_flow: bool) -> bool {
    if is_ambiguous(s, yaml_12) || starts_with_document_marker(s) {
        return false;
    }
    let bytes = s.as_bytes();
    if bytes.first().is_some_and(u8::is_ascii_whitespace)
        || bytes.last().is_some_and(u8::is_ascii_whitespace)
    {
        return false;
    }
    match bytes {
        [b'-' | b'?', b1, ..] if b1.is_ascii_whitespace() => return false,
        [b'-' | b'?']
        | [
            b',' | b':' | b'[' | b']' | b'{' | b'}' | b'#' | b'&' | b'*' | b'!' | b'|' | b'>'
            | b'\'' | b'"' | b'%' | b'@' | b'`',
            ..,
        ] => return false,
        _ => {}
    }
    if s.contains(": ") || s.trim().ends_with(':') {
        return false;
    }
    if in_flow {
        !has_any(s, &[',', '[', ']', '{', '}']) && !has_comment_start(s)
    } else {
        !has_any(s, &[]) && !has_comment_start(s)
    }
}

/// Whether `s` is a plain scalar as a mapping key, as YAML 1.2 reads it: a `:` anywhere ends it.
fn is_plain_safe(s: &str) -> bool {
    if is_ambiguous(s, true) || s == "<<" || starts_with_document_marker(s) {
        return false;
    }
    let bytes = s.as_bytes();
    if bytes.first().is_some_and(u8::is_ascii_whitespace)
        || bytes.last().is_some_and(u8::is_ascii_whitespace)
    {
        return false;
    }
    match bytes {
        [b'-' | b'?'] => return false,
        [b'-' | b'?', b1, ..] if b1.is_ascii_whitespace() => return false,
        [
            b',' | b':' | b'[' | b']' | b'{' | b'}' | b'#' | b'&' | b'*' | b'!' | b'|' | b'>'
            | b'\'' | b'"' | b'%' | b'@' | b'`',
            ..,
        ] => return false,
        _ => {}
    }
    !has_any(s, &[':']) && !has_comment_start(s)
}

/// Whether the characters of `s` can stand in a literal block scalar.
pub(crate) fn block_safe(s: &str) -> bool {
    s.chars().all(|c| match c {
        '\n' | '\t' => true,
        '\r' | '\u{0085}' | '\u{2028}' | '\u{2029}' | '\u{FEFF}' => false,
        c => matches!(
            c as u32,
            0x20..=0x7E | 0xA0..=0xD7FF | 0xE000..=0xFFFD | 0x10000..=0x0010_FFFF
        ),
    })
}

/// How `c` is written inside a double-quoted scalar: itself (`None`), or its escape.
pub(crate) fn escape_of(c: char) -> Option<String> {
    Some(match c {
        '\\' => "\\\\".to_owned(),
        '"' => "\\\"".to_owned(),
        '\0' => "\\0".to_owned(),
        '\u{7}' => "\\a".to_owned(),
        '\u{8}' => "\\b".to_owned(),
        '\t' => "\\t".to_owned(),
        '\n' => "\\n".to_owned(),
        '\u{b}' => "\\v".to_owned(),
        '\u{c}' => "\\f".to_owned(),
        '\r' => "\\r".to_owned(),
        '\u{1b}' => "\\e".to_owned(),
        '\u{0085}' => "\\N".to_owned(),
        '\u{2028}' => "\\L".to_owned(),
        '\u{2029}' => "\\P".to_owned(),
        c if needs_escape(c) && (c as u32) <= 0xFF => format!("\\x{:02X}", c as u32),
        c if needs_escape(c) => format!("\\u{:04X}", c as u32),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_string_a_reader_would_retype_is_not_plain() {
        for text in [
            "",
            "~",
            "null",
            "True",
            "yes",
            "No",
            "on",
            "off",
            "y",
            "n",
            "5",
            "-5",
            "+5",
            "1_000",
            "0x1F",
            "0o17",
            "0b101",
            "1.5",
            ".5",
            "5.",
            "1e3",
            "1:30",
            ".inf",
            "-.INF",
            ".nan",
            "2024-01-31",
            "2024-1-3",
            "2024-01-31T10:00:00Z",
            "<<",
            "=",
            "nan",
            "inf",
            // A float YAML 1.1 readers may take for one: deploy quotes an address.
            "10.0.0.1",
        ] {
            assert_ne!(style_of(text), Style::Plain, "{text:?}");
        }
        for text in [
            "cmd.exe",
            "\\whoami.exe",
            "C:\\Windows\\System32",
            "a b",
            "-enc",
            "1abc",
            "7z.exe",
            "2024-01",
            "a#b",
            "selection and not filter",
            "http://example.org",
            "é",
        ] {
            assert_eq!(style_of(text), Style::Plain, "{text:?}");
        }
    }

    #[test]
    fn a_signed_infinity_is_ambiguous_to_every_reader() {
        for yaml_12 in [false, true] {
            for text in ["inf", "+inf", "-inf", "-INF"] {
                assert!(is_ambiguous(text, yaml_12), "{text:?} {yaml_12}");
            }
            assert!(!is_ambiguous("-info", yaml_12), "{yaml_12}");
        }
    }

    #[test]
    fn a_string_with_syntax_is_not_plain() {
        for text in [
            " a",
            "a ",
            "*\\cmd.exe",
            "&a",
            "!tag",
            "|x",
            ">x",
            "'x",
            "\"x",
            "%x",
            "@x",
            "`x",
            "[a]",
            "{a}",
            ",a",
            "#a",
            "- a",
            "-",
            "?",
            "a: b",
            "a:",
            "a #b",
            "---",
            "--- a",
            "a\tb\u{7}",
        ] {
            assert_ne!(style_of(text), Style::Plain, "{text:?}");
        }
        // `-x` and `?x` are plain; a key may not hold a colon.
        assert_eq!(style_of("-x"), Style::Plain);
        assert_eq!(style_of("a:b"), Style::Plain);
        assert_eq!(key_style_of("a:b"), Style::Double);
        assert_eq!(key_style_of("Image|endswith"), Style::Plain);
    }

    #[test]
    fn a_key_is_quoted_for_the_flow_characters_a_value_keeps() {
        for text in ["a,b", "a[b]", "a{b}", ",", "a]"] {
            assert_eq!(key_style_of(text), Style::Double, "{text:?}");
            assert_eq!(
                style_of(text),
                if text.starts_with(',') {
                    Style::Double
                } else {
                    Style::Plain
                },
                "{text:?}"
            );
        }
    }

    #[test]
    fn three_one_character_strings_are_single_quoted_as_values() {
        for text in ["-", ".", "#"] {
            assert_eq!(style_of(text), Style::Single, "{text:?}");
            assert_eq!(key_style_of(text), Style::Double, "{text:?}");
        }
        assert_eq!(style_of("?"), Style::Double);
    }

    #[test]
    fn a_string_with_line_breaks_is_a_block_by_its_edges() {
        let header = |text: &str| style_of(text).header();
        assert_eq!(header("a\nb").as_deref(), Some("|-"));
        assert_eq!(header("a\n").as_deref(), Some("|"));
        assert_eq!(header("a\n\n").as_deref(), Some("|+"));
        // A block of nothing but line breaks keeps them.
        assert_eq!(header("\n").as_deref(), Some("|+"));
        // The first line empty: the block starts at the next, whose blank needs the indicator.
        assert_eq!(header("\na").as_deref(), Some("|-"));
        assert_eq!(header(" a\nb").as_deref(), Some("|4-"));
        assert_eq!(header("\n\ta\n").as_deref(), Some("|4"));
        assert_eq!(header("a\n b").as_deref(), Some("|-"));
        // A character a block cannot hold: double-quoted.
        assert_eq!(style_of("a\r\nb"), Style::Double);
        assert_eq!(header("plain"), None);
    }

    #[test]
    fn block_scalars_hold_what_can_be_read_back() {
        assert!(block_safe("a\n b\t\n"));
        assert!(!block_safe("a\r\nb"));
        assert!(!block_safe("a\u{0}"));
        assert!(!block_safe("a\u{2028}"));
    }

    #[test]
    fn escapes_follow_yaml() {
        assert_eq!(escape_of('a'), None);
        assert_eq!(escape_of('\\').as_deref(), Some("\\\\"));
        assert_eq!(escape_of('"').as_deref(), Some("\\\""));
        assert_eq!(escape_of('\n').as_deref(), Some("\\n"));
        assert_eq!(escape_of('\u{1}').as_deref(), Some("\\x01"));
        assert_eq!(escape_of('\u{FFFF}').as_deref(), Some("\\uFFFF"));
        assert_eq!(escape_of('\u{FEFF}').as_deref(), Some("\\uFEFF"));
        assert_eq!(escape_of('\u{2028}').as_deref(), Some("\\L"));
        assert_eq!(escape_of('\u{2029}').as_deref(), Some("\\P"));
        assert_eq!(escape_of('\u{85}').as_deref(), Some("\\N"));
        // Each control character with a short escape has it.
        assert_eq!(escape_of('\u{8}').as_deref(), Some("\\b"));
        assert_eq!(escape_of('\u{b}').as_deref(), Some("\\v"));
        assert_eq!(escape_of('\u{c}').as_deref(), Some("\\f"));
    }

    #[test]
    fn a_key_a_reader_would_retype_or_merge_is_not_plain() {
        for text in ["<<", "123", "true", "--- a"] {
            assert!(!is_plain_safe(text), "{text:?}");
        }
        assert!(is_plain_safe("<a"));
        for text in [" a", "a ", "\ta"] {
            assert!(!is_plain_safe(text), "{text:?}");
        }
    }

    #[test]
    fn a_yaml_1_1_reader_takes_a_sign_after_a_lowercase_binary_or_octal_prefix() {
        assert!(is_numeric("0b+1", false));
        assert!(is_numeric("0o-7", false));
        assert!(!is_numeric("0b+1", true));
        assert!(!is_numeric("0x+1", false));
    }

    /// A YAML 1.1 reader drops every `_` before it reads a number; a 1.2 reader keeps them, so a
    /// run of two is no number to it.
    #[test]
    fn only_a_yaml_1_1_reader_drops_the_underscores_of_a_number() {
        assert!(is_numeric("1__0", false));
        assert!(!is_numeric("1__0", true));
        assert!(is_numeric("1_0", true));
    }

    #[test]
    fn a_strict_digit_run_has_an_underscore_only_between_two_digits() {
        assert!(is_digit_run("1_0", 10, true));
        assert!(!is_digit_run("_1", 10, true));
        assert!(!is_digit_run("1_", 10, true));
        assert!(!is_digit_run("1__0", 10, true));
        assert!(is_digit_run("_1", 10, false));
    }

    #[test]
    fn a_base_60_number_is_digits_and_underscores_without_a_leading_zero() {
        assert!(is_sexagesimal("1:30"));
        assert!(!is_sexagesimal("0:30"));
        assert!(is_sexagesimal("0:30.5"));
        assert!(is_sexagesimal("190:20:30.15"));
        // Its first part and its fraction are digits and `_`s.
        assert!(is_sexagesimal("1_0:30"));
        assert!(!is_sexagesimal("1a:30"));
        assert!(is_sexagesimal("1:30.5_0"));
        assert!(!is_sexagesimal("1:30.5x"));
        // A later part of one digit is a digit.
        assert!(is_sexagesimal("1:5"));
        assert!(!is_sexagesimal("1:x"));
        // One of two is a digit up to 5, then any digit.
        assert!(is_sexagesimal("1:59"));
        assert!(!is_sexagesimal("1:60"));
        assert!(!is_sexagesimal("1:5x"));
    }

    /// A time's zone is `Z`, or a sign and its digits.
    #[test]
    fn a_timestamps_zone_has_a_sign_and_digits() {
        for zone in ["", "Z", " Z", " +5", " -05:30", "+05"] {
            let text = format!("2001-01-01 00:00:00{zone}");
            assert!(is_timestamp(&text), "{text:?}");
        }
        for zone in [" x", " 5", " +", " +x", " -05:3", " -05:30x"] {
            let text = format!("2001-01-01 00:00:00{zone}");
            assert!(!is_timestamp(&text), "{text:?}");
        }
    }

    /// The Sigma engine reads each escape the assembled document holds as the character it is
    /// written for (#4354): the key that spells it by number is the same key.
    #[test]
    fn the_sigma_engine_reads_every_escape_written() {
        for c in ('\0'..='\u{2fff}')
            .chain('\u{fe00}'..='\u{ffff}')
            .chain('\u{1f600}'..='\u{1f610}')
        {
            let Some(escape) = escape_of(c) else {
                continue;
            };
            let source = format!(
                "detection:\n  s:\n    \"a{escape}\": 1\n    \"a\\U{:08X}\": 2\n  condition: s\n",
                c as u32
            );
            assert!(opentide_sigma::parses(&source), "{c:?}");
            assert!(
                opentide_sigma::findings(&source, opentide_sigma::Dialect::HarfangLab)
                    .iter()
                    .any(|f| f.code == opentide_core::codes::SIGMA_DUPLICATE_KEY),
                "{c:?}"
            );
        }
    }
}

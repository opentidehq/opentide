//! How deploy writes a YAML scalar, for the text a Tide block is assembled into.
//!
//! HarfangLab's Sigma rule is written by the YAML serialiser `opentide-compile` uses
//! (`serde-saphyr`, YAML 1.1 reading of scalars): a string is a plain scalar when no reader
//! could take it for another type or another structure, else a double-quoted one with YAML's
//! escapes, and a string with a line break is a literal block scalar when its characters can
//! stand in one. This module decides the same, so the language server checks the text deploy
//! sends ([`crate::tide::harfanglab_sigma`]); where it is unsure it quotes, which never
//! changes the value a reader gets, only the spelling.

/// Whether a reader that resolves plain scalars as YAML 1.1 (PyYAML, which pySigma uses) would
/// take `s` for something other than a string.
fn is_ambiguous(s: &str) -> bool {
    s.is_empty()
        || s == "~"
        || s == "<<"
        || s == "="
        || [
            "null", "true", "false", "yes", "no", "on", "off", "y", "n", "nan", "inf", "+inf",
            "-inf",
        ]
        .iter()
        .any(|word| s.eq_ignore_ascii_case(word))
        || is_numeric(s)
        || is_timestamp(s)
}

/// A number as YAML 1.1 resolves one: decimal, binary, octal and hexadecimal integers and
/// floats, with `_` separators, sexagesimal `1:30`, and `.inf` and `.nan`.
fn is_numeric(s: &str) -> bool {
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
    if is_sexagesimal(unsigned) {
        return true;
    }
    let digits_of = |text: &str, radix: u32| {
        !text.is_empty()
            && text
                .chars()
                .all(|c| c == '_' || (c.is_ascii() && c.is_digit(radix)))
    };
    let lower = unsigned.to_ascii_lowercase();
    for (prefix, radix) in [("0b", 2), ("0o", 8), ("0x", 16)] {
        if let Some(rest) = lower.strip_prefix(prefix) {
            return digits_of(rest, radix);
        }
    }
    let plain = unsigned.replace('_', "");
    let (mantissa, exponent) = match plain.split_once(['e', 'E']) {
        Some((mantissa, exponent)) => (mantissa.to_owned(), Some(exponent.to_owned())),
        None => (plain, None),
    };
    if let Some(exponent) = exponent {
        let exponent = exponent.strip_prefix(['+', '-']).unwrap_or(&exponent);
        if !digits_of(exponent, 10) {
            return false;
        }
    }
    match mantissa.split_once('.') {
        Some((whole, fraction)) => {
            (whole.is_empty() || digits_of(whole, 10))
                && fraction.chars().all(|c| c.is_ascii_digit() || c == '.')
        }
        None => digits_of(&mantissa, 10),
    }
}

/// `1:30`, `190:20:30.15`: YAML 1.1's base 60 numbers.
fn is_sexagesimal(unsigned: &str) -> bool {
    let (integer, fraction) = match unsigned.split_once('.') {
        Some((integer, fraction)) => (integer, Some(fraction)),
        None => (unsigned, None),
    };
    let Some((first, rest)) = integer.split_once(':') else {
        return false;
    };
    let first_ok = first.starts_with(|c: char| c.is_ascii_digit())
        && first.chars().all(|c| c.is_ascii_digit() || c == '_')
        && (fraction.is_some() || !first.starts_with('0'));
    first_ok
        && rest.split(':').all(|part| match part.as_bytes() {
            [digit] => digit.is_ascii_digit(),
            [tens, units] => matches!(tens, b'0'..=b'5') && units.is_ascii_digit(),
            _ => false,
        })
        && fraction.is_none_or(|part| part.chars().all(|c| c.is_ascii_digit() || c == '_'))
}

/// `2024-01-31` and what follows it as a date-time: YAML 1.1's timestamp.
fn is_timestamp(s: &str) -> bool {
    let mut parts = s.splitn(3, '-');
    let (Some(year), Some(month), Some(rest)) = (parts.next(), parts.next(), parts.next()) else {
        return false;
    };
    let digits = |text: &str, min: usize, max: usize| {
        (min..=max).contains(&text.len()) && text.bytes().all(|b| b.is_ascii_digit())
    };
    let day_len = rest.bytes().take_while(u8::is_ascii_digit).count();
    digits(year, 4, 4)
        && digits(month, 1, 2)
        && (1..=2).contains(&day_len)
        && rest
            .get(day_len..)
            .is_some_and(|tail| tail.is_empty() || tail.starts_with(['T', 't', ' ', '\t']))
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

/// What a plain scalar may not start with, as a value (`flow`: a `,` and the brackets are
/// structure there).
fn bad_start(s: &str) -> bool {
    match s.as_bytes() {
        [b'-' | b'?', b1, ..] if b1.is_ascii_whitespace() => true,
        [b'-' | b'?'] => true,
        [
            b',' | b':' | b'[' | b']' | b'{' | b'}' | b'#' | b'&' | b'*' | b'!' | b'|' | b'>'
            | b'\'' | b'"' | b'%' | b'@' | b'`',
            ..,
        ] => true,
        _ => false,
    }
}

/// Whether `s` is a plain scalar as a mapping value: what deploy writes without quotes.
pub(crate) fn plain_value_safe(s: &str) -> bool {
    !is_ambiguous(s)
        && !starts_with_document_marker(s)
        && !s.starts_with(|c: char| c.is_ascii_whitespace())
        && !s.ends_with(|c: char| c.is_ascii_whitespace())
        && !bad_start(s)
        && !s.contains(": ")
        && !s.trim().ends_with(':')
        && !s.chars().any(needs_escape)
        && !has_comment_start(s)
}

/// Whether `s` is a plain scalar as a mapping key: a `:` anywhere ends it.
pub(crate) fn plain_key_safe(s: &str) -> bool {
    plain_value_safe(s) && !s.contains(':')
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
        '\u{FEFF}' => "\\uFEFF".to_owned(),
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
            assert!(!plain_value_safe(text), "{text:?}");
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
            assert!(plain_value_safe(text), "{text:?}");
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
            "a\nb",
            "a\tb\u{7}",
        ] {
            assert!(!plain_value_safe(text), "{text:?}");
        }
        // `-x` and `?x` are plain; a key may not hold a colon.
        assert!(plain_value_safe("-x"));
        assert!(plain_value_safe("a:b"));
        assert!(!plain_key_safe("a:b"));
        assert!(plain_key_safe("Image|endswith"));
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
        assert_eq!(escape_of('\u{2028}').as_deref(), Some("\\L"));
    }
}

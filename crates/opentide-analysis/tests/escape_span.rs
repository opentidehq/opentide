//! A span that ends on a decoded escape covers the whole escape in the
//! document, not its first bytes (#2200): `host_map` puts every byte of the
//! decoded character on the escape's first source byte, which is right for
//! where a span or a cursor starts, and `remap_span` took one past it as a
//! span's end, so a diagnostic or a token on `é` written `é` marked
//! `\u`. The cursor keeps its documented place: before the character on the
//! escape's `\`, after it anywhere else in the escape.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_analysis::tide::{InjectedQuery, extract_injections, injection_at_offset, remap_span};
use opentide_core::ByteSpan;

/// A CQL query in a double-quoted scalar, `value` its YAML text.
fn cql(value: &str) -> String {
    format!("configurations:\n  crowdstrike:\n    query: \"{value}\"\n")
}

/// The only injection of `source`.
fn query(source: &str) -> InjectedQuery {
    let mut all = extract_injections(source);
    no_repairs();
    assert_eq!(all.len(), 1, "{source}");
    all.remove(0)
}

/// No scalar decoder and no assembly in this process needed a repair
/// (`opentide_analysis::tide::repairs`): a position out of order, a map of
/// the wrong length. Every test here decodes in-order escapes, so it stays
/// zero whatever runs alongside.
fn no_repairs() {
    assert_eq!(
        opentide_analysis::tide::repairs(),
        0,
        "a decoder needed a repair"
    );
}

/// The host span of the first occurrence of `text` in `source`.
fn span_of(source: &str, text: &str) -> ByteSpan {
    let start = source.find(text).unwrap();
    ByteSpan::new(start, start + text.len())
}

/// The inner span of the first occurrence of `text` in the query.
fn inner_of(query: &InjectedQuery, text: &str) -> ByteSpan {
    let start = query.inner.find(text).unwrap();
    ByteSpan::new(start, start + text.len())
}

/// `é` as an `\u` escape, an astral character as a `\U` one (a surrogate
/// pair in UTF-16, four bytes in UTF-8), and a `\x` escape.
const CASES: &[(&str, &str)] = &[
    ("a \\u00e9 b", "é"),
    ("a \\U0001F600 b", "\u{1F600}"),
    ("a \\x41 b", "A"),
    // A short escape: `\L` is U+2028, three bytes from two.
    ("a \\L b", "\u{2028}"),
];

#[test]
fn a_span_on_an_escape_covers_all_of_it() {
    for (value, decoded) in CASES {
        let source = cql(value);
        let q = query(&source);
        let escape = span_of(&source, value.split(' ').nth(1).unwrap());
        let on = inner_of(&q, decoded);
        assert_eq!(remap_span(&q, on), escape, "{value}");
        // From before it to its end, and from it to what follows.
        let before = ByteSpan::new(on.start - 2, on.end);
        assert_eq!(
            remap_span(&q, before),
            ByteSpan::new(escape.start - 2, escape.end),
            "{value}"
        );
        let after = ByteSpan::new(on.start, on.end + 2);
        assert_eq!(
            remap_span(&q, after),
            ByteSpan::new(escape.start, escape.end + 2),
            "{value}"
        );
        // A span inside a character's bytes still ends after its escape.
        assert_eq!(
            remap_span(&q, ByteSpan::new(on.start, on.start + 1)).end,
            escape.end,
            "{value}"
        );
    }
}

#[test]
fn a_span_that_ends_the_query_on_an_escape_covers_all_of_it() {
    for (value, decoded) in CASES {
        let tail = value.split(' ').nth(1).unwrap();
        // The escape alone may be blank (`\L`): a character leads it.
        let source = cql(&format!("a{tail}"));
        let q = query(&source);
        let escape = span_of(&source, tail);
        let len = q.inner.len();
        assert_eq!(*q.inner, format!("a{decoded}"));
        assert_eq!(
            remap_span(&q, ByteSpan::new(0, len)),
            ByteSpan::new(escape.start - 1, escape.end),
            "{value}"
        );
        // An engine's span at the text's end, as "missing `)`" has.
        assert_eq!(
            remap_span(&q, ByteSpan::new(len, len)),
            ByteSpan::new(escape.end, escape.end),
            "{value}"
        );
        assert_eq!(q.host_end(len - 1), Some(escape.end), "{value}");
        assert_eq!(q.host_end(len), None);
    }
}

#[test]
fn a_literal_character_and_a_plain_byte_end_where_they_did() {
    let source = cql("a é b \\\\ c");
    let q = query(&source);
    // Literal `é`: two bytes, each its own source byte.
    let on = inner_of(&q, "é");
    assert_eq!(remap_span(&q, on), span_of(&source, "é"));
    // `\\` decodes to one backslash, whose escape is two bytes.
    let on = inner_of(&q, "\\");
    assert_eq!(remap_span(&q, on), span_of(&source, "\\\\"));
    let on = inner_of(&q, "b");
    assert_eq!(remap_span(&q, on), span_of(&source, "b"));
}

/// How many of an escape's first source bytes the character's bytes map
/// onto: a cursor on them is before the character.
fn mapped(escape: ByteSpan, decoded: &str) -> usize {
    decoded.len().min(escape.end - escape.start)
}

#[test]
fn the_cursor_on_an_escape_is_before_on_its_first_bytes_and_after_on_the_rest() {
    for (value, decoded) in CASES {
        let source = cql(value);
        let escape = span_of(&source, value.split(' ').nth(1).unwrap());
        let q = query(&source);
        let before = inner_of(&q, decoded).start;
        let after = inner_of(&q, decoded).end;
        // `\` and `u` of `\u00e9`: before the character.
        for offset in escape.start..escape.start + mapped(escape, decoded) {
            let (_, at) = injection_at_offset(&source, offset).unwrap();
            assert_eq!(at, before, "{value}: at {offset}");
        }
        // The hex digits: after the character.
        for offset in escape.start + mapped(escape, decoded)..escape.end {
            let (_, at) = injection_at_offset(&source, offset).unwrap();
            assert_eq!(at, after, "{value}: at {offset}");
        }
        // Right after the escape: the next character.
        let (_, at) = injection_at_offset(&source, escape.end).unwrap();
        assert_eq!(at, after, "{value}: after the escape");
    }
    no_repairs();
}

#[test]
fn the_cursor_in_or_after_a_last_escape_is_the_end_of_the_query() {
    for (value, decoded) in CASES {
        let tail = value.split(' ').nth(1).unwrap();
        let source = cql(&format!("a{tail}"));
        let escape = span_of(&source, tail);
        let first = escape.start + mapped(escape, decoded);
        for offset in escape.start..first {
            let (_, at) = injection_at_offset(&source, offset).unwrap();
            assert_eq!(at, 1, "{value}: at {offset}");
        }
        // The hex digits and right after the escape, at the closing quote.
        for offset in first..=escape.end {
            let (_, at) = injection_at_offset(&source, offset).unwrap();
            assert_eq!(at, 1 + decoded.len(), "{value}: at {offset}");
        }
    }
    no_repairs();
}

/// A decomposed HarfangLab YARA rule: its bodies are what an editor
/// highlights, with escapes decoded by the YAML scalar they are written in.
fn harfanglab(strings: &str) -> String {
    format!(
        "name: Rule\nconfigurations:\n  harfanglab:\n    yara:\n      strings: \"{strings}\"\n      condition: $a\n"
    )
}

/// The decomposed YARA injection of `source`.
fn yara(source: &str) -> InjectedQuery {
    let found = extract_injections(source)
        .into_iter()
        .find(|q| q.field_path.last().map(String::as_str) == Some("yara"))
        .unwrap();
    no_repairs();
    found
}

const YARA_ESCAPES: &[(&str, &str)] = &[
    ("\\x41", "A"),
    ("\\u00e9", "é"),
    ("\\U0001F600", "\u{1F600}"),
];

#[test]
fn a_yara_span_on_an_escape_covers_all_of_it() {
    for (escape, decoded) in YARA_ESCAPES {
        let source = harfanglab(&format!("$a = \\\"{escape}\\\""));
        let q = yara(&source);
        assert!(
            q.inner.contains(&format!("$a = \"{decoded}\"")),
            "{}",
            q.inner
        );
        let host = span_of(&source, escape);
        let on = inner_of(&q, decoded);
        assert_eq!(remap_span(&q, on), host, "{escape}");
        // From the string's name through the escape.
        let from = inner_of(&q, "$a");
        assert_eq!(
            remap_span(&q, ByteSpan::new(from.start, on.end)),
            ByteSpan::new(span_of(&source, "$a").start, host.end),
            "{escape}"
        );
    }
}

#[test]
fn a_yara_part_ending_on_an_escape_ends_after_all_of_it() {
    for (escape, decoded) in YARA_ESCAPES {
        let source = harfanglab(&format!("$a = {escape}"));
        let q = yara(&source);
        let host = span_of(&source, escape);
        assert!(
            q.host_spans().iter().any(|s| s.end == host.end),
            "{escape}: {:?}",
            q.host_spans()
        );
        assert_eq!(q.host_end(q.inner.find(decoded).unwrap()), Some(host.end));
    }
}

#[test]
fn a_yara_cursor_in_or_after_the_escape_that_ends_a_line_is_the_line_end() {
    for (escape, decoded) in YARA_ESCAPES {
        let source = harfanglab(&format!("$a = {escape}"));
        let q = yara(&source);
        let host = span_of(&source, escape);
        let end = q.inner.find(decoded).unwrap() + decoded.len();
        let n = decoded.len().min(host.end - host.start);
        // The first bytes: before the character, which an exact byte finds.
        for offset in host.start..host.start + n {
            let (_, at) = injection_at_offset(&source, offset).unwrap();
            assert_eq!(at, end - decoded.len(), "{escape}: at {offset}");
        }
        // The hex digits and right after the escape: the end of the line.
        for offset in host.start + n..=host.end {
            let (found, at) = injection_at_offset(&source, offset).unwrap();
            assert_eq!(found.field_path, q.field_path, "{escape}: at {offset}");
            assert_eq!(at, end, "{escape}: at {offset}");
        }
    }
    no_repairs();
}

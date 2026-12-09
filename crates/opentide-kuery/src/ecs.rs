//! ECS checks for a query that reads ECS indices (the caller decides, with
//! `opentide_ecs::indices_are_ecs`). Kibana turns `field:value` into a
//! `match` query, a wildcard value into `query_string`, and `field < v` into
//! a `range` query; Elasticsearch fails each one when the value cannot be a
//! term of the field's type (`failed to create query`), and a wildcard on a
//! number, date, ip, or boolean field ("Can only use wildcard queries on
//! keyword and text fields").

use crate::check::{field_value, node_span, range, text};
use crate::parser;
use crate::syntax::{SyntaxElement, SyntaxKind as K, SyntaxNode};
use opentide_core::Diagnostic;
use opentide_core::LineIndex;
use opentide_ecs::ValueType;
#[cfg(verus_keep_ghost)]
use opentide_spec::hex_digit;
use rowan::TextRange;
use std::borrow::Cow;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// A literal as Kibana reads it: its text, and whether it holds an
/// unescaped `*` (a wildcard; quoted strings never do).
pub(crate) fn literal(element: &SyntaxElement, source: &str) -> (String, bool) {
    read_literal(element.kind(), text(element.text_range(), source))
}

/// [`literal`] of a token of kind `kind` and text `raw`.
fn read_literal(kind: K, raw: &str) -> (String, bool) {
    if kind == K::QuotedString {
        let inner = raw.get(1..raw.len().saturating_sub(1)).unwrap_or("");
        return (unescape_quoted(inner), false);
    }
    unescape(raw)
}

/// Kibana's reading of a quoted string's body (`QuotedCharacter`): `\t`,
/// `\r`, `\n`, `\uXXXX`, `\\` and `\"` are escapes; a backslash before any
/// other character, or before a `u` without four hex digits, is a backslash,
/// and the character after it is read as itself. Unquoted values read
/// `\x` as `x` for every `x` (`unescape`); quoted ones keep it (#2927).
///
/// Kibana reads each `\uXXXX` as one UTF-16 code unit
/// (`String.fromCharCode`), so a high surrogate then a low one is one
/// character (`\uD83D\uDE00` is 😀). A lone surrogate, which a Rust string
/// cannot hold, is kept as written, its backslash included.
fn unescape_quoted(inner: &str) -> String {
    let mut out = String::with_capacity(inner.len());
    let mut rest = inner;
    while let Some(c) = rest.chars().next() {
        rest = rest.get(c.len_utf8()..).unwrap_or_default();
        if c != '\\' {
            out.push(c);
            continue;
        }
        let decoded = match rest.chars().next() {
            Some('t') => Some(('\t', 1)),
            Some('r') => Some(('\r', 1)),
            Some('n') => Some(('\n', 1)),
            Some('\\') => Some(('\\', 1)),
            Some('"') => Some(('"', 1)),
            Some('u') => rest.get(1..5).and_then(hex_quad).and_then(|unit| {
                char::from_u32(unit).map(|ch| (ch, 5)).or_else(|| {
                    // A high surrogate, then `\u` and a low one: one
                    // character (review of #3194).
                    let low = rest
                        .get(5..7)
                        .filter(|escape| *escape == "\\u")
                        .and_then(|_| rest.get(7..11))
                        .and_then(hex_quad)?;
                    surrogate_pair(unit, low).map(|ch| (ch, 11))
                })
            }),
            _ => None,
        };
        match decoded {
            Some((ch, used)) => {
                out.push(ch);
                rest = rest.get(used..).unwrap_or_default();
            }
            None => out.push('\\'),
        }
    }
    out
}

/// Kibana's escapes: `\t`, `\r`, `\n`, `\uXXXX`, and a backslash before any
/// other character keeps that character (`\*`, `\:`, `\and`). A surrogate
/// pair of `\uXXXX` is one character, as in quotes, and a lone surrogate,
/// which a Rust string cannot hold, is kept as written (`\uD83D`), as in
/// quotes. Any other `\u` that decodes to no character (`\u+041`, `\u41`)
/// reads as the four characters after it.
fn unescape(raw: &str) -> (String, bool) {
    let mut out = String::with_capacity(raw.len());
    let mut wildcard = false;
    let mut chars = raw.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\\' => match chars.next() {
                Some('t') => out.push('\t'),
                Some('r') => out.push('\r'),
                Some('n') => out.push('\n'),
                Some('u') => {
                    let hex: String = chars.by_ref().take(4).collect();
                    // Four hex digits, and nothing else (`hex_quad`, #2640):
                    // `from_str_radix` alone takes a sign, and read `\u+041`
                    // as `A` (#2592). A high surrogate joins the low one of
                    // a `\u` right after it (review of #3194).
                    let decoded = hex_quad(&hex).and_then(|unit| {
                        char::from_u32(unit).or_else(|| {
                            let mut ahead = chars.clone();
                            if ahead.next() != Some('\\') || ahead.next() != Some('u') {
                                return None;
                            }
                            let low: String = ahead.by_ref().take(4).collect();
                            let ch = surrogate_pair(unit, hex_quad(&low)?)?;
                            chars = ahead;
                            Some(ch)
                        })
                    });
                    match decoded {
                        Some(ch) => out.push(ch),
                        // Four hex digits and no character: a lone
                        // surrogate, kept as written, as in quotes.
                        None if hex_quad(&hex).is_some() => {
                            out.push_str("\\u");
                            out.push_str(&hex);
                        }
                        None => out.push_str(&hex),
                    }
                }
                Some(other) => out.push(other),
                None => {}
            },
            '*' => {
                wildcard = true;
                out.push('*');
            }
            _ => out.push(c),
        }
    }
    (out, wildcard)
}

/// The character the UTF-16 surrogate pair `high`, `low` stands for, as
/// JavaScript joins two code units: `high` in `D800..=DBFF` and `low` in
/// `DC00..=DFFF`; `None` for any other two.
fn surrogate_pair(high: u32, low: u32) -> Option<char> {
    if !(0xD800..=0xDBFF).contains(&high) || !(0xDC00..=0xDFFF).contains(&low) {
        return None;
    }
    char::from_u32(0x1_0000 + ((high - 0xD800) << 10) + (low - 0xDC00))
}

verus! {

/// What `\uXXXX` decodes: four bytes, each a hex digit, and their value;
/// `None` for anything else.
pub(crate) open spec fn quad_value(s: Seq<u8>) -> Option<nat> {
    if s.len() == 4 && hex_digit(s[0]) is Some && hex_digit(s[1]) is Some && hex_digit(s[2]) is Some
        && hex_digit(s[3]) is Some {
        Some(
            4096 * (hex_digit(s[0])->0 as nat) + 256 * (hex_digit(s[1])->0 as nat) + 16 * (hex_digit(
                s[2],
            )->0 as nat) + (hex_digit(s[3])->0 as nat),
        )
    } else {
        None
    }
}

/// The value of the hex digit `b`.
fn nibble(b: u8) -> (r: Option<u32>)
    ensures
        r matches Some(v) ==> v < 16 && hex_digit(b) == Some(v as u8),
        r is None ==> hex_digit(b) is None,
{
    match b {
        b'0'..=b'9' => Some(u32::from(b - b'0')),
        b'a'..=b'f' => Some(u32::from(b - b'a') + 10),
        b'A'..=b'F' => Some(u32::from(b - b'A') + 10),
        _ => None,
    }
}

/// The code point of a `\uXXXX` escape's four characters.
///
/// Proved (#2640): `Some` exactly when `hex` is four hex digits
/// (`quad_value`), with their value; a sign, a space or fewer digits is
/// `None`.
fn hex_quad(hex: &str) -> (r: Option<u32>)
    ensures
        r matches Some(v) ==> quad_value(hex.spec_bytes()) == Some(v as nat),
        r is None ==> quad_value(hex.spec_bytes()) is None,
{
    let bytes = hex.as_bytes();
    if bytes.len() != 4 {
        return None;
    }
    let (Some(first), Some(second), Some(third), Some(fourth)) = (
        nibble(bytes[0]),
        nibble(bytes[1]),
        nibble(bytes[2]),
        nibble(bytes[3]),
    ) else {
        return None;
    };
    Some(4096 * first + 256 * second + 16 * third + fourth)
}

} // verus!

/// A field's name as Kibana reads it: its literal, escapes decoded
/// ([`literal`]), a wildcard (`event.*`) kept. An unquoted name is trimmed
/// after decoding (`UnquotedLiteral` ends in `trim()`, so `host.name\t` is
/// `host.name`, with JavaScript's white space: [`js_white_space`]); a
/// quoted one keeps its spaces (`QuotedString` has no
/// `trim()`: `" process.name"` names no ECS field). The one reading of a
/// field name for the checks and completion (review of #3194: a quoted name
/// was taken with its quotes stripped and its escapes left in).
///
/// A name with no `\` has no escape to decode: it is the source's own text,
/// borrowed, and only a name with an escape allocates. The literal is found
/// on the green tree, whose children are read in place: a cursor element
/// (`children_with_tokens`) is an allocation of its own. Range checks read
/// a name on every range node, and the allocation budget holds them to it.
pub(crate) fn field_text<'a>(node: &SyntaxNode, source: &'a str) -> Option<(Cow<'a, str>, bool)> {
    let mut at = node.text_range().start();
    let mut inner = None;
    for child in node.green().children() {
        let kind = K::from_raw(child.kind());
        if kind != K::Whitespace {
            inner = Some((kind, TextRange::at(at, child.text_len())));
            break;
        }
        at += child.text_len();
    }
    let (kind, span) = inner?;
    let quoted = kind == K::QuotedString;
    let raw = text(span, source);
    if !raw.contains('\\') {
        // What `literal` reads with no escape: a quoted body as it is (no
        // wildcard), an unquoted text with `*` its wildcard.
        if quoted {
            let body = raw.get(1..raw.len().saturating_sub(1)).unwrap_or("");
            return Some((Cow::Borrowed(body), false));
        }
        return Some((
            Cow::Borrowed(raw.trim_matches(js_white_space)),
            raw.contains('*'),
        ));
    }
    let (mut name, wildcard) = read_literal(kind, raw);
    if !quoted {
        // Trimmed in place: no second string.
        name.truncate(name.trim_end_matches(js_white_space).len());
        let lead = name.len() - name.trim_start_matches(js_white_space).len();
        name.drain(..lead);
    }
    Some((Cow::Owned(name), wildcard))
}

/// Whether JavaScript's `String.prototype.trim` strips `c` (its
/// `WhiteSpace` and `LineTerminator`): Unicode's `White_Space`, which Rust's
/// `trim` strips, but for U+0085 (NEXT LINE), and with U+FEFF (the byte
/// order mark). Kibana trims an unquoted literal with it (review of #3218).
fn js_white_space(c: char) -> bool {
    (c.is_whitespace() && c != '\u{85}') || c == '\u{feff}'
}

/// The field a `field` node names, unless it is a pattern (`file.hash.*`).
fn field_name<'a>(node: &SyntaxNode, source: &'a str) -> Option<Cow<'a, str>> {
    let (name, wildcard) = field_text(node, source)?;
    (!wildcard && !name.is_empty() && !name.contains('*')).then_some(name)
}

/// Literal values under a `field:` value, through `( ... )` lists.
fn literals(element: SyntaxElement, out: &mut Vec<SyntaxElement>) {
    match element.kind() {
        K::QuotedString | K::UnquotedLiteral => out.push(element),
        _ => {
            if let Some(node) = element.as_node() {
                for child in node.children_with_tokens() {
                    literals(child, out);
                }
            }
        }
    }
}

/// `ecs_type_mismatch` and `ecs_unknown_field` for a query whose indices hold
/// ECS documents. Fields inside a nested query (`a:{ b:c }`) are relative to
/// their parent and are not checked. A query that does not parse gets none.
pub fn ecs_diagnostics(source: &str) -> Vec<Diagnostic> {
    let parsed = parser::parse_memo(source);
    let (root, parse) = &*parsed;
    if !parse.errors.is_empty() {
        return Vec::new();
    }
    let lines = LineIndex::new(source);
    let mut out = Vec::new();
    for node in root.descendants() {
        let kind = node.kind();
        if !matches!(kind, K::FieldValueExpression | K::RangeExpression)
            || node.ancestors().any(|a| a.kind() == K::NestedQuery)
        {
            continue;
        }
        let Some(field) = node.children().find(|c| c.kind() == K::Field) else {
            continue;
        };
        let Some(name) = field_name(&field, source) else {
            continue;
        };
        if let Some(d) = opentide_ecs::unknown_field_diagnostic(&name, || {
            range(&lines, node_span(field.text_range()))
        }) {
            out.push(d);
            continue;
        }
        let Some((value_type, type_name)) = opentide_ecs::field_type(&name) else {
            continue;
        };
        let value = if kind == K::FieldValueExpression {
            field_value(&node)
        } else {
            node.children_with_tokens()
                .skip_while(|e| !matches!(e.kind(), K::Lt | K::Lte | K::Gt | K::Gte))
                .skip(1)
                .find(|e| e.kind() != K::Whitespace)
        };
        let Some(value) = value else {
            continue;
        };
        let mut values = Vec::new();
        literals(value, &mut values);
        for v in values {
            let (value_text, wildcard) = literal(&v, source);
            let at = || range(&lines, node_span(v.text_range()));
            if kind == K::FieldValueExpression && wildcard {
                // `field:*` asks whether the field exists.
                if value_text.trim() == "*" || value_type == ValueType::String {
                    continue;
                }
                out.push(opentide_ecs::type_mismatch(
                    &name,
                    type_name,
                    "a wildcard",
                    at(),
                ));
                continue;
            }
            // A range compares dates in any format Kibana sends; only
            // numbers and addresses are checked there.
            if kind == K::RangeExpression
                && !matches!(value_type, ValueType::Numeric | ValueType::Ip)
            {
                continue;
            }
            if let Some(problem) = opentide_ecs::value_problem(value_type, &value_text) {
                out.push(opentide_ecs::type_mismatch(
                    &name,
                    type_name,
                    &format!("the value `{}`, which {problem},", value_text.trim()),
                    at(),
                ));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_core::{Severity, codes};

    /// A field name with no escape is the source's text, borrowed: the range
    /// check reads one for every range node (the allocation budget, #2927).
    /// One with an escape is decoded, and trimmed only when unquoted.
    #[test]
    fn a_field_name_without_escapes_is_borrowed() {
        let read = |source: &str| {
            let parsed = parser::parse_memo(source);
            let (root, _) = &*parsed;
            let field = root.descendants().find(|n| n.kind() == K::Field).unwrap();
            field_text(&field, source).map(|(name, wildcard)| {
                (
                    matches!(name, Cow::Borrowed(_)),
                    name.into_owned(),
                    wildcard,
                )
            })
        };
        assert_eq!(
            read("process.name >= 10"),
            Some((true, "process.name".into(), false))
        );
        assert_eq!(read("event.* : x"), Some((true, "event.*".into(), true)));
        assert_eq!(read(r#"" a.b " : x"#), Some((true, " a.b ".into(), false)));
        assert_eq!(
            read(r#""a\u002Eb" : x"#),
            Some((false, "a.b".into(), false))
        );
        assert_eq!(read(r"a\u002Eb\t : x"), Some((false, "a.b".into(), false)));
        assert_eq!(read(r"a\*b : x"), Some((false, "a*b".into(), false)));
        // JavaScript's `trim`, not Rust's: U+0085 is kept, U+FEFF stripped.
        assert_eq!(
            read(r"a.b\u0085 : x"),
            Some((false, "a.b\u{85}".into(), false))
        );
        assert_eq!(read(r"a.b\uFEFF : x"), Some((false, "a.b".into(), false)));
    }

    fn found(query: &str) -> Vec<(String, Severity)> {
        ecs_diagnostics(query)
            .into_iter()
            .map(|d| (d.code, d.severity))
            .collect()
    }

    fn mismatch(query: &str) -> bool {
        found(query)
            .iter()
            .any(|(c, s)| c == codes::ECS_TYPE_MISMATCH && *s == Severity::Error)
    }

    #[test]
    fn wildcards_and_values_the_type_cannot_take() {
        assert!(mismatch("source.ip: 10.*"));
        assert!(mismatch("process.pid: 12*"));
        assert!(mismatch("@timestamp: 2024*"));
        assert!(mismatch("source.ip: abc"));
        assert!(mismatch("source.port: \"http\""));
        assert!(mismatch("process.interactive: maybe"));
        assert!(mismatch("source.port >= abc"));
        assert!(mismatch(
            "host.name: x and destination.ip:(10.0.0.1 or 192.168.*)"
        ));
    }

    #[test]
    fn what_elasticsearch_accepts() {
        for query in [
            "source.ip: *",
            "source.ip:(* and not (127.0.0.1 or \"::1\"))",
            "destination.ip:(10.0.0.0/8 or 172.16.0.0/12 or \"FE80::/10\")",
            "source.ip >= 10.0.0.0",
            "process.pid: 4624",
            "process.pid: \"4624\"",
            "process.name: cmd*",
            "process.command_line.text: *powershell*",
            "@timestamp >= now-1d",
            "@timestamp: 2024-01-01",
            "process.interactive: true",
            "file.hash.*: *",
            "user:{ name: x* }",
            "winlog.event_id: 4*",
            "process.name: \\*",
        ] {
            assert!(found(query).is_empty(), "{query}: {:?}", found(query));
        }
    }

    /// `\uXXXX` takes four hex digits: `\u+041` was read as `A`, as `from_str_radix`
    /// takes a sign (#2592).
    #[test]
    fn a_unicode_escape_takes_four_hex_digits() {
        // Inside quotes Kibana keeps a backslash it reads no escape in
        // (#2927): `"a\:b"` is `a\:b`, where `a\:b` unquoted is `a:b`.
        for (body, value) in [
            (r"a\:b", r"a\:b"),
            (r"a\*b", r"a\*b"),
            (r"a\tb", "a\tb"),
            (r"\r\n", "\r\n"),
            (r#"a\"b"#, "a\"b"),
            (r"a\\b", r"a\b"),
            (r"a\\:b", r"a\:b"),
            (r"a\\\:b", r"a\\:b"),
            (r"\u0041\u00e9", "Aé"),
            (r"\u+041", r"\u+041"),
            (r"\u41", r"\u41"),
            (r"é\😀", r"é\😀"),
            (r"end\", r"end\"),
            ("", ""),
            // A UTF-16 surrogate pair is one character, as JavaScript joins
            // the two code units Kibana reads (review of #3194). A lone
            // surrogate, which a Rust string cannot hold, stays as written.
            (r"\uD83D\uDE00", "😀"),
            (r"a\ud83d\ude00b", "a😀b"),
            (r"\uD83D", r"\uD83D"),
            (r"\uD83Dx", r"\uD83Dx"),
            (r"\uDE00\uD83D", r"\uDE00\uD83D"),
            (r"\uD83D\uD83D\uDE00", "\\uD83D😀"),
            (r"\uD83D\u0041", r"\uD83DA"),
            (r"\uD83D\uDE0", r"\uD83D\uDE0"),
        ] {
            assert_eq!(unescape_quoted(body), value, "{body:?}");
        }
        // Unquoted, the same pair; a lone surrogate is kept as written, as in
        // quotes. Any other `\u` that decodes to no character reads as the
        // four characters after it.
        assert_eq!(unescape(r"\uD83D\uDE00").0, "😀");
        assert_eq!(unescape(r"a\ud83d\ude00b").0, "a😀b");
        assert_eq!(unescape(r"\uD83D").0, r"\uD83D");
        assert_eq!(unescape(r"\uD83D\u0041").0, r"\uD83DA");
        assert_eq!(unescape(r"\uDE00\uD83D").0, r"\uDE00\uD83D");
        assert_eq!(unescape(r"a\:b").0, "a:b");
        assert_eq!(unescape(r"\u0041\u00e9").0, "Aé");
        assert_eq!(unescape(r"\u+041").0, "+041");
        assert_eq!(unescape(r"x\u-041").0, "x-041");
        assert_eq!(unescape(r"\u41").0, "41");
        assert_eq!(unescape(r"\u 041").0, " 041");
        assert_eq!(unescape(r"\u00fF").0, "ÿ");
        assert_eq!(hex_quad("+041"), None);
        assert_eq!(hex_quad("aBcD"), Some(0xabcd));
        assert_eq!(hex_quad("é1"), None);
        assert!(!mismatch(r"source.ip: 10.0.0.\u0031"));
        assert!(mismatch(r"source.ip: 10.0.0.\u0031x"));
    }

    #[test]
    fn near_misses_warn() {
        let d = ecs_diagnostics("process.nmae: cmd.exe");
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].code, codes::ECS_UNKNOWN_FIELD);
        assert_eq!(d[0].severity, Severity::Warning);
        assert_eq!(d[0].suggestion.as_deref(), Some("process.name"));
        assert!(ecs_diagnostics("process.my_field: x and labels.team: y").is_empty());
    }
}

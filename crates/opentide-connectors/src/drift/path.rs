//! The paths of `opentide drift` (specifications `specs/drift.md`, *Paths*):
//! how a difference's `path`, a profile's patterns (`server`, `default`,
//! `durations`, `sets`, `secrets`) and a policy's `fields` are written and
//! matched.
//!
//! - A path is the sequence of member keys and list indexes from the body's
//!   root: keys joined by `.`, an index written `[n]` after its list
//!   (`queries[0].query`).
//! - A key containing `.`, `[`, `]`, `*` or `\` is written with each such
//!   character preceded by `\`, so two different sequences never print the same
//!   path ([`join`] is injective) and a path reads back as exactly one
//!   sequence ([`split`] inverts it). An empty key is written `\e`, which no
//!   other key can be, so it is not mistaken for the root (the empty path).
//! - In a pattern, `[]` matches any one index and an unescaped `*` any one
//!   key; `\*` is the literal character. A pattern [`fn@matches`] a path of the
//!   same length segment by segment, and [`covers`] a path when it matches
//!   the path or one of its prefixes.
//!
//! The module is plain Rust over text and bytes and holds no JSON: redaction
//! depends on it, and a proof is written against it (#2587).

/// One segment of a path: a member key or a list index.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Segment {
    /// A member key.
    Key(String),
    /// A list index.
    Index(usize),
}

/// One segment of a pattern.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PatSeg {
    /// A literal member key.
    Key(String),
    /// `*`: any one key.
    AnyKey,
    /// `[]`: any one index.
    AnyIndex,
    /// A literal list index.
    Index(usize),
}

/// Whether `byte` is written with a `\` before it in a key.
fn is_special(byte: u8) -> bool {
    byte == b'.' || byte == b'[' || byte == b']' || byte == b'*' || byte == b'\\'
}

/// The bytes of `bytes` as text; they came from text with ASCII bytes
/// removed or added, so they are UTF-8, and the empty text stands in if not.
fn text_of(bytes: Vec<u8>) -> String {
    String::from_utf8(bytes).unwrap_or_default()
}

/// `key` as one segment: each special character preceded by `\`, and an empty
/// key written `\e`.
pub fn escape(key: &str) -> String {
    let bytes = key.as_bytes();
    if bytes.is_empty() {
        return "\\e".to_owned();
    }
    let mut out = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        let byte = bytes[at];
        if is_special(byte) {
            out.push(b'\\');
        }
        out.push(byte);
        at += 1;
    }
    text_of(out)
}

/// The path of `segments`: keys joined by `.`, an index written `[n]` after
/// its list, each special character of a key escaped. The root, no segments,
/// is the empty path.
pub fn join(segments: &[Segment]) -> String {
    let mut out = String::new();
    let mut at = 0;
    while at < segments.len() {
        match &segments[at] {
            Segment::Key(key) => {
                if at > 0 {
                    out.push('.');
                }
                out.push_str(&escape(key));
            }
            Segment::Index(index) => {
                out.push('[');
                out.push_str(&index.to_string());
                out.push(']');
            }
        }
        at += 1;
    }
    out
}

/// The index in `digits` (a decimal without a leading zero), or `None`.
fn index_of(digits: &[u8]) -> Option<usize> {
    if digits.is_empty() || (digits[0] == b'0' && digits.len() > 1) {
        return None;
    }
    let mut value: usize = 0;
    let mut at = 0;
    while at < digits.len() {
        let digit = digits[at];
        if !digit.is_ascii_digit() {
            return None;
        }
        value = value
            .checked_mul(10)?
            .checked_add(usize::from(digit - b'0'))?;
        at += 1;
    }
    Some(value)
}

/// The key segment of `bytes` from `start`: its end (at a `.`, a `[` or the
/// end of the text) and the segment, or `None` when it is not one.
fn key_at(bytes: &[u8], start: usize) -> Option<(usize, PatSeg)> {
    let mut at = start;
    let mut key = Vec::new();
    let mut units = 0;
    let mut empty_marker = false;
    let mut star = false;
    while at < bytes.len() && bytes[at] != b'.' && bytes[at] != b'[' {
        let byte = bytes[at];
        if byte == b'\\' {
            let next = *bytes.get(at + 1)?;
            if is_special(next) {
                key.push(next);
            } else if next == b'e' {
                empty_marker = true;
            } else {
                return None;
            }
            at += 2;
        } else if byte == b']' {
            return None;
        } else {
            if byte == b'*' {
                star = true;
            }
            key.push(byte);
            at += 1;
        }
        units += 1;
    }
    let seg = if empty_marker {
        if units != 1 {
            return None;
        }
        PatSeg::Key(String::new())
    } else if star {
        // An unescaped `*` is a key by itself.
        if units != 1 || key != b"*" {
            return None;
        }
        PatSeg::AnyKey
    } else if units == 0 {
        return None;
    } else {
        PatSeg::Key(text_of(key))
    };
    Some((at, seg))
}

/// `text` as pattern segments, wildcards included, or `None` when it is not
/// one.
fn parse(text: &str) -> Option<Vec<PatSeg>> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    if bytes.is_empty() {
        return Some(out);
    }
    let mut at = 0;
    loop {
        if bytes[at] == b'[' {
            let start = at + 1;
            let mut end = start;
            while end < bytes.len() && bytes[end] != b']' {
                end += 1;
            }
            if end >= bytes.len() {
                return None;
            }
            if end == start {
                out.push(PatSeg::AnyIndex);
            } else {
                out.push(PatSeg::Index(index_of(&bytes[start..end])?));
            }
            at = end + 1;
        } else {
            let (end, seg) = key_at(bytes, at)?;
            out.push(seg);
            at = end;
        }
        if at >= bytes.len() {
            return Some(out);
        }
        if bytes[at] == b'.' {
            at += 1;
            // A key follows a `.`.
            if at >= bytes.len() || bytes[at] == b'[' {
                return None;
            }
        } else if bytes[at] != b'[' {
            return None;
        }
    }
}

/// `path` as its segments, or `None` when it is not a path: an empty
/// segment, a bad escape, an unclosed or malformed index, a key after an index
/// with no `.`, a wildcard. The root, the empty path, is no segments.
pub fn split(path: &str) -> Option<Vec<Segment>> {
    let parsed = parse(path)?;
    let mut out = Vec::new();
    let mut at = 0;
    while at < parsed.len() {
        match &parsed[at] {
            PatSeg::Key(key) => out.push(Segment::Key(key.clone())),
            PatSeg::Index(index) => out.push(Segment::Index(*index)),
            PatSeg::AnyKey | PatSeg::AnyIndex => return None,
        }
        at += 1;
    }
    Some(out)
}

/// `pattern` as its segments: `[]` is any index and an unescaped `*` alone is
/// any key; `\*` is the literal key. `None` when it is not a pattern.
pub fn parse_pattern(pattern: &str) -> Option<Vec<PatSeg>> {
    parse(pattern)
}

/// Whether the pattern segment `pattern` matches the path segment `path`.
fn seg_matches(pattern: &PatSeg, path: &Segment) -> bool {
    match (pattern, path) {
        (PatSeg::Key(a), Segment::Key(b)) => a == b,
        (PatSeg::Index(a), Segment::Index(b)) => a == b,
        (PatSeg::AnyKey, Segment::Key(_)) | (PatSeg::AnyIndex, Segment::Index(_)) => true,
        _ => false,
    }
}

/// Whether `pattern`'s segments match, one by one, the first of `path`'s.
fn prefix_matches(pattern: &[PatSeg], path: &[Segment]) -> bool {
    if pattern.len() > path.len() {
        return false;
    }
    let mut at = 0;
    while at < pattern.len() {
        if !seg_matches(&pattern[at], &path[at]) {
            return false;
        }
        at += 1;
    }
    true
}

/// Whether `pattern` matches `path`: the same number of segments, each
/// matching.
pub fn matches(pattern: &[PatSeg], path: &[Segment]) -> bool {
    pattern.len() == path.len() && prefix_matches(pattern, path)
}

/// Whether `pattern` covers `path`: it matches `path` or one of its prefixes,
/// so a pattern for a member covers everything below it.
pub fn covers(pattern: &[PatSeg], path: &[Segment]) -> bool {
    prefix_matches(pattern, path)
}

/// Whether the pattern text `pattern` matches `path`; text that is not a
/// pattern matches nothing.
pub fn matches_text(pattern: &str, path: &[Segment]) -> bool {
    parse_pattern(pattern).is_some_and(|pattern| matches(&pattern, path))
}

/// Whether the pattern text `pattern` covers `path`; text that is not a
/// pattern covers nothing.
pub fn covers_text(pattern: &str, path: &[Segment]) -> bool {
    parse_pattern(pattern).is_some_and(|pattern| covers(&pattern, path))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(text: &str) -> Segment {
        Segment::Key(text.to_owned())
    }

    fn pat(text: &str) -> Vec<PatSeg> {
        parse_pattern(text).unwrap_or_else(|| panic!("not a pattern: {text:?}"))
    }

    fn path(text: &str) -> Vec<Segment> {
        split(text).unwrap_or_else(|| panic!("not a path: {text:?}"))
    }

    #[test]
    fn a_path_is_keys_joined_by_dots_and_indexes_after_their_list() {
        let segments = [
            key("queries"),
            Segment::Index(0),
            key("query"),
            Segment::Index(12),
        ];
        assert_eq!(join(&segments), "queries[0].query[12]");
        assert_eq!(split("queries[0].query[12]"), Some(segments.to_vec()));
        assert_eq!(
            join(&[key("properties"), key("enabled")]),
            "properties.enabled"
        );
        assert_eq!(join(&[key("properties")]), "properties");
        assert_eq!(join(&[]), "");
        assert_eq!(split(""), Some(Vec::new()));
        assert_eq!(join(&[Segment::Index(3)]), "[3]");
        assert_eq!(split("[3]"), Some(vec![Segment::Index(3)]));
        assert_eq!(
            split("a[1][2].b"),
            Some(vec![
                key("a"),
                Segment::Index(1),
                Segment::Index(2),
                key("b")
            ])
        );
        assert_eq!(
            join(&[key("a"), Segment::Index(1), Segment::Index(2), key("b")]),
            "a[1][2].b"
        );
    }

    #[test]
    fn a_key_holding_a_special_character_is_escaped() {
        assert_eq!(escape("a.b"), "a\\.b");
        assert_eq!(escape("a[0]"), "a\\[0\\]");
        assert_eq!(escape("*"), "\\*");
        assert_eq!(escape("a\\b"), "a\\\\b");
        assert_eq!(escape("é.ü"), "é\\.ü");
        assert_eq!(escape(""), "\\e");
        assert_eq!(escape("e"), "e");
        assert_eq!(escape("plain_key-1"), "plain_key-1");
        assert_eq!(
            join(&[key("a.b"), key("c*"), Segment::Index(1)]),
            "a\\.b.c\\*[1]"
        );
        assert_eq!(join(&[key("a"), key("")]), "a.\\e");
    }

    /// Every key over the special characters, `e` and a letter, up to three
    /// characters, and the empty key.
    fn keys() -> Vec<String> {
        let alphabet = [".", "[", "]", "*", "\\", "e", "a"];
        let mut all = vec![String::new()];
        let mut layer = vec![String::new()];
        for _ in 0..3 {
            let mut next = Vec::new();
            for prefix in &layer {
                for letter in alphabet {
                    next.push(format!("{prefix}{letter}"));
                }
            }
            all.extend(next.iter().cloned());
            layer = next;
        }
        all
    }

    #[test]
    fn split_reads_back_what_join_wrote() {
        let keys = keys();
        for first in &keys {
            let one = vec![key(first)];
            assert_eq!(split(&join(&one)), Some(one.clone()), "{first:?}");
        }
        for first in keys.iter().step_by(7) {
            for second in keys.iter().step_by(5) {
                for segments in [
                    vec![key(first), key(second)],
                    vec![key(first), Segment::Index(7), key(second)],
                    vec![
                        Segment::Index(0),
                        key(first),
                        Segment::Index(10),
                        Segment::Index(2),
                    ],
                ] {
                    assert_eq!(
                        split(&join(&segments)),
                        Some(segments.clone()),
                        "{segments:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn join_is_injective() {
        let keys = keys();
        let mut seen = std::collections::BTreeMap::new();
        for first in &keys {
            let one = vec![key(first)];
            assert_eq!(seen.insert(join(&one), one.clone()), None, "{first:?}");
        }
        for first in keys.iter().step_by(3) {
            for second in keys.iter().step_by(3) {
                let two = vec![key(first), key(second)];
                let text = join(&two);
                assert_eq!(seen.insert(text.clone(), two.clone()), None, "{text}");
            }
        }
        // The cases that would collide without the escapes.
        assert_ne!(join(&[key("a.b")]), join(&[key("a"), key("b")]));
        assert_ne!(join(&[key("a[0]")]), join(&[key("a"), Segment::Index(0)]));
        assert_ne!(join(&[key("")]), join(&[]));
        assert_ne!(join(&[key("a"), key("")]), join(&[key("a")]));
    }

    #[test]
    fn text_that_is_not_a_path_does_not_split() {
        for bad in [
            ".",
            "a.",
            ".a",
            "a..b",
            "a.[0]",
            "[",
            "[0",
            "[x]",
            "[01]",
            "[-1]",
            "a]",
            "a\\",
            "a\\x",
            "a*b",
            "**",
            "a[0]b",
            "\\ea",
            "a\\e",
            "[99999999999999999999999]",
            // A wildcard is a pattern's, not a path's.
            "*",
            "[]",
            "a.*",
            "a[]",
        ] {
            assert_eq!(split(bad), None, "{bad:?}");
        }
        // Patterns share the grammar but for the wildcards.
        for bad in [".", "a.", "a..b", "[", "[x]", "a*b", "**", "a\\x"] {
            assert_eq!(parse_pattern(bad), None, "{bad:?}");
        }
    }

    #[test]
    fn a_pattern_is_its_segments_with_wildcards() {
        assert_eq!(
            parse_pattern("actions[].params"),
            Some(vec![
                PatSeg::Key("actions".into()),
                PatSeg::AnyIndex,
                PatSeg::Key("params".into())
            ])
        );
        assert_eq!(
            parse_pattern("action.*"),
            Some(vec![PatSeg::Key("action".into()), PatSeg::AnyKey])
        );
        assert_eq!(parse_pattern("\\*"), Some(vec![PatSeg::Key("*".into())]));
        assert_eq!(
            parse_pattern("a[2]"),
            Some(vec![PatSeg::Key("a".into()), PatSeg::Index(2)])
        );
        assert_eq!(parse_pattern(""), Some(Vec::new()));
        assert_eq!(
            parse_pattern("a\\.b"),
            Some(vec![PatSeg::Key("a.b".into())])
        );
    }

    #[test]
    fn a_pattern_matches_segment_by_segment() {
        let yes = |p: &str, q: &str| assert!(matches(&pat(p), &path(q)), "{p} {q}");
        let no = |p: &str, q: &str| assert!(!matches(&pat(p), &path(q)), "{p} {q}");
        yes("properties.enabled", "properties.enabled");
        yes("actions[].params", "actions[0].params");
        yes("actions[].params", "actions[17].params");
        yes("action.*", "action.email");
        yes("*", "anything");
        yes("[]", "[4]");
        yes("a[2]", "a[2]");
        yes("", "");
        no("a[2]", "a[3]");
        no("actions[].params", "actions[0].params.token");
        no("actions[].params", "actions[0]");
        no("action.*", "action");
        no("action.*", "action.a.b");
        no("a", "b");
        // `*` is a key, `[]` an index: neither matches the other.
        no("*", "[0]");
        no("[]", "a");
        // A key holding the characters, escaped, matches only itself and `*`.
        yes("a\\.b", "a\\.b");
        no("a\\.b", "a.b");
        yes("*", "a\\.b");
        yes("\\*", "\\*");
        no("\\*", "x");
        no("*", "x.y");
    }

    #[test]
    fn a_pattern_covers_its_path_and_everything_below_it() {
        let yes = |p: &str, q: &str| assert!(covers(&pat(p), &path(q)), "{p} {q}");
        let no = |p: &str, q: &str| assert!(!covers(&pat(p), &path(q)), "{p} {q}");
        yes("message", "message");
        yes("actions[].params", "actions[0].params");
        yes("actions[].params", "actions[0].params.token.value");
        yes("queries", "queries[0].query");
        yes("", "anything");
        yes("action.*", "action.email.to");
        no("action.*", "action");
        no("actions[].params", "actions[0].param");
        no("actions[].params", "actions[0]");
        no("a.b", "a");
        no("message", "messages");
        // A secret under a key holding a `.` stays covered: the key is one
        // segment, not two.
        yes("a\\.b", "a\\.b.token");
        no("a.b", "a\\.b");
        no("a\\.b", "a.b");
        yes("*", "a\\.b.token");
    }

    #[test]
    fn the_text_forms_read_a_pattern_and_match_nothing_when_it_is_not_one() {
        let here = path("a.b");
        assert!(matches_text("a.b", &here));
        assert!(!matches_text("a", &here));
        assert!(covers_text("a", &here));
        assert!(!matches_text("a..b", &here));
        assert!(!covers_text("a..b", &here));
    }
}

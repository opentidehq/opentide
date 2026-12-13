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

/// One segment of a path or of a pattern.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Seg {
    /// A member key.
    Key(String),
    /// A list index.
    Index(u64),
    /// `*` in a pattern: any one key.
    AnyKey,
    /// `[]` in a pattern: any one index.
    AnyIndex,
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

/// The path of the member `key` of the object at `parent` (the root is the
/// empty path).
pub fn join(parent: &str, key: &str) -> String {
    if parent.is_empty() {
        escape(key)
    } else {
        let mut out = parent.to_owned();
        out.push('.');
        out.push_str(&escape(key));
        out
    }
}

/// The path of item `index` of the list at `parent`.
pub fn join_index(parent: &str, index: u64) -> String {
    let mut out = parent.to_owned();
    out.push('[');
    out.push_str(&index.to_string());
    out.push(']');
    out
}

/// The index in `digits` (a decimal without a leading zero), or `None`.
fn index_of(digits: &[u8]) -> Option<u64> {
    if digits.is_empty() || (digits[0] == b'0' && digits.len() > 1) {
        return None;
    }
    let mut value: u64 = 0;
    let mut at = 0;
    while at < digits.len() {
        let digit = digits[at];
        if !digit.is_ascii_digit() {
            return None;
        }
        value = value
            .checked_mul(10)?
            .checked_add(u64::from(digit - b'0'))?;
        at += 1;
    }
    Some(value)
}

/// The key segment of `bytes` from `start`: its end (at a `.`, a `[` or the
/// end of the text) and the segment, or `None` when it is not one.
fn key_at(bytes: &[u8], start: usize) -> Option<(usize, Seg)> {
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
        Seg::Key(String::new())
    } else if star {
        // An unescaped `*` is a key by itself.
        if units != 1 || key != b"*" {
            return None;
        }
        Seg::AnyKey
    } else if units == 0 {
        return None;
    } else {
        Seg::Key(text_of(key))
    };
    Some((at, seg))
}

/// `path` as its segments, or `None` when it is not a path: an empty
/// segment, a bad escape, an unclosed or malformed index, a key after an index
/// with no `.`. The root, the empty path, is the empty sequence.
pub fn split(path: &str) -> Option<Vec<Seg>> {
    let bytes = path.as_bytes();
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
                out.push(Seg::AnyIndex);
            } else {
                out.push(Seg::Index(index_of(&bytes[start..end])?));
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

/// Whether the pattern segment `pattern` matches the path segment `path`.
fn seg_matches(pattern: &Seg, path: &Seg) -> bool {
    match (pattern, path) {
        (Seg::Key(a), Seg::Key(b)) => a == b,
        (Seg::Index(a), Seg::Index(b)) => a == b,
        (Seg::AnyKey, Seg::Key(_)) | (Seg::AnyIndex, Seg::Index(_)) => true,
        _ => false,
    }
}

/// Whether the first `len` segments of `path` are matched, one by one, by
/// `pattern`'s `len` segments.
fn prefix_matches(pattern: &[Seg], path: &[Seg]) -> bool {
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
/// matching. Text that is not a path or a pattern matches nothing.
pub fn matches(pattern: &str, path: &str) -> bool {
    match (split(pattern), split(path)) {
        (Some(pattern), Some(path)) => {
            pattern.len() == path.len() && prefix_matches(&pattern, &path)
        }
        _ => false,
    }
}

/// Whether `pattern` covers `path`: it matches `path` or one of its prefixes,
/// so a pattern for a member covers everything below it.
pub fn covers(pattern: &str, path: &str) -> bool {
    match (split(pattern), split(path)) {
        (Some(pattern), Some(path)) => prefix_matches(&pattern, &path),
        _ => false,
    }
}

/// The key `path` ends with: the last segment when it is a key.
pub fn last_key(path: &str) -> Option<String> {
    match split(path)?.pop()? {
        Seg::Key(key) => Some(key),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The path of `segments`, built by [`join`] and [`join_index`].
    fn build(segments: &[Seg]) -> String {
        let mut path = String::new();
        for segment in segments {
            path = match segment {
                Seg::Key(key) => join(&path, key),
                Seg::Index(index) => join_index(&path, *index),
                Seg::AnyKey if path.is_empty() => "*".to_owned(),
                Seg::AnyKey => format!("{path}.*"),
                Seg::AnyIndex => format!("{path}[]"),
            };
        }
        path
    }

    fn key(text: &str) -> Seg {
        Seg::Key(text.to_owned())
    }

    #[test]
    fn a_path_is_keys_joined_by_dots_and_indexes_after_their_list() {
        let path = join_index(&join(&join_index(&join("", "queries"), 0), "query"), 12);
        assert_eq!(path, "queries[0].query[12]");
        assert_eq!(
            split(&path),
            Some(vec![
                key("queries"),
                Seg::Index(0),
                key("query"),
                Seg::Index(12)
            ])
        );
        assert_eq!(join("", "properties"), "properties");
        assert_eq!(join("properties", "enabled"), "properties.enabled");
        assert_eq!(split(""), Some(Vec::new()));
        assert_eq!(split("[3]"), Some(vec![Seg::Index(3)]));
        assert_eq!(
            split("a[1][2].b"),
            Some(vec![key("a"), Seg::Index(1), Seg::Index(2), key("b")])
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
    }

    /// Every key over an alphabet of the special characters, `e` and a letter,
    /// up to three characters, and the empty key.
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
            assert_eq!(split(&build(&one)), Some(one.clone()), "{first:?}");
        }
        for first in keys.iter().step_by(7) {
            for second in keys.iter().step_by(5) {
                for segments in [
                    vec![key(first), key(second)],
                    vec![key(first), Seg::Index(7), key(second)],
                    vec![Seg::Index(0), key(first), Seg::Index(10), Seg::Index(2)],
                ] {
                    assert_eq!(
                        split(&build(&segments)),
                        Some(segments.clone()),
                        "{segments:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn join_is_injective() {
        // Different sequences never print the same path: the whole of
        // one and two-key sequences over the keys above.
        let keys = keys();
        let mut seen = std::collections::BTreeMap::new();
        for first in &keys {
            let one = vec![key(first)];
            assert_eq!(seen.insert(build(&one), one.clone()), None, "{first:?}");
        }
        for first in keys.iter().step_by(3) {
            for second in keys.iter().step_by(3) {
                let two = vec![key(first), key(second)];
                let path = build(&two);
                assert_eq!(seen.insert(path.clone(), two.clone()), None, "{path}");
            }
        }
        // The cases that would collide without the escapes.
        assert_ne!(build(&[key("a.b")]), build(&[key("a"), key("b")]));
        assert_ne!(build(&[key("a[0]")]), build(&[key("a"), Seg::Index(0)]));
        assert_ne!(build(&[key("")]), build(&[]));
        assert_ne!(build(&[key("a"), key("")]), build(&[key("a")]));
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
            "[99999999999999999999]",
        ] {
            assert_eq!(split(bad), None, "{bad:?}");
        }
    }

    #[test]
    fn a_pattern_matches_segment_by_segment() {
        assert!(matches("properties.enabled", "properties.enabled"));
        assert!(matches("actions[].params", "actions[0].params"));
        assert!(matches("actions[].params", "actions[17].params"));
        assert!(matches("action.*", "action.email"));
        assert!(matches("*", "anything"));
        assert!(matches("[]", "[4]"));
        assert!(matches("a[2]", "a[2]"));
        assert!(matches("", ""));
        assert!(!matches("a[2]", "a[3]"));
        assert!(!matches("actions[].params", "actions[0].params.token"));
        assert!(!matches("actions[].params", "actions[0]"));
        assert!(!matches("action.*", "action"));
        assert!(!matches("action.*", "action.a.b"));
        assert!(!matches("a", "b"));
        // `*` is a key, `[]` an index: neither matches the other.
        assert!(!matches("*", "[0]"));
        assert!(!matches("[]", "a"));
        // A key holding the characters, escaped, matches only itself and `*`.
        assert!(matches("a\\.b", "a\\.b"));
        assert!(!matches("a\\.b", "a.b"));
        assert!(matches("*", "a\\.b"));
        assert!(matches("\\*", "\\*"));
        assert!(!matches("\\*", "x"));
        assert!(!matches("*", "x.y"));
        // Not a path, nothing matches.
        assert!(!matches("a..b", "a..b"));
        assert!(!matches("a", "a."));
    }

    #[test]
    fn a_pattern_covers_its_path_and_everything_below_it() {
        assert!(covers("message", "message"));
        assert!(covers("actions[].params", "actions[0].params"));
        assert!(covers("actions[].params", "actions[0].params.token.value"));
        assert!(covers("queries", "queries[0].query"));
        assert!(covers("", "anything"));
        assert!(covers("action.*", "action.email.to"));
        assert!(!covers("action.*", "action"));
        assert!(!covers("actions[].params", "actions[0].param"));
        assert!(!covers("actions[].params", "actions[0]"));
        assert!(!covers("a.b", "a"));
        assert!(!covers("message", "messages"));
        assert!(!covers("a..b", "a.b"));
    }

    #[test]
    fn the_last_key_is_the_last_segment_when_it_is_a_key() {
        assert_eq!(last_key("properties.enabled"), Some("enabled".to_owned()));
        assert_eq!(last_key("a.b\\.c"), Some("b.c".to_owned()));
        assert_eq!(last_key("a\\e"), None);
        assert_eq!(last_key("a[0]"), None);
        assert_eq!(last_key(""), None);
        assert_eq!(last_key("a.\\e"), Some(String::new()));
    }
}

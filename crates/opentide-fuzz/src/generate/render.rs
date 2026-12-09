//! A JSON tree as the text a user writes: YAML for objects, TOML for
//! configuration.
//!
//! The YAML writer takes its scalar style from the draw (plain, single or
//! double quoted, a literal block, flow lists) wherever the style cannot
//! change the value, so the reader's every scalar path runs. Both writers
//! write a tree that reads back as itself, which `tests` holds them to.

use opentide_core::json::{Json, Object};

use super::Draw;
use crate::choose;

/// A string that is plain-safe in YAML: it reads back as the same string
/// when written without quotes.
fn plain_safe(text: &str) -> bool {
    let mut chars = text.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_' || first == '/') {
        return false;
    }
    if !text
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.' | '/' | ' '))
    {
        return false;
    }
    if text.ends_with(' ') || text.contains("  ") {
        return false;
    }
    !matches!(
        text.to_ascii_lowercase().as_str(),
        "true"
            | "false"
            | "yes"
            | "no"
            | "on"
            | "off"
            | "y"
            | "n"
            | "null"
            | "~"
            | ".inf"
            | ".nan"
            | "nan"
            | "inf"
    )
}

/// Whether `text` can sit in single quotes as it is: no character that
/// needs an escape, which a single-quoted scalar has not.
fn single_quotable(text: &str) -> bool {
    !text.contains(['\'', '\n', '\r', '\t', '\\'])
        && !text.chars().any(|c| c.is_control() || c == '\u{feff}')
}

/// `text` as a double-quoted YAML (and JSON) scalar.
pub fn double_quoted(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || c as u32 == 0x7f || (0x80..0xa0).contains(&(c as u32)) => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            '\u{2028}' | '\u{2029}' | '\u{feff}' => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `text` as a YAML literal block's lines, when a literal block holds it
/// exactly: every line starts with a plain character, no control characters,
/// ends in exactly one line feed.
fn literal_safe(text: &str) -> bool {
    let Some(body) = text.strip_suffix('\n') else {
        return false;
    };
    if body.ends_with('\n') || body.is_empty() {
        return false;
    }
    if text
        .chars()
        .any(|c| (c.is_control() && c != '\n') || matches!(c, '\u{2028}' | '\u{2029}' | '\u{feff}'))
    {
        return false;
    }
    body.lines()
        .next()
        .is_some_and(|line| !line.is_empty() && !line.starts_with([' ', '\t']))
}

struct Yaml<'d, 'u, 'a> {
    draw: &'d mut Draw<'u, 'a>,
    out: String,
}

impl Yaml<'_, '_, '_> {
    fn scalar(&mut self, value: &Json, indent: usize) -> String {
        match value {
            Json::Null => {
                if self.draw.chance(1, 4) {
                    "~".to_owned()
                } else {
                    "null".to_owned()
                }
            }
            Json::Bool(b) => b.to_string(),
            Json::Int(n) => n.to_string(),
            Json::UInt(n) => n.to_string(),
            Json::Float(f) => {
                if f.is_finite() {
                    let text = f.to_string();
                    if text.contains(['.', 'e']) {
                        text
                    } else {
                        format!("{text}.0")
                    }
                } else {
                    ".nan".to_owned()
                }
            }
            Json::Str(text) => self.string(text, indent),
            Json::Array(_) | Json::Object(_) => String::new(),
        }
    }

    fn string(&mut self, text: &str, indent: usize) -> String {
        let pad = " ".repeat(indent + 2);
        if self.draw.chance(3, 4) {
            // A literal block holds a text of several lines exactly: `|`
            // keeps its closing line feed, `|-` is for a text with none.
            if literal_safe(text) {
                return Self::literal("|", text.strip_suffix('\n').unwrap_or(text), &pad);
            }
            if text.contains('\n') && literal_safe(&format!("{text}\n")) {
                return Self::literal("|-", text, &pad);
            }
        }
        choose!(self.draw;
            1 if plain_safe(text) => text.to_owned(),
            1 if single_quotable(text) => format!("'{text}'"),
            else 2 => double_quoted(text),
        )
    }

    fn literal(header: &str, body: &str, pad: &str) -> String {
        let mut out = String::from(header);
        for line in body.split('\n') {
            out.push('\n');
            if !line.is_empty() {
                out.push_str(pad);
                out.push_str(line);
            }
        }
        out
    }

    fn key(&mut self, key: &str) -> String {
        if !key.is_empty() && key.bytes().all(|b| b.is_ascii_digit()) && key.len() < 10 {
            // A bare number is an integer key; the models take both.
            if key.len() == 1 || !key.starts_with('0') {
                return if self.draw.flip() {
                    key.to_owned()
                } else {
                    double_quoted(key)
                };
            }
        }
        if plain_safe(key) && !key.contains(' ') && self.draw.chance(3, 4) {
            key.to_owned()
        } else {
            double_quoted(key)
        }
    }

    fn is_scalar(value: &Json) -> bool {
        !matches!(value, Json::Array(_) | Json::Object(_))
    }

    fn flow_scalar(&mut self, value: &Json) -> String {
        match value {
            Json::Str(text) => {
                if plain_safe(text) && !text.contains(' ') && self.draw.flip() {
                    text.clone()
                } else {
                    double_quoted(text)
                }
            }
            other => self.scalar(other, 0),
        }
    }

    fn node(&mut self, value: &Json, indent: usize) {
        let pad = " ".repeat(indent);
        match value {
            Json::Object(map) => self.map(map, indent),
            Json::Array(items) => {
                for item in items {
                    self.out.push_str(&pad);
                    self.out.push('-');
                    self.item(item, indent);
                }
            }
            _ => {}
        }
    }

    fn item(&mut self, item: &Json, indent: usize) {
        match item {
            Json::Object(map) if !map.is_empty() => {
                // The first entry shares the dash's line.
                let mut entries = map.iter();
                if let Some((key, value)) = entries.next() {
                    self.out.push(' ');
                    self.entry(key, value, indent + 2, true);
                }
                for (key, value) in entries {
                    self.out.push_str(&" ".repeat(indent + 2));
                    self.entry(key, value, indent + 2, true);
                }
            }
            Json::Array(inner) if !inner.is_empty() && !inner.iter().all(Self::is_scalar) => {
                self.out.push('\n');
                self.node(item, indent + 2);
            }
            other => {
                self.out.push(' ');
                self.inline(other, indent);
                self.out.push('\n');
            }
        }
    }

    fn inline(&mut self, value: &Json, indent: usize) {
        match value {
            Json::Object(map) if map.is_empty() => self.out.push_str("{}"),
            Json::Array(items) if items.is_empty() => self.out.push_str("[]"),
            Json::Array(items) if items.iter().all(Self::is_scalar) => {
                if self.draw.chance(1, 2) {
                    let parts: Vec<String> = items.iter().map(|i| self.flow_scalar(i)).collect();
                    self.out.push('[');
                    self.out.push_str(&parts.join(", "));
                    self.out.push(']');
                } else {
                    for item in items {
                        self.out.push('\n');
                        self.out.push_str(&" ".repeat(indent + 2));
                        self.out.push('-');
                        self.out.push(' ');
                        let text = self.scalar(item, indent + 2);
                        self.out.push_str(&text);
                    }
                }
            }
            scalar => {
                let text = self.scalar(scalar, indent);
                self.out.push_str(&text);
            }
        }
    }

    fn entry(&mut self, key: &str, value: &Json, indent: usize, _first: bool) {
        let key = self.key(key);
        self.out.push_str(&key);
        self.out.push(':');
        match value {
            Json::Object(map) if !map.is_empty() => {
                self.out.push('\n');
                self.map(map, indent + 2);
            }
            Json::Array(items) if !items.is_empty() && !items.iter().all(Self::is_scalar) => {
                self.out.push('\n');
                // A block list may sit at the key's indent or deeper.
                let at = if self.draw.flip() { indent } else { indent + 2 };
                self.node(value, at);
            }
            other => {
                self.out.push(' ');
                let before = self.out.len();
                self.inline(other, indent);
                if self.out.len() == before {
                    self.out.push_str("null");
                }
                self.out.push('\n');
            }
        }
    }

    fn map(&mut self, map: &Object, indent: usize) {
        for (key, value) in map {
            self.out.push_str(&" ".repeat(indent));
            self.entry(key, value, indent, false);
        }
    }
}

/// `value` as a YAML document. A root that is not a mapping or a list is
/// written as a scalar line.
pub fn yaml(draw: &mut Draw<'_, '_>, value: &Json) -> String {
    let mut writer = Yaml {
        draw,
        out: String::new(),
    };
    match value {
        Json::Object(map) if map.is_empty() => writer.out.push_str("{}\n"),
        Json::Object(map) => writer.map(map, 0),
        Json::Array(_) => writer.node(value, 0),
        scalar => {
            let text = writer.scalar(scalar, 0);
            writer.out.push_str(&text);
            writer.out.push('\n');
        }
    }
    writer.out
}

fn toml_key(key: &str) -> String {
    if !key.is_empty()
        && key
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
    {
        key.to_owned()
    } else {
        double_quoted(key)
    }
}

fn toml_string(text: &str) -> String {
    double_quoted(text)
}

fn toml_inline(value: &Json) -> String {
    match value {
        Json::Null => "\"\"".to_owned(),
        Json::Bool(b) => b.to_string(),
        Json::Int(n) => n.to_string(),
        Json::UInt(n) => n.to_string(),
        Json::Float(f) if f.is_finite() => {
            let text = f.to_string();
            if text.contains(['.', 'e']) {
                text
            } else {
                format!("{text}.0")
            }
        }
        Json::Float(_) => "nan".to_owned(),
        Json::Str(text) => toml_string(text),
        Json::Array(items) => {
            let parts: Vec<String> = items.iter().map(toml_inline).collect();
            format!("[{}]", parts.join(", "))
        }
        Json::Object(map) => {
            let parts: Vec<String> = map
                .iter()
                .map(|(key, value)| format!("{} = {}", toml_key(key), toml_inline(value)))
                .collect();
            format!("{{ {} }}", parts.join(", "))
        }
    }
}

fn is_table_array(value: &Json) -> bool {
    matches!(value, Json::Array(items) if !items.is_empty() && items.iter().all(|i| matches!(i, Json::Object(_))))
}

fn toml_table(path: &[String], map: &Object, out: &mut String) {
    // Plain values first: a key after a sub-table's header belongs to it.
    for (key, value) in map {
        let table = matches!(value, Json::Object(m) if !m.is_empty());
        if !table && !is_table_array(value) {
            out.push_str(&format!("{} = {}\n", toml_key(key), toml_inline(value)));
        }
    }
    for (key, value) in map {
        let mut child = path.to_vec();
        child.push(toml_key(key));
        match value {
            Json::Object(inner) if !inner.is_empty() => {
                out.push_str(&format!("\n[{}]\n", child.join(".")));
                toml_table(&child, inner, out);
            }
            Json::Array(items) if is_table_array(value) => {
                for item in items {
                    if let Json::Object(inner) = item {
                        out.push_str(&format!("\n[[{}]]\n", child.join(".")));
                        toml_table(&child, inner, out);
                    }
                }
            }
            _ => {}
        }
    }
}

/// `value` (an object) as a TOML document: plain keys, then `[tables]` and
/// `[[arrays of tables]]`. Anything else writes an empty document.
pub fn toml(value: &Json) -> String {
    let mut out = String::new();
    if let Json::Object(map) = value {
        toml_table(&[], map, &mut out);
    }
    out.trim_start_matches('\n').to_owned()
}

#[cfg(test)]
mod tests {
    use super::*;
    use arbitrary::Unstructured;
    use opentide_schema::node;

    fn sample() -> Json {
        Json::object([
            ("name", Json::str("a: b")),
            ("count", Json::Int(3)),
            ("flag", Json::Bool(true)),
            ("none", Json::Null),
            ("empty", Json::Array(vec![])),
            ("emptymap", Json::object::<String>([])),
            ("tags", Json::Array(vec![Json::str("x"), Json::str("true")])),
            (
                "items",
                Json::Array(vec![
                    Json::object([("a", Json::Int(1)), ("b", Json::str("two\nlines\n"))]),
                    Json::object([("a", Json::Int(2))]),
                ]),
            ),
            (
                "nested",
                Json::object([("deep", Json::object([("k", Json::str("v"))]))]),
            ),
        ])
    }

    #[test]
    fn yaml_reads_back_as_the_tree_for_every_style() {
        let want = sample();
        for seed in 0..=255u8 {
            let data = [
                seed,
                seed.wrapping_mul(7),
                seed.wrapping_add(91),
                3,
                200,
                seed,
                17,
                5,
            ];
            let mut u = Unstructured::new(&data);
            let mut draw = Draw::new(&mut u);
            let text = yaml(&mut draw, &want);
            let document = node::load(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
            let root = document.root_node().expect("a root");
            let got = Json::from_node(root);
            assert_eq!(got, want, "{text}");
        }
    }

    #[test]
    fn toml_reads_back_as_the_tree() {
        let want = Json::object([
            ("name", Json::str("a \"quoted\" b")),
            ("n", Json::Int(-4)),
            ("list", Json::Array(vec![Json::Int(1), Json::Int(2)])),
            (
                "tenants",
                Json::Array(vec![
                    Json::object([
                        ("name", Json::str("t")),
                        ("setup", Json::object([("url", Json::str("u"))])),
                    ]),
                    Json::object([("name", Json::str("u"))]),
                ]),
            ),
            ("platform", Json::object([("enabled", Json::Bool(true))])),
        ]);
        let text = toml(&want);
        let parsed = opentide_schema::configuration::toml::parse(&text)
            .unwrap_or_else(|e| panic!("{e:?}\n{text}"));
        assert_eq!(Json::from_node(parsed.node()), want, "{text}");
    }

    #[test]
    fn double_quoting_escapes_what_yaml_and_toml_cannot_hold() {
        assert_eq!(
            double_quoted("a\"b\\c\n\u{7f}"),
            "\"a\\\"b\\\\c\\n\\u007f\""
        );
    }

    /// A draw over `bytes`.
    fn with_draw<T>(bytes: &[u8], f: impl FnOnce(&mut Draw<'_, '_>) -> T) -> T {
        let mut u = Unstructured::new(bytes);
        f(&mut Draw::new(&mut u))
    }

    /// 64 bytes, a different set for each seed.
    fn seeded(seed: u32) -> Vec<u8> {
        let mut x = seed.wrapping_mul(2_654_435_761).wrapping_add(12345);
        (0..64)
            .map(|_| {
                x = x.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                x.to_be_bytes()[0]
            })
            .collect()
    }

    /// Every way `write` spells its input over 400 seeds, plus the two
    /// extremes: no bytes (every choice its first option) and all ones.
    fn spellings(
        write: impl Fn(&mut Draw<'_, '_>) -> String,
    ) -> std::collections::BTreeSet<String> {
        let mut out: std::collections::BTreeSet<String> = (0..400)
            .map(|seed| with_draw(&seeded(seed), &write))
            .collect();
        out.insert(with_draw(&[], &write));
        out.insert(with_draw(&[0xff; 64], &write));
        out
    }

    fn string_spellings(text: &str) -> std::collections::BTreeSet<String> {
        spellings(|draw| {
            Yaml {
                draw,
                out: String::new(),
            }
            .string(text, 0)
        })
    }

    fn key_spellings(key: &str) -> std::collections::BTreeSet<String> {
        spellings(|draw| {
            Yaml {
                draw,
                out: String::new(),
            }
            .key(key)
        })
    }

    fn yaml_spellings(value: &Json) -> std::collections::BTreeSet<String> {
        spellings(|draw| yaml(draw, value))
    }

    fn set(items: &[&str]) -> std::collections::BTreeSet<String> {
        items.iter().map(|item| (*item).to_owned()).collect()
    }

    /// Every alternative of every `choose!` of this file is written, over
    /// texts that are plain-safe, single-quotable or neither
    /// (`generate::choose`).
    #[test]
    fn every_alternative_of_every_choice_is_written() {
        crate::generate::choose::census::assert_every_alternative(
            file!(),
            include_str!("render.rs"),
            0x699c_e11a_919a_2b9b,
            |written| {
                let texts = Json::Array(vec![
                    Json::str("plain"),
                    Json::str("a: b"),
                    Json::str("it's"),
                ]);
                for seed in 0..400 {
                    written.add(&with_draw(&seeded(seed), |draw| yaml(draw, &texts)));
                }
            },
        );
    }

    #[test]
    fn plain_safe_accepts_exactly_the_strings_that_read_back_plain() {
        for yes in ["abc", "_x", "/p", "a-b.c/d_e f", "A1", "a b"] {
            assert!(plain_safe(yes), "{yes}");
        }
        for no in [
            "", "1a", "-a", "a:b", "a#b", "a ", "a  b", "true", "No", "NULL", "~", ".inf", "nan",
            "é", "a\tb",
        ] {
            assert!(!plain_safe(no), "{no:?}");
        }
    }

    #[test]
    fn a_string_is_written_plain_single_or_double_quoted_when_each_holds_it() {
        let all = string_spellings("abc");
        assert!(all.contains("abc"), "{all:?}");
        assert!(all.contains("'abc'"), "{all:?}");
        assert!(all.contains("\"abc\""), "{all:?}");
    }

    #[test]
    fn a_string_with_a_control_character_is_never_single_quoted() {
        for text in ["a\u{7f}b", "a\u{feff}b", "a\u{1}b", "it's \\ here"] {
            for spelling in string_spellings(text) {
                assert!(!spelling.starts_with('\''), "{text:?} -> {spelling}");
            }
        }
        // No control character, no quote, no backslash: single quotes hold it.
        assert!(string_spellings("a b").contains("'a b'"));
        // A quote needs the double quotes.
        assert!(
            string_spellings("it's")
                .iter()
                .all(|spelling| !spelling.starts_with('\'') && spelling != "it's")
        );
    }

    #[test]
    fn a_number_key_is_bare_or_quoted_and_a_zero_led_one_is_quoted() {
        assert_eq!(key_spellings("12"), set(&["12", "\"12\""]));
        assert_eq!(key_spellings("7"), set(&["7", "\"7\""]));
        assert_eq!(key_spellings("0"), set(&["0", "\"0\""]));
        assert_eq!(
            key_spellings("123456789"),
            set(&["123456789", "\"123456789\""])
        );
        assert_eq!(key_spellings("1234567890"), set(&["\"1234567890\""]));
        assert_eq!(key_spellings("007"), set(&["\"007\""]));
        assert_eq!(key_spellings(""), set(&["\"\""]));
        assert_eq!(key_spellings("12a"), set(&["\"12a\""]));
    }

    #[test]
    fn a_word_key_is_mostly_bare_and_a_key_with_a_space_always_quoted() {
        assert_eq!(key_spellings("abc"), set(&["abc", "\"abc\""]));
        assert_eq!(key_spellings("a b"), set(&["\"a b\""]));
        assert_eq!(key_spellings("a:b"), set(&["\"a:b\""]));
        // Byte 2: the coin says no, the chance says yes. A word key follows
        // the chance, a number key the coin.
        assert_eq!(
            with_draw(&[2; 16], |d| Yaml {
                draw: d,
                out: String::new()
            }
            .key("abc")),
            "abc"
        );
        assert_eq!(
            with_draw(&[2; 16], |d| Yaml {
                draw: d,
                out: String::new()
            }
            .key("12")),
            "\"12\""
        );
        assert_eq!(
            with_draw(&[0xff; 16], |d| Yaml {
                draw: d,
                out: String::new()
            }
            .key("12")),
            "12"
        );
    }

    #[test]
    fn a_list_of_scalars_is_written_in_flow_form_now_and_then() {
        let value = Json::object([(
            "tags",
            Json::Array(vec![Json::str("x"), Json::str("a b"), Json::Int(3)]),
        )]);
        let all = yaml_spellings(&value);
        assert!(all.iter().any(|text| text.contains('[')), "{all:?}");
        assert!(all.iter().any(|text| text.contains("\n  - ")), "{all:?}");
        // A word with a space is quoted inside the brackets.
        for text in all.iter().filter(|text| text.contains('[')) {
            assert!(!text.contains("[x, a b"), "{text}");
            assert!(text.contains("\"a b\""), "{text}");
        }
    }

    #[test]
    fn node_writes_a_mapping_as_well_as_a_list() {
        let text = with_draw(&[], |draw| {
            let mut writer = Yaml {
                draw,
                out: String::new(),
            };
            writer.node(&Json::object([("a", Json::Int(1))]), 0);
            writer.out
        });
        assert_eq!(text, "\"a\": 1\n");
    }

    #[test]
    fn an_empty_mapping_in_a_list_or_at_the_root_is_written_as_braces() {
        assert_eq!(
            with_draw(&[], |d| yaml(
                d,
                &Json::Array(vec![Json::object::<String>([])])
            )),
            "- {}\n"
        );
        assert_eq!(
            with_draw(&[], |d| yaml(d, &Json::object::<String>([]))),
            "{}\n"
        );
        assert_eq!(
            with_draw(&[], |d| yaml(d, &Json::Array(vec![Json::Array(vec![])]))),
            "- []\n"
        );
    }

    #[test]
    fn a_list_of_mappings_keeps_the_dash_and_the_next_keys_aligned() {
        let value = Json::Array(vec![Json::object([
            ("a", Json::Int(1)),
            ("b", Json::Int(2)),
        ])]);
        assert_eq!(
            with_draw(&[], |d| yaml(d, &value)),
            "- \"a\": 1\n  \"b\": 2\n"
        );
        // Inside a mapping, one level in.
        let nested = Json::object([("k", value)]);
        let all = yaml_spellings(&nested);
        assert!(
            all.contains("\"k\":\n- \"a\": 1\n  \"b\": 2\n")
                || all.contains("\"k\":\n  - \"a\": 1\n    \"b\": 2\n"),
            "{all:?}"
        );
    }

    #[test]
    fn toml_keys_are_bare_when_they_can_be() {
        for bare in ["abc", "a_b", "a-b", "A9", "_", "-"] {
            assert_eq!(toml_key(bare), bare);
        }
        for quoted in ["", "a b", "a.b", "a=b", "é"] {
            assert_eq!(toml_key(quoted), format!("\"{quoted}\""));
        }
    }

    #[test]
    fn toml_inline_writes_every_kind() {
        assert_eq!(toml_inline(&Json::Float(1.5)), "1.5");
        assert_eq!(toml_inline(&Json::Float(3.0)), "3.0");
        assert_eq!(toml_inline(&Json::Float(f64::INFINITY)), "nan");
        assert_eq!(toml_inline(&Json::Float(f64::NAN)), "nan");
        assert_eq!(toml_inline(&Json::Null), "\"\"");
        assert_eq!(
            toml_inline(&Json::Array(vec![Json::Int(1), Json::str("a")])),
            "[1, \"a\"]"
        );
        assert_eq!(toml_inline(&Json::object::<String>([])), "{  }");
    }

    #[test]
    fn toml_writes_tables_and_arrays_of_tables_and_inlines_the_rest() {
        let tables = Json::object([("t", Json::Array(vec![Json::object([("a", Json::Int(1))])]))]);
        assert_eq!(toml(&tables), "[[t]]\na = 1\n");
        let mixed = Json::object([(
            "m",
            Json::Array(vec![Json::Int(1), Json::object([("a", Json::Int(1))])]),
        )]);
        assert_eq!(toml(&mixed), "m = [1, { a = 1 }]\n");
        let empties = Json::object([
            ("e", Json::object::<String>([])),
            ("l", Json::Array(vec![])),
            ("t", Json::object([("a", Json::Int(1))])),
        ]);
        assert_eq!(toml(&empties), "e = {  }\nl = []\n\n[t]\na = 1\n");
    }

    #[test]
    fn literal_blocks_hold_only_texts_they_can_hold_exactly() {
        for yes in ["a\n", "a\nb\n", "a\n b\n", "a b\n"] {
            assert!(literal_safe(yes), "{yes:?}");
        }
        for no in [
            "",
            "a",
            "\n",
            "a\n\n",
            "\nb\n",
            " a\n",
            "\ta\n",
            "a\tb\n",
            "a\u{2028}b\n",
            "a\u{feff}b\n",
            "a\u{1}b\n",
            "a\rb\n",
        ] {
            assert!(!literal_safe(no), "{no:?}");
        }
    }

    #[test]
    fn a_multi_line_string_is_written_as_a_literal_block_now_and_then() {
        let all = string_spellings("one\ntwo\n");
        assert!(all.contains("|\n  one\n  two"), "{all:?}");
        let without = string_spellings("one\ntwo");
        assert!(without.contains("|-\n  one\n  two"), "{without:?}");
        // A text no block holds is never one.
        assert!(
            string_spellings("one\n\ntwo\n\n")
                .iter()
                .all(|s| !s.starts_with('|'))
        );
    }

    #[test]
    fn double_quoting_escapes_every_control_character_and_leaves_a_space() {
        assert_eq!(double_quoted(" "), "\" \"");
        assert_eq!(double_quoted("\u{1}"), "\"\\u0001\"");
        assert_eq!(double_quoted("\u{1f}"), "\"\\u001f\"");
        assert_eq!(double_quoted("\u{80}"), "\"\\u0080\"");
        assert_eq!(double_quoted("\u{a0}"), "\"\u{a0}\"");
        assert_eq!(double_quoted("\u{2028}\u{feff}"), "\"\\u2028\\ufeff\"");
        assert_eq!(double_quoted("\r\t"), "\"\\r\\t\"");
    }

    fn nested_trees() -> Vec<Json> {
        let a = || Json::object([("a", Json::Int(1))]);
        let ints = || Json::Array(vec![Json::Int(1), Json::Int(2)]);
        vec![
            Json::Array(vec![ints()]),
            Json::Array(vec![Json::Array(vec![a()])]),
            Json::Array(vec![Json::Array(vec![Json::Int(1), a()])]),
            Json::Array(vec![Json::Array(vec![ints(), a()]), Json::Array(vec![])]),
            Json::Array(vec![Json::Array(vec![Json::Array(vec![a()])])]),
            Json::object([("k", Json::Array(vec![ints()]))]),
            Json::object([("k", Json::Array(vec![Json::Array(vec![a()])]))]),
            Json::object([("k", Json::object([("l", ints())]))]),
            Json::object([("k", Json::object([("l", Json::object::<String>([]))]))]),
            Json::object([("k", Json::object([("l", Json::Array(vec![]))]))]),
            Json::object([(
                "k",
                Json::Array(vec![Json::object([("l", ints()), ("m", a())])]),
            )]),
            Json::Array(vec![Json::object([
                ("l", ints()),
                ("m", Json::object([("n", ints())])),
            ])]),
            Json::Array(vec![
                Json::object::<String>([]),
                ints(),
                Json::Array(vec![]),
            ]),
        ]
    }

    #[test]
    fn nested_lists_and_mappings_read_back_in_every_style() {
        for want in nested_trees() {
            for text in yaml_spellings(&want) {
                let document = node::load(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
                let got = Json::from_node(document.root_node().expect("a root"));
                assert_eq!(got, want, "{text}");
            }
        }
    }

    #[test]
    fn a_multi_line_string_in_a_dash_list_is_padded_past_its_dash() {
        let want = Json::object([(
            "k",
            Json::Array(vec![Json::str("a\nb\n"), Json::str("c\nd"), Json::str("e")]),
        )]);
        let all = yaml_spellings(&want);
        // The block style does come up, and every style reads back.
        assert!(all.iter().any(|text| text.contains("- |\n")), "{all:?}");
        for text in all {
            let document = node::load(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
            let got = Json::from_node(document.root_node().expect("a root"));
            assert_eq!(got, want, "{text}");
        }
    }

    #[test]
    fn inline_writes_only_what_a_line_can_hold() {
        let inline = |value: &Json, data: &[u8]| {
            with_draw(data, |draw| {
                let mut writer = Yaml {
                    draw,
                    out: String::new(),
                };
                writer.inline(value, 0);
                writer.out
            })
        };
        // Empty collections are braces; a mapping or a list that holds a
        // collection is not a line's worth, and writes nothing.
        assert_eq!(inline(&Json::object::<String>([]), &[]), "{}");
        assert_eq!(inline(&Json::Array(vec![]), &[]), "[]");
        let mapping = Json::object([("a", Json::Int(1))]);
        let nested = Json::Array(vec![Json::Array(vec![Json::Int(1)])]);
        for data in [&[][..], &[0xff; 16][..]] {
            assert_eq!(inline(&mapping, data), "", "{data:?}");
            assert_eq!(inline(&nested, data), "", "{data:?}");
        }
    }

    /// With no bytes every choice is its first option (quoted keys, block
    /// lists); with all ones, its last (bare keys, flow lists).
    #[test]
    fn nesting_is_indented_by_two_for_each_level_in_both_extremes() {
        let want: [(&str, &str); 13] = [
            ("- \n  - 1\n  - 2\n", "- [1, 2]\n"),
            ("-\n  - \"a\": 1\n", "-\n  - a: 1\n"),
            ("-\n  - 1\n  - \"a\": 1\n", "-\n  - 1\n  - a: 1\n"),
            (
                "-\n  - \n    - 1\n    - 2\n  - \"a\": 1\n- []\n",
                "-\n  - [1, 2]\n  - a: 1\n- []\n",
            ),
            ("-\n  -\n    - \"a\": 1\n", "-\n  -\n    - a: 1\n"),
            ("\"k\":\n  - \n    - 1\n    - 2\n", "k:\n- [1, 2]\n"),
            ("\"k\":\n  -\n    - \"a\": 1\n", "k:\n-\n  - a: 1\n"),
            ("\"k\":\n  \"l\": \n    - 1\n    - 2\n", "k:\n  l: [1, 2]\n"),
            ("\"k\":\n  \"l\": {}\n", "k:\n  l: {}\n"),
            ("\"k\":\n  \"l\": []\n", "k:\n  l: []\n"),
            (
                "\"k\":\n  - \"l\": \n      - 1\n      - 2\n    \"m\":\n      \"a\": 1\n",
                "k:\n- l: [1, 2]\n  m:\n    a: 1\n",
            ),
            (
                "- \"l\": \n    - 1\n    - 2\n  \"m\":\n    \"n\": \n      - 1\n      - 2\n",
                "- l: [1, 2]\n  m:\n    \"n\": [1, 2]\n",
            ),
            ("- {}\n- \n  - 1\n  - 2\n- []\n", "- {}\n- [1, 2]\n- []\n"),
        ];
        for (tree, (none, ones)) in nested_trees().iter().zip(want) {
            assert_eq!(with_draw(&[], |d| yaml(d, tree)), none, "{tree:?}");
            assert_eq!(with_draw(&[0xff; 64], |d| yaml(d, tree)), ones, "{tree:?}");
        }
    }
}

//! A JSON tree as the text a user writes: YAML for objects, TOML for
//! configuration.
//!
//! The YAML writer takes its scalar style from the draw (plain, single or
//! double quoted, a literal block, flow lists) wherever the style cannot
//! change the value, so the reader's every scalar path runs. Both writers
//! write a tree that reads back as itself, which `tests` holds them to.

use opentide_core::json::{Json, Object};

use super::Draw;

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
        if literal_safe(text) && self.draw.chance(3, 4) {
            let pad = " ".repeat(indent + 2);
            if self.draw.chance(1, 8) {
                // `|-` strips the one line feed: write it without.
                return self.literal_strip(text, &pad);
            }
            let mut out = String::from("|");
            for line in text.strip_suffix('\n').unwrap_or(text).split('\n') {
                out.push('\n');
                if !line.is_empty() {
                    out.push_str(&pad);
                    out.push_str(line);
                }
            }
            return out;
        }
        match self.draw.below(4) {
            0 if plain_safe(text) => text.to_owned(),
            1 if !text.contains(['\'', '\n', '\r', '\t', '\\'])
                && !text.chars().any(|c| c.is_control() || c == '\u{feff}') =>
            {
                format!("'{text}'")
            }
            _ => double_quoted(text),
        }
    }

    fn literal_strip(&mut self, text: &str, pad: &str) -> String {
        // `|-`: the text without its closing line feed.
        let mut out = String::from("|-");
        let body = text.strip_suffix('\n').unwrap_or(text);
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
}

//! `jsonc`: setup's edits of a user's JSON with comments (#743), on drawn
//! VS Code and MCP host configurations: `parse`, `merge`,
//! `merge_keeping_entries` and `edit`.
//!
//! What the user wrote survives: a comment outside the entry opentide owns,
//! the entries of other servers, a byte-order mark and the file's line
//! endings. A merge that changes nothing writes back the same bytes, and
//! merging twice is merging once.

use arbitrary::Unstructured;
use opentide_cli::commands::setup::jsonc;
use opentide_cli::json::Json;
use serde_json::Value;

use crate::input::rest;
use crate::{known, oracles};

/// The template an MCP host's file is merged with.
const TEMPLATE: &str = r#"{"servers":{"opentide":{"type":"stdio","command":"opentide","args":["mcp","start"],"env":{"OPENTIDE_REPO_ROOT":"/ws"}}}}"#;

/// The target. The first byte picks the operation (low two bits: 0 `merge`,
/// 1 `merge_keeping_entries`, 2 `edit`, 3 a drawn configuration through both
/// merges) and, for 0 to 2, where the file comes from (the next two bits:
/// 0 the rest of the input, a raw file, `\0`, and the template, a JSON
/// object, none: the MCP one; 1 to 3 a document written from the draws,
/// with comments, trailing commas, a byte-order mark and line endings, and one
/// in eight with a byte of it changed).
pub fn target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let byte = u.arbitrary::<u8>()?;
    let op = byte % 4;
    if op == 3 {
        return drawn(u);
    }
    let (text, template) = if (byte / 4) % 4 == 0 {
        let bytes = rest(u);
        let (text, template) = match bytes.iter().position(|b| *b == 0) {
            Some(at) => (&bytes[..at], &bytes[at + 1..]),
            None => (bytes, TEMPLATE.as_bytes()),
        };
        let template = String::from_utf8_lossy(template).into_owned();
        (
            String::from_utf8_lossy(text).into_owned(),
            Json::parse(&template).unwrap_or_else(|_| Json::parse(TEMPLATE).unwrap_or(Json::Null)),
        )
    } else {
        let value = value(u, 0)?;
        let mut text = render(u, &value)?;
        if u.ratio(1, 8)? {
            mutate(u, &mut text)?;
        }
        let template = match u.int_in_range(0..=2)? {
            0 => Json::parse(TEMPLATE).unwrap_or(Json::Null),
            1 => Json::parse(r#"{"recommendations":["a.b","c.d"],"x":{"y":1}}"#)
                .unwrap_or(Json::Null),
            _ => Json::parse(&to_json(&value).to_string()).unwrap_or(Json::Null),
        };
        (text, template)
    };
    reference(&text);
    round_trips(&text);
    match op {
        0 => merged(&text, &template, false),
        1 => merged(&text, &template, true),
        _ => edited(&text),
    }
    Ok(())
}

/// Keys the documents use: the ones setup merges, and others.
const KEYS: &[&str] = &[
    "servers",
    "opentide",
    "recommendations",
    "env",
    "command",
    "args",
    "x",
    "a b",
    "é\u{1f600}",
    "with \"quote\"",
    "// not a comment",
    "/* nor this */",
];

/// A value, of depth at most 3: objects, arrays, strings (some that hold what
/// looks like a comment or an escape), numbers, booleans and null.
fn value(u: &mut Unstructured<'_>, depth: u32) -> arbitrary::Result<Gen> {
    let top = if depth >= 3 { 5 } else { 7 };
    Ok(match u.int_in_range(0..=top)? {
        0 => Gen::Null,
        1 => Gen::Bool(u.arbitrary()?),
        2 => Gen::Number(
            (*u.choose(&["0", "-1", "7", "1.5", "1e3", "-0.25E-2", "123456789012"])?).to_owned(),
        ),
        3..=5 => Gen::Str(
            (*u.choose(&[
                "",
                "text",
                "a // b",
                "a /* b */ c",
                "back\\slash",
                "quote\\\"",
                "\\u00e9\\n",
                "é😀",
                "tab\\t",
            ])?)
            .to_owned(),
        ),
        6 => Gen::Array({
            let len = u.int_in_range(0..=3)?;
            (0..len)
                .map(|_| value(u, depth + 1))
                .collect::<arbitrary::Result<_>>()?
        }),
        _ => Gen::Object({
            let len = u.int_in_range(0..=4)?;
            let mut members: Vec<(String, Gen)> = Vec::new();
            for _ in 0..len {
                let key = (*u.choose(KEYS)?).to_owned();
                if members.iter().all(|(k, _)| *k != key) {
                    members.push((key, value(u, depth + 1)?));
                }
            }
            members
        }),
    })
}

/// A generated value: strings are kept as they are written in the file (JSON
/// escapes included), numbers as text.
#[derive(Clone, Debug)]
enum Gen {
    Null,
    Bool(bool),
    Number(String),
    Str(String),
    Array(Vec<Gen>),
    Object(Vec<(String, Gen)>),
}

/// The value as `serde_json` reads it.
fn to_json(value: &Gen) -> Value {
    match value {
        Gen::Null => Value::Null,
        Gen::Bool(b) => Value::Bool(*b),
        Gen::Number(n) => serde_json::from_str(n).unwrap_or(Value::Null),
        Gen::Str(s) => serde_json::from_str(&format!("\"{s}\"")).unwrap_or(Value::Null),
        Gen::Array(items) => Value::Array(items.iter().map(to_json).collect()),
        Gen::Object(members) => Value::Object(
            members
                .iter()
                .map(|(k, v)| (key_text(k), to_json(v)))
                .collect(),
        ),
    }
}

/// A key as it is written between quotes, decoded.
fn key_text(key: &str) -> String {
    serde_json::from_str(&format!("\"{}\"", escape_key(key))).unwrap_or_default()
}

fn escape_key(key: &str) -> String {
    key.replace('\\', "\\\\").replace('"', "\\\"")
}

/// What may stand between two tokens: nothing, space, a line break, a comment.
fn pad(u: &mut Unstructured<'_>, newline: &str) -> arbitrary::Result<String> {
    Ok(match u.int_in_range(0..=9)? {
        0..=3 => String::new(),
        4 | 5 => " ".to_owned(),
        6 => newline.to_owned(),
        7 => format!(" // c{}{newline}", u.int_in_range(0..=9)?),
        8 => format!("/* c{} */", u.int_in_range(0..=9)?),
        _ => format!("{newline}  /* a{newline}   b */{newline}"),
    })
}

/// The document of `value`, written with drawn padding, comments, trailing
/// commas, line endings and a byte-order mark.
fn render(u: &mut Unstructured<'_>, value: &Gen) -> arbitrary::Result<String> {
    let newline = if u.arbitrary()? { "\r\n" } else { "\n" };
    let bom = if u.ratio(1, 4)? { "\u{feff}" } else { "" };
    let mut out = String::from(bom);
    out.push_str(&pad(u, newline)?);
    write_value(u, value, newline, &mut out)?;
    out.push_str(&pad(u, newline)?);
    Ok(out)
}

fn write_value(
    u: &mut Unstructured<'_>,
    value: &Gen,
    newline: &str,
    out: &mut String,
) -> arbitrary::Result<()> {
    match value {
        Gen::Null => out.push_str("null"),
        Gen::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Gen::Number(n) => out.push_str(n),
        Gen::Str(s) => out.push_str(&format!("\"{s}\"")),
        Gen::Array(items) => {
            out.push('[');
            for (index, item) in items.iter().enumerate() {
                out.push_str(&pad(u, newline)?);
                write_value(u, item, newline, out)?;
                out.push_str(&pad(u, newline)?);
                if index + 1 < items.len() || u.ratio(1, 4)? {
                    out.push(',');
                }
            }
            out.push(']');
        }
        Gen::Object(members) => {
            out.push('{');
            for (index, (key, item)) in members.iter().enumerate() {
                out.push_str(&pad(u, newline)?);
                out.push_str(&format!("\"{}\":", escape_key(key)));
                out.push_str(&pad(u, newline)?);
                write_value(u, item, newline, out)?;
                out.push_str(&pad(u, newline)?);
                if index + 1 < members.len() || u.ratio(1, 4)? {
                    out.push(',');
                }
            }
            out.push('}');
        }
    }
    Ok(())
}

/// One byte of `text` deleted, replaced or inserted, so that most of the
/// mutated documents are close to valid.
fn mutate(u: &mut Unstructured<'_>, text: &mut String) -> arbitrary::Result<()> {
    let mut bytes = std::mem::take(text).into_bytes();
    if !bytes.is_empty() {
        let at = u.int_in_range(0..=bytes.len() - 1)?;
        const SPECIAL: &[u8] = b"{}[],:\"/*\\\n\r \0";
        let byte = *u.choose(SPECIAL)?;
        match u.int_in_range(0..=2)? {
            0 => {
                bytes.remove(at);
            }
            1 => bytes[at] = byte,
            _ => bytes.insert(at, byte),
        }
    }
    *text = String::from_utf8_lossy(&bytes).into_owned();
    Ok(())
}

/// An independent reader of JSON with comments: comments and trailing commas
/// stripped by a scan of its own, then `serde_json`. `None` when the text is
/// not that. One leniency is modelled on purpose: a raw control character in a
/// string (a carriage return, a tab) is read, as `jsonc-parser` reads it, where
/// `serde_json` would refuse it; whether setup should be stricter is a
/// decision about the product, not a fault this target reports.
fn model(text: &str) -> Option<Value> {
    let body = text.strip_prefix('\u{feff}').unwrap_or(text);
    let chars: Vec<char> = body.chars().collect();
    let mut stripped = String::new();
    let mut at = 0;
    let mut in_string = false;
    while at < chars.len() {
        let c = chars[at];
        if in_string {
            stripped.push(c);
            if c == '\\' {
                at += 1;
                if let Some(next) = chars.get(at) {
                    stripped.push(*next);
                }
            } else if c == '"' {
                in_string = false;
            }
            at += 1;
            continue;
        }
        match (c, chars.get(at + 1)) {
            ('"', _) => {
                in_string = true;
                stripped.push(c);
                at += 1;
            }
            ('/', Some('/')) => {
                while at < chars.len() && chars[at] != '\n' {
                    at += 1;
                }
            }
            ('/', Some('*')) => {
                at += 2;
                loop {
                    if at + 1 >= chars.len() {
                        return None;
                    }
                    if chars[at] == '*' && chars[at + 1] == '/' {
                        at += 2;
                        break;
                    }
                    at += 1;
                }
                // A comment is whitespace, never the end of a token.
                stripped.push(' ');
            }
            _ => {
                stripped.push(c);
                at += 1;
            }
        }
    }
    // A comma before a closing bracket (and only whitespace) is dropped.
    let chars: Vec<char> = stripped.chars().collect();
    let mut out = String::new();
    let mut in_string = false;
    let mut at = 0;
    while at < chars.len() {
        let c = chars[at];
        if in_string {
            out.push(c);
            if c == '\\' {
                at += 1;
                if let Some(next) = chars.get(at) {
                    out.push(*next);
                }
            } else if c == '"' {
                in_string = false;
            }
        } else if c == '"' {
            in_string = true;
            out.push(c);
        } else if c == ',' {
            let next = chars[at + 1..].iter().find(|c| !c.is_whitespace());
            if !matches!(next, Some('}' | ']')) {
                out.push(c);
            }
        } else {
            out.push(c);
        }
        at += 1;
    }
    serde_json::from_str(&escape_controls(&out)).ok()
}

/// `text` with each raw control character inside a string written as its
/// escape.
fn escape_controls(text: &str) -> String {
    let mut out = String::new();
    let mut in_string = false;
    let mut escaped = false;
    for c in text.chars() {
        if in_string && !escaped && c.is_control() {
            out.push_str(&format!("\\u{:04x}", u32::from(c)));
            continue;
        }
        out.push(c);
        if in_string {
            if escaped {
                escaped = false;
            } else if c == '\\' {
                escaped = true;
            } else if c == '"' {
                in_string = false;
            }
        } else if c == '"' {
            in_string = true;
        }
    }
    out
}

/// `jsonc::parse` reads what the independent reader reads, to the same
/// value, and refuses what it refuses.
fn reference(text: &str) {
    let theirs = jsonc::parse(text);
    let ours = model(text);
    let same = match (&theirs, &ours) {
        (Ok(a), Some(b)) => a == b,
        (Err(_), None) => true,
        _ => false,
    };
    if !same {
        let shown: String = text.chars().take(300).collect();
        known::fail(
            "jsonc_reference",
            &format!(
                "jsonc_reference: jsonc::parse says {theirs:?} where the reference reads {ours:?}: {shown:?}"
            ),
        );
    }
}

/// A document merged with nothing is the document: the tree keeps every byte.
fn round_trips(text: &str) {
    if let Ok(out) = jsonc::merge(text, &Json::Object(opentide_cli::json::Object::new())) {
        assert_eq!(out, text, "merging nothing changed the bytes");
    }
}

fn merge_of(text: &str, template: &Json, keeping: bool) -> Result<String, jsonc::MergeError> {
    if keeping {
        jsonc::merge_keeping_entries(text, template).map(|(merged, _)| merged)
    } else {
        jsonc::merge(text, template)
    }
}

fn merged(text: &str, template: &Json, keeping: bool) {
    let Ok(out) = merge_of(text, template, keeping) else {
        return;
    };
    let before = jsonc::parse(text);
    let after = jsonc::parse(&out);
    assert!(after.is_ok(), "the merge is not a document: {out:?}");
    // Merging twice is merging once.
    oracles::idempotent(
        |t: &String| merge_of(t, template, keeping).unwrap_or_else(|e| format!("error: {e}")),
        &out,
    );
    // What the template does not name is the file's, as it was.
    if let (Ok(Value::Object(before)), Ok(Value::Object(after))) = (&before, &after) {
        let Json::Object(named) = template else {
            return;
        };
        for (key, was) in before {
            if named.get(key).is_none() {
                assert_eq!(
                    after.get(key),
                    Some(was),
                    "{key:?} changed: {text:?} -> {out:?}"
                );
            }
        }
        for (key, _) in named {
            assert!(
                after.contains_key(key),
                "{key:?} was not merged in: {out:?}"
            );
        }
    }
    // A merge that changed no value changed no byte.
    if before.is_ok() && before == after {
        assert_eq!(out, text, "an unchanged document was rewritten");
    }
}

fn edited(text: &str) {
    let result = jsonc::edit(text, |object| {
        if object.get("fuzz").is_none() {
            object.append("fuzz", jsonc::input(&Json::Int(1)));
        }
        Ok(())
    });
    let Ok(out) = result else {
        return;
    };
    let after = jsonc::parse(&out).ok();
    assert!(after.is_some(), "the edit is not a document: {out:?}");
    if let (Ok(Value::Object(mut before)), Some(Value::Object(after))) = (jsonc::parse(text), after)
    {
        before.entry("fuzz").or_insert(Value::from(1));
        assert_eq!(
            before, after,
            "the edit changed more than it was asked to: {text:?} -> {out:?}"
        );
    }
}

/// A configuration written from drawn parts, and what must survive.
fn drawn(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let newline = if u.arbitrary()? { "\r\n" } else { "\n" };
    let bom = if u.arbitrary()? { "\u{feff}" } else { "" };
    let trailing = if u.arbitrary()? { "," } else { "" };
    let block = u.arbitrary::<bool>()?;
    let mut marks = Vec::new();
    let mut comment = |u: &mut Unstructured<'_>, at: usize| -> arbitrary::Result<String> {
        if !u.arbitrary::<bool>()? {
            return Ok(String::new());
        }
        let mark = format!("mark-{at}-{}", u.int_in_range(0..=99)?);
        let text = if block && at.is_multiple_of(2) {
            format!("/* {mark} */")
        } else {
            format!("// {mark}")
        };
        marks.push(mark);
        Ok(text)
    };
    let c0 = comment(u, 0)?;
    let c1 = comment(u, 1)?;
    let c2 = comment(u, 2)?;
    let c3 = comment(u, 3)?;
    let c4 = comment(u, 4)?;
    let mine = match u.int_in_range(0..=4)? {
        0 => String::new(),
        1 => r#""opentide": null,"#.to_owned(),
        2 => r#""opentide": {"command": "/custom/opentide", "args": ["serve"]},"#.to_owned(),
        3 => r#""opentide": {"type": "stdio", "env": {"OPENTIDE_REPO_ROOT": "/mine", "X": "1"}},"#
            .to_owned(),
        _ => r#""opentide": "not an object","#.to_owned(),
    };
    let text = format!(
        "{bom}{c0}{newline}{{{newline}  {c1}{newline}  \"servers\": {{ {c2}{newline}    {mine}{newline}    \"other\": {{\"command\": \"other\", \"args\": [\"a\", \"b\"]}}{trailing}{newline}    {c3}{newline}  }},{newline}  \"unrelated\": [1, 2]{trailing} {c4}{newline}}}{newline}"
    );
    let template = Json::parse(TEMPLATE).unwrap_or(Json::Null);
    let before = jsonc::parse(&text);
    for keeping in [false, true] {
        let Ok(out) = merge_of(&text, &template, keeping) else {
            // "not an object" under `opentide` is the one refusal that is fine;
            // every other drawn file is a document setup can merge.
            assert!(
                mine.contains("not an object") || before.is_err(),
                "refused {text:?}"
            );
            continue;
        };
        for mark in &marks {
            assert!(
                out.contains(mark.as_str()),
                "comment {mark} lost: {text:?} -> {out:?}"
            );
        }
        assert_eq!(
            out.starts_with('\u{feff}'),
            !bom.is_empty(),
            "byte-order mark: {out:?}"
        );
        if newline == "\r\n" {
            assert!(
                !out.replace("\r\n", "").contains('\n'),
                "a bare LF in a CRLF file: {out:?}"
            );
        }
        let (Ok(Value::Object(was)), Ok(Value::Object(now))) = (&before, jsonc::parse(&out)) else {
            panic!("not documents: {text:?} -> {out:?}");
        };
        assert_eq!(was.get("unrelated"), now.get("unrelated"), "{out:?}");
        assert_eq!(
            was["servers"]["other"], now["servers"]["other"],
            "another server's entry changed: {out:?}"
        );
    }
    Ok(())
}

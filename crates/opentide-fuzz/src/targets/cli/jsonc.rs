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
    let op = operation(byte);
    if op == 3 {
        return drawn(u);
    }
    let (text, template) = if raw_file(byte) {
        raw_parts(rest(u))
    } else {
        let value = value(u, 0)?;
        let mut text = render(u, &value)?;
        if u.ratio(1, 8)? {
            mutate(u, &mut text)?;
        }
        let template = template_for(u.int_in_range(0..=2)?, &value);
        (text, template)
    };
    let _read = reference(&text);
    let _merged = round_trips(&text);
    apply(op, &text, &template);
    Ok(())
}

/// A raw file: the bytes up to the first `\0` are the document, and what
/// follows is the template (the MCP one when there is none, or when what
/// follows is no JSON).
fn raw_parts(bytes: &[u8]) -> (String, Json) {
    let (text, template) = match bytes.iter().position(|b| *b == 0) {
        Some(at) => (&bytes[..at], &bytes[at + 1..]),
        None => (bytes, TEMPLATE.as_bytes()),
    };
    let template = String::from_utf8_lossy(template).into_owned();
    (
        String::from_utf8_lossy(text).into_owned(),
        Json::parse(&template).unwrap_or_else(|_| Json::parse(TEMPLATE).unwrap_or(Json::Null)),
    )
}

/// The operation `op` on `text`, held to what it keeps: `merge` (0),
/// `merge_keeping_entries` (1) or `edit` (the rest). What it wrote, or
/// `None` when setup refuses the file.
fn apply(op: u8, text: &str, template: &Json) -> Option<String> {
    match op {
        0 => merged(text, template, false),
        1 => merged(text, template, true),
        _ => edited(text),
    }
}

/// The operation the first byte picks: its low two bits.
fn operation(byte: u8) -> u8 {
    byte % 4
}

/// Whether the file is the rest of the input, raw (the next two bits are 0).
fn raw_file(byte: u8) -> bool {
    (byte / 4).is_multiple_of(4)
}

/// The template a drawn document is merged with: the MCP one, a list of
/// recommendations, or the document itself.
fn template_for(choice: u32, value: &Gen) -> Json {
    match choice {
        0 => Json::parse(TEMPLATE).unwrap_or(Json::Null),
        1 => Json::parse(r#"{"recommendations":["a.b","c.d"],"x":{"y":1}}"#).unwrap_or(Json::Null),
        _ => Json::parse(&to_json(value).to_string()).unwrap_or(Json::Null),
    }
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

/// The leniencies of `jsonc::parse` that the reference can be told to share:
/// each is a known fault (an open issue), and each has a code of its own so
/// that a row of `known.toml` hides that one and nothing else.
#[derive(Clone, Copy, Debug, Default)]
struct Lenient {
    /// Two values with no comma between them are read as separated by one
    /// (`[1 2]`, `-0.25-2`, `025`; #2841).
    missing_comma: bool,
    /// A raw control character (a tab, a line break) is read as part of the
    /// string it is in (#2855). Without it the reference refuses them all.
    controls: bool,
    /// A string between single quotes is a string (#2869).
    single_quotes: bool,
}

impl Lenient {
    /// The code of the fault each leniency stands for.
    fn codes(self) -> Vec<&'static str> {
        let mut codes = Vec::new();
        if self.missing_comma {
            codes.push("jsonc_missing_comma");
        }
        if self.controls {
            codes.push("jsonc_control_character");
        }
        if self.single_quotes {
            codes.push("jsonc_single_quote");
        }
        codes
    }
}

/// `text` without its comments (and byte-order mark); a single-quoted string
/// is written as a double-quoted one when `lenient` shares that leniency.
/// `None` when a comment or a string is not closed.
fn strip_comments(text: &str, lenient: Lenient) -> Option<String> {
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
            // A single-quoted string, written as a double-quoted one.
            ('\'', _) if lenient.single_quotes => {
                stripped.push('"');
                at += 1;
                while at < chars.len() && chars[at] != '\'' {
                    match chars[at] {
                        '\\' if chars.get(at + 1) == Some(&'\'') => {
                            stripped.push('\'');
                            at += 1;
                        }
                        '\\' => {
                            stripped.push('\\');
                            at += 1;
                            if let Some(next) = chars.get(at) {
                                stripped.push(*next);
                            }
                        }
                        '"' => stripped.push_str("\\\""),
                        other => stripped.push(other),
                    }
                    at += 1;
                }
                if at >= chars.len() {
                    return None;
                }
                stripped.push('"');
                at += 1;
            }
            // A line comment ends at a line break: `\n`, `\r\n` or a lone `\r`,
            // as jsonc-parser reads it since 0.34 (#3236) and VS Code does.
            ('/', Some('/')) => {
                while at < chars.len() && !matches!(chars[at], '\n' | '\r') {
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
    Some(stripped)
}

/// `text` without the commas that follow a value and precede a closing
/// bracket.
fn drop_trailing_commas(stripped: &str) -> String {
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
            // Only a comma after a value is a trailing one: `{,}` and `[1,,]`
            // keep theirs, and are refused.
            let next = chars[at + 1..].iter().find(|c| !c.is_whitespace());
            let before = out.chars().rev().find(|c| !c.is_whitespace());
            let trailing =
                matches!(next, Some('}' | ']')) && !matches!(before, None | Some('{' | '[' | ','));
            if !trailing {
                out.push(c);
            }
        } else {
            out.push(c);
        }
        at += 1;
    }
    out
}

/// An independent reader of JSON with comments: comments and trailing commas
/// stripped by a scan of its own, then `serde_json`. `None` when the text is
/// not that. `lenient` says which of `jsonc-parser`'s known leniencies it
/// shares; the default shares none.
fn model(text: &str, lenient: Lenient) -> Option<Value> {
    let stripped = strip_comments(text, lenient)?;
    let out = drop_trailing_commas(&stripped);
    let out = if lenient.missing_comma {
        insert_missing_commas(&out)
    } else {
        out
    };
    serde_json::from_str(&escape_controls(&out, lenient.controls)).ok()
}

/// `text` with a comma between two values that have none: after a string, a
/// bracket or a literal, and before a string, a bracket or a literal.
fn insert_missing_commas(text: &str) -> String {
    let mut out = String::new();
    let mut in_string = false;
    let mut escaped = false;
    let mut after_value = false;
    let mut in_literal = false;
    let mut previous = ' ';
    let mut literal = String::new();
    for c in text.chars() {
        if in_string {
            out.push(c);
            if escaped {
                escaped = false;
            } else if c == '\\' {
                escaped = true;
            } else if c == '"' {
                in_string = false;
                after_value = true;
                previous = c;
                literal.clear();
            }
            continue;
        }
        if c.is_ascii_alphanumeric() || matches!(c, '+' | '-' | '.') {
            // A sign that does not follow an exponent marker starts a number
            // of its own (`-0.25-2` is two).
            let sign = matches!(c, '+' | '-') && !matches!(previous, 'e' | 'E');
            // A number ends after a leading zero (`025` is `0` and `25`).
            let after_zero = c.is_ascii_digit() && matches!(literal.as_str(), "0" | "-0");
            if after_value && (!in_literal || sign || after_zero) {
                out.push(',');
                literal.clear();
            }
            literal.push(c);
            in_literal = true;
            after_value = true;
            previous = c;
            out.push(c);
            continue;
        }
        previous = c;
        in_literal = false;
        literal.clear();
        match c {
            '"' => {
                if after_value {
                    out.push(',');
                }
                in_string = true;
                after_value = false;
            }
            '[' | '{' => {
                if after_value {
                    out.push(',');
                }
                after_value = false;
            }
            ']' | '}' => after_value = true,
            ',' | ':' => after_value = false,
            _ => {}
        }
        out.push(c);
    }
    out
}

/// `text` with each raw control character inside a string written as its
/// escape (U+0000 to U+001F: the tab too) when `all`, else as it is.
fn escape_controls(text: &str, all: bool) -> String {
    if !all {
        return text.to_owned();
    }
    let mut out = String::new();
    let mut in_string = false;
    let mut escaped = false;
    for c in text.chars() {
        if in_string && !escaped && c < ' ' {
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

/// Whether `jsonc::parse`'s answer is the reference's.
fn agrees(theirs: &Result<Value, String>, ours: Option<&Value>) -> bool {
    match (theirs, ours) {
        (Ok(a), Some(b)) => a == b,
        (Err(_), None) => true,
        _ => false,
    }
}

/// The codes of the faults that explain a disagreement of `theirs` with the
/// reference on `text`: those of the fewest leniencies that, shared, make the
/// reference agree (the first such set, when two do), and `jsonc_reference`,
/// which no row hides, for anything else. Empty when they agree.
fn explain(text: &str, theirs: &Result<Value, String>) -> Vec<&'static str> {
    if agrees(theirs, model(text, Lenient::default()).as_ref()) {
        return Vec::new();
    }
    let mut sets: Vec<Lenient> = (1_u8..8)
        .map(|bits| Lenient {
            missing_comma: bits & 1 != 0,
            controls: bits & 2 != 0,
            single_quotes: bits & 4 != 0,
        })
        .collect();
    sets.sort_by_key(|set| set.codes().len());
    for lenient in sets {
        if agrees(theirs, model(text, lenient).as_ref()) {
            return lenient.codes();
        }
    }
    vec!["jsonc_reference"]
}

/// `jsonc::parse` reads what the independent reader reads, to the same
/// value, and refuses what it refuses; each known leniency fails under its own
/// code, any other disagreement under `jsonc_reference`.
fn reference(text: &str) -> Result<Value, String> {
    let theirs = jsonc::parse(text);
    compare(text, &theirs);
    theirs
}

fn compare(text: &str, theirs: &Result<Value, String>) {
    for code in explain(text, theirs) {
        let shown: String = text.chars().take(300).collect();
        known::fail(
            code,
            &format!(
                "{code}: jsonc::parse says {theirs:?} where the reference reads {:?}: {shown:?}",
                model(text, Lenient::default())
            ),
        );
    }
}

/// A document merged with nothing is the document: the tree keeps every byte.
fn round_trips(text: &str) -> Option<String> {
    let out = jsonc::merge(text, &Json::Object(opentide_cli::json::Object::new())).ok()?;
    assert_eq!(out, text, "merging nothing changed the bytes");
    Some(out)
}

fn merge_of(text: &str, template: &Json, keeping: bool) -> Result<String, jsonc::MergeError> {
    if keeping {
        jsonc::merge_keeping_entries(text, template).map(|(merged, _)| merged)
    } else {
        jsonc::merge(text, template)
    }
}

/// The merge of `text` with `template`, held to what a merge keeps; `None`
/// when setup refuses the file.
fn merged(text: &str, template: &Json, keeping: bool) -> Option<String> {
    let out = merge_of(text, template, keeping).ok()?;
    check_merge(text, template, keeping, &out);
    Some(out)
}

/// What holds of `out`, the merge of `text` with `template`.
fn check_merge(text: &str, template: &Json, keeping: bool, out: &str) {
    let before = jsonc::parse(text);
    let after = jsonc::parse(out);
    assert!(after.is_ok(), "the merge is not a document: {out:?}");
    // Merging twice is merging once.
    oracles::idempotent(
        |t: &String| merge_of(t, template, keeping).unwrap_or_else(|e| format!("error: {e}")),
        &out.to_owned(),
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

/// `edit` of `text` (it appends `fuzz` when there is none), held to changing
/// nothing else; what it wrote, or `None` when setup refuses the file.
fn edited(text: &str) -> Option<String> {
    let result = jsonc::edit(text, |object| {
        if object.get("fuzz").is_none() {
            object.append("fuzz", jsonc::input(&Json::Int(1)));
        }
        Ok(())
    });
    let out = result.ok()?;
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
    Some(out)
}

/// The `opentide` entry a drawn configuration already has: none, `null`, a
/// custom command, a customised environment, or something that is no object.
fn mine_for(choice: u32) -> &'static str {
    match choice {
        0 => "",
        1 => r#""opentide": null,"#,
        2 => r#""opentide": {"command": "/custom/opentide", "args": ["serve"]},"#,
        3 => r#""opentide": {"type": "stdio", "env": {"OPENTIDE_REPO_ROOT": "/mine", "X": "1"}},"#,
        _ => r#""opentide": "not an object","#,
    }
}

/// A configuration written from drawn parts, and what must survive.
fn drawn_parts(u: &mut Unstructured<'_>) -> arbitrary::Result<Drawn> {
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
        let text = comment_text(block, at, &mark);
        marks.push(mark);
        Ok(text)
    };
    let c0 = comment(u, 0)?;
    let c1 = comment(u, 1)?;
    let c2 = comment(u, 2)?;
    let c3 = comment(u, 3)?;
    let c4 = comment(u, 4)?;
    let mine = mine_for(u.int_in_range(0..=4)?);
    let text = format!(
        "{bom}{c0}{newline}{{{newline}  {c1}{newline}  \"servers\": {{ {c2}{newline}    {mine}{newline}    \"other\": {{\"command\": \"other\", \"args\": [\"a\", \"b\"]}}{trailing}{newline}    {c3}{newline}  }},{newline}  \"unrelated\": [1, 2]{trailing} {c4}{newline}}}{newline}"
    );
    Ok(Drawn {
        text,
        marks,
        mine,
        newline,
        bom: !bom.is_empty(),
    })
}

/// A configuration drawn from parts: its text and what the checks need.
struct Drawn {
    text: String,
    /// The comments' marks, each of which must survive a merge.
    marks: Vec<String>,
    /// The `opentide` entry the file already has.
    mine: &'static str,
    newline: &'static str,
    /// Whether the text starts with a byte-order mark.
    bom: bool,
}

/// The comment holding `mark` at place `at`: a block at an even place when
/// `block`, a line comment otherwise.
fn comment_text(block: bool, at: usize, mark: &str) -> String {
    if block && at.is_multiple_of(2) {
        format!("/* {mark} */")
    } else {
        format!("// {mark}")
    }
}

/// A configuration written from drawn parts, and what must survive.
fn drawn(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let Drawn {
        text,
        marks,
        mine,
        newline,
        bom,
    } = drawn_parts(u)?;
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
        assert_eq!(out.starts_with('\u{feff}'), bom, "byte-order mark: {out:?}");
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

#[cfg(test)]
mod tests {
    use super::*;

    fn value(text: &str) -> Result<Value, String> {
        serde_json::from_str(text).map_err(|e| e.to_string())
    }

    #[test]
    fn a_disagreement_is_named_for_the_leniency_that_explains_it() {
        // A missing comma, a raw line break, both, and neither.
        assert_eq!(explain("[1 2]", &value("[1,2]")), ["jsonc_missing_comma"]);
        // Two numbers with no space between them, the second signed.
        assert_eq!(
            explain("[-0.25-2]", &value("[-0.25,-2]")),
            ["jsonc_missing_comma"]
        );
        // A number ends after a leading zero: `025E-2` is `0` and `25E-2`.
        assert_eq!(explain("[025]", &value("[0,25]")), ["jsonc_missing_comma"]);
        assert_eq!(
            explain("[-025E-2,]", &value("[-0.0,0.25]")),
            ["jsonc_missing_comma"]
        );
        assert!(explain("[0.25]", &value("[0.25]")).is_empty());
        // An exponent's sign is part of its number.
        assert!(explain("[1e-2]", &value("[1e-2]")).is_empty());
        assert_eq!(
            explain("\"a\nb\"", &value("\"a\\nb\"")),
            ["jsonc_control_character"]
        );
        assert_eq!(
            explain("[\"a\nb\" 2]", &value("[\"a\\nb\",2]")),
            ["jsonc_missing_comma", "jsonc_control_character"]
        );
        assert_eq!(explain("[1,2]", &value("[1,3]")), ["jsonc_reference"]);
        assert_eq!(explain("[1,2]", &Err("no".into())), ["jsonc_reference"]);
        assert!(explain("[1,2,]", &value("[1,2]")).is_empty());
        // A comma with no value before it is not a trailing one.
        assert!(explain("{,}", &Err("refused".into())).is_empty());
        assert!(explain("[,]", &Err("refused".into())).is_empty());
        assert!(explain("[1,,]", &Err("refused".into())).is_empty());
        // A raw tab is a control character like the rest.
        assert_eq!(
            explain("\"a\tb\"", &value("\"a\\tb\"")),
            ["jsonc_control_character"]
        );
        // Single quotes, alone and with another leniency.
        assert_eq!(explain("'abc'", &value("\"abc\"")), ["jsonc_single_quote"]);
        assert_eq!(
            explain("{'a': \"b\"}", &value("{\"a\":\"b\"}")),
            ["jsonc_single_quote"]
        );
        assert_eq!(
            explain("'it\\'s'", &value("\"it's\"")),
            ["jsonc_single_quote"]
        );
        assert_eq!(
            explain("['a' 'b']", &value("[\"a\",\"b\"]")),
            ["jsonc_missing_comma", "jsonc_single_quote"]
        );
    }

    /// The three leniencies of #2841, #2855 and #2869 are fixed and have no row
    /// in `known.toml`: a tolerant scope hides none of them, nor any other
    /// disagreement.
    #[test]
    fn no_disagreement_is_hidden_by_a_row() {
        let _scope = crate::known::Scope::enter("jsonc", false);
        for (text, lenient_reading) in [
            ("[1 2]", "[1,2]"),
            ("\"a\nb\"", "\"a\\nb\""),
            ("'abc'", "\"abc\""),
            ("[1,2]", "[1,3]"),
        ] {
            let result = std::panic::catch_unwind(|| compare(text, &value(lenient_reading)));
            assert!(result.is_err(), "{text:?}: a disagreement was tolerated");
        }
        let other = std::panic::catch_unwind(|| compare("{\"a\":1}", &Err("refused".into())));
        assert!(other.is_err(), "a refusal was tolerated");
    }

    /// Bytes a seed draws from: a spread that reaches every choice.
    fn bytes_of(seed: u32) -> Vec<u8> {
        let mut state = seed.wrapping_mul(2_654_435_761).wrapping_add(12345);
        (0..600)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 17;
                state ^= state << 5;
                state.to_le_bytes()[1]
            })
            .collect()
    }

    fn kinds(value: &Gen, seen: &mut std::collections::BTreeSet<String>) {
        match value {
            Gen::Null => seen.insert("null".into()),
            Gen::Bool(_) => seen.insert("bool".into()),
            Gen::Number(n) => seen.insert(format!("number {n}")),
            Gen::Str(s) => seen.insert(format!("string {s}")),
            Gen::Array(items) => {
                for item in items {
                    kinds(item, seen);
                }
                seen.insert("array".into())
            }
            Gen::Object(members) => {
                for (_, item) in members {
                    kinds(item, seen);
                }
                seen.insert("object".into())
            }
        };
    }

    #[test]
    fn a_drawn_document_is_read_by_the_strict_reference_as_the_value_it_was_drawn_from() {
        let mut seen = std::collections::BTreeSet::new();
        for seed in 0..400 {
            let bytes = bytes_of(seed);
            let mut u = Unstructured::new(&bytes);
            let Ok(drawn) = super::value(&mut u, 0) else {
                continue;
            };
            let Ok(text) = render(&mut u, &drawn) else {
                continue;
            };
            kinds(&drawn, &mut seen);
            // `back\slash` is not a JSON escape: no reader reads that value.
            let mut mine = std::collections::BTreeSet::new();
            kinds(&drawn, &mut mine);
            if mine.contains("string back\\slash") {
                continue;
            }
            // Strict: a value with no comma after it is a refusal, so a
            // document that leaves one out is not the value.
            assert_eq!(
                model(&text, Lenient::default()),
                Some(to_json(&drawn)),
                "{text:?}"
            );
        }
        for kind in [
            "null",
            "bool",
            "array",
            "object",
            "number 1e3",
            "string ",
            "string a // b",
            "string é😀",
        ] {
            assert!(seen.contains(kind), "{kind} was never drawn: {seen:?}");
        }
    }

    #[test]
    fn the_first_byte_picks_an_operation_and_where_the_file_comes_from() {
        assert_eq!(
            (0..=11).map(operation).collect::<Vec<_>>(),
            [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]
        );
        assert_eq!(operation(255), 3);
        assert!(raw_file(0) && raw_file(3) && !raw_file(4) && !raw_file(15));
        assert!(raw_file(16) && !raw_file(20) && !raw_file(255));
    }

    #[test]
    fn a_drawn_template_is_the_mcp_one_the_recommendations_or_the_document() {
        let value = Gen::Object(vec![("x".to_owned(), Gen::Number("7".to_owned()))]);
        assert!(template_for(0, &value).to_compact().contains("\"servers\""));
        assert!(
            template_for(1, &value)
                .to_compact()
                .contains("recommendations")
        );
        assert_eq!(template_for(2, &value).to_compact(), "{\"x\":7}");
        assert_eq!(template_for(7, &value).to_compact(), "{\"x\":7}");
    }

    #[test]
    fn a_drawn_entry_of_the_users_is_each_of_the_five_kinds() {
        assert_eq!(mine_for(0), "");
        assert!(mine_for(1).contains("null"));
        assert!(mine_for(2).contains("/custom/opentide"));
        assert!(mine_for(3).contains("/mine"));
        assert!(mine_for(4).contains("not an object"));
        assert_eq!(mine_for(9), mine_for(4));
    }

    #[test]
    fn the_target_reads_the_input_it_is_given() {
        for first in [0_u8, 1, 2, 4, 8, 16, 100, 255] {
            let mut bytes = vec![first];
            bytes.extend_from_slice(&bytes_of(u32::from(first)));
            let mut u = Unstructured::new(&bytes);
            assert!(target(&mut u).is_ok(), "{first}");
            assert!(u.len() < bytes.len() - 1, "{first} read nothing");
        }
    }

    #[test]
    fn a_merge_is_returned_and_held_to_what_a_merge_keeps() {
        let template = Json::parse(TEMPLATE).expect("the template");
        let text = "{\"a\": 1}";
        let out = merged(text, &template, false).expect("a merge");
        assert!(
            out.contains("\"servers\"") && out.contains("\"a\": 1"),
            "{out}"
        );
        assert_eq!(merged(text, &template, true).map(|m| m == out), Some(true));
        // A file setup refuses is no merge.
        assert_eq!(merged("{\"a\": ", &template, false), None);
        let fails = |out: &str| {
            std::panic::catch_unwind(|| {
                let template = Json::parse(TEMPLATE).expect("the template");
                check_merge("{\"a\": 1, \"z\": 2}", &template, false, out);
            })
            .is_err()
        };
        // Not a document; a key of the file's changed or lost; the template
        // not merged in.
        assert!(fails("{\"a\": "));
        assert!(fails("{\"a\": 1, \"servers\": {}}"));
        assert!(fails("{\"a\": 2, \"z\": 2, \"servers\": {}}"));
        assert!(fails("{\"a\": 1, \"z\": 2}"));
    }

    #[test]
    fn a_merge_that_changed_no_value_that_rewrote_the_bytes_is_caught() {
        let template = Json::parse(r#"{"x": 1}"#).expect("a template");
        let held = |text: &str, out: &str| {
            let template = template.clone();
            let (text, out) = (text.to_owned(), out.to_owned());
            std::panic::catch_unwind(move || check_merge(&text, &template, false, &out)).is_ok()
        };
        assert!(held("{\"x\": 1}", "{\"x\": 1}"));
        assert!(!held("{\"x\": 1}", "{\"x\":1}"));
    }

    /// A lone `\r` ends a line comment for both readers (`jsonc_random` found
    /// them apart once jsonc-parser 0.34 read it so).
    #[test]
    fn a_lone_carriage_return_ends_a_line_comment_for_both_readers() {
        let _ = reference(" [\"text\" // \rc8\r\n] ");
        let _ = reference("\u{feff}\"text\" // c9\r,\n");
        assert_eq!(
            reference("[\"text\" // c\r]"),
            Ok(serde_json::json!(["text"]))
        );
    }

    #[test]
    fn comments_go_and_a_string_that_looks_like_one_stays() {
        let plain = Lenient::default();
        let quotes = Lenient {
            single_quotes: true,
            ..Lenient::default()
        };
        assert_eq!(strip_comments("1 // c", plain).as_deref(), Some("1 "));
        assert_eq!(strip_comments("1 // c\n2", plain).as_deref(), Some("1 \n2"));
        assert_eq!(strip_comments("1 // c\r2", plain).as_deref(), Some("1 \r2"));
        assert_eq!(
            strip_comments("1 // c\r\n2", plain).as_deref(),
            Some("1 \r\n2")
        );
        assert_eq!(strip_comments("1/* c */2", plain).as_deref(), Some("1 2"));
        assert_eq!(strip_comments("/* c *", plain), None);
        assert_eq!(strip_comments("/* c", plain), None);
        assert_eq!(strip_comments("/**/", plain).as_deref(), Some(" "));
        assert_eq!(
            strip_comments("\"a // b\"", plain).as_deref(),
            Some("\"a // b\"")
        );
        assert_eq!(
            strip_comments("\"a\\\"//\"", plain).as_deref(),
            Some("\"a\\\"//\"")
        );
        assert_eq!(strip_comments("\u{feff}1", plain).as_deref(), Some("1"));
        // A single-quoted string, as one in double quotes, only when shared.
        assert_eq!(strip_comments("'a'", plain).as_deref(), Some("'a'"));
        assert_eq!(strip_comments("'a'", quotes).as_deref(), Some("\"a\""));
        assert_eq!(strip_comments("'a", quotes), None);
        assert_eq!(strip_comments("'", quotes), None);
        assert_eq!(
            strip_comments("'it\\'s'", quotes).as_deref(),
            Some("\"it's\"")
        );
        assert_eq!(
            strip_comments("'a\\nb'", quotes).as_deref(),
            Some("\"a\\nb\"")
        );
        assert_eq!(
            strip_comments("'a\"b'", quotes).as_deref(),
            Some("\"a\\\"b\"")
        );
        assert_eq!(
            strip_comments("'// x'", quotes).as_deref(),
            Some("\"// x\"")
        );
    }

    #[test]
    fn a_raw_file_ends_at_the_first_nul_and_the_template_follows() {
        let compact = |json: &Json| json.to_compact();
        let mcp = compact(&Json::parse(TEMPLATE).expect("the template"));
        let (text, template) = raw_parts(b"{}\0{\"a\":1}");
        assert_eq!(
            (text.as_str(), compact(&template).as_str()),
            ("{}", "{\"a\":1}")
        );
        let (text, template) = raw_parts(b"{\"b\": 2}");
        assert_eq!(
            (text.as_str(), compact(&template)),
            ("{\"b\": 2}", mcp.clone())
        );
        // A second NUL belongs to the template, which then is no JSON.
        let (text, template) = raw_parts(b"ab\0cd\0e");
        assert_eq!((text.as_str(), compact(&template)), ("ab", mcp.clone()));
        let (text, template) = raw_parts(b"\0[1]");
        assert_eq!((text.as_str(), compact(&template).as_str()), ("", "[1]"));
        let (text, template) = raw_parts(b"");
        assert_eq!((text.as_str(), compact(&template)), ("", mcp));
    }

    #[test]
    fn an_operation_is_a_merge_a_merge_keeping_entries_or_an_edit() {
        let template = Json::parse(TEMPLATE).expect("the template");
        let custom = r#"{"servers": {"opentide": {"command": "/custom/opentide"}}}"#;
        let replaced = merged(custom, &template, false);
        let kept = merged(custom, &template, true);
        assert!(replaced.is_some() && kept.is_some());
        assert_ne!(replaced, kept, "the two merges differ on a custom entry");
        assert_eq!(apply(0, custom, &template), replaced);
        assert_eq!(apply(1, custom, &template), kept);
        let edit = apply(2, "{\"a\": 1}", &template).expect("an edit");
        assert!(
            edit.contains("\"fuzz\": 1") || edit.contains("\"fuzz\":1"),
            "{edit}"
        );
        assert_eq!(apply(3, "{\"a\": 1}", &template), Some(edit));
        assert_eq!(apply(2, "{\"a\": ", &template), None);
    }

    #[test]
    fn a_drawn_configuration_is_read_to_a_few_bytes_and_a_file_to_the_end() {
        // Operation 3 draws its own file and reads only what it draws.
        let mut bytes = vec![3_u8];
        bytes.extend_from_slice(&bytes_of(3));
        let mut u = Unstructured::new(&bytes);
        assert!(target(&mut u).is_ok());
        assert!(!u.is_empty(), "operation 3 read the whole input");
        // Operations 0 to 2 on a raw file take the rest.
        for first in [0_u8, 1, 2] {
            let mut bytes = vec![first];
            bytes.extend_from_slice(b"{\"a\": 1}");
            let mut u = Unstructured::new(&bytes);
            assert!(target(&mut u).is_ok());
            assert_eq!(u.len(), 0, "operation {first} left bytes");
        }
    }

    fn nesting(value: &Gen) -> usize {
        match value {
            Gen::Array(items) => 1 + items.iter().map(nesting).max().unwrap_or(0),
            Gen::Object(members) => 1 + members.iter().map(|(_, v)| nesting(v)).max().unwrap_or(0),
            _ => 0,
        }
    }

    #[test]
    fn a_drawn_value_nests_at_most_three_levels_and_reaches_three() {
        let mut deepest = 0;
        for seed in 0..800 {
            let bytes = bytes_of(seed);
            let Ok(drawn) = super::value(&mut Unstructured::new(&bytes), 0) else {
                continue;
            };
            deepest = deepest.max(nesting(&drawn));
            assert!(nesting(&drawn) <= 3, "{drawn:?}");
        }
        assert_eq!(deepest, 3);
    }

    fn keys_are_unique(value: &Gen, wide: &mut usize) -> bool {
        match value {
            Gen::Array(items) => items.iter().all(|i| keys_are_unique(i, wide)),
            Gen::Object(members) => {
                *wide += usize::from(members.len() >= 2);
                let mut keys: Vec<&String> = members.iter().map(|(k, _)| k).collect();
                keys.sort();
                keys.dedup();
                keys.len() == members.len() && members.iter().all(|(_, v)| keys_are_unique(v, wide))
            }
            _ => true,
        }
    }

    #[test]
    fn a_drawn_object_has_each_key_once_and_often_several_keys() {
        let mut wide = 0;
        for seed in 0..800 {
            let bytes = bytes_of(seed);
            let Ok(drawn) = super::value(&mut Unstructured::new(&bytes), 0) else {
                continue;
            };
            assert!(keys_are_unique(&drawn, &mut wide), "{drawn:?}");
        }
        assert!(wide > 50, "{wide} objects with two keys or more");
    }

    #[test]
    fn padding_between_tokens_is_nothing_a_space_a_break_or_a_comment() {
        let mut seen = std::collections::BTreeSet::new();
        for seed in 0..600 {
            let bytes = bytes_of(seed);
            let Ok(text) = pad(&mut Unstructured::new(&bytes), "\n") else {
                continue;
            };
            seen.insert(match text.as_str() {
                "" => "nothing",
                " " => "space",
                "\n" => "break",
                t if t.starts_with(" // c") => "line comment",
                t if t.starts_with("/* c") => "block comment",
                t if t.contains("/* a") => "long block",
                other => panic!("{other:?}"),
            });
        }
        assert_eq!(seen.len(), 6, "{seen:?}");
    }

    #[test]
    fn a_last_item_has_a_trailing_comma_one_time_in_four_and_never_a_missing_one_between() {
        for shape in [
            Gen::Array(vec![Gen::Number("1".to_owned())]),
            Gen::Object(vec![("a".to_owned(), Gen::Number("1".to_owned()))]),
        ] {
            let (mut with, mut without) = (0, 0);
            for seed in 0..400 {
                let bytes = bytes_of(seed);
                let mut out = String::new();
                write_value(&mut Unstructured::new(&bytes), &shape, "\n", &mut out)
                    .expect("written");
                if out.contains(',') {
                    with += 1;
                } else {
                    without += 1;
                }
            }
            assert!(
                with > 20 && without > with,
                "{with} with, {without} without"
            );
        }
    }

    #[test]
    fn a_mutation_deletes_replaces_or_inserts_one_byte() {
        let mut empty = String::new();
        mutate(&mut Unstructured::new(&[1, 2, 3, 4]), &mut empty).expect("mutated");
        assert_eq!(empty, "");
        let (mut shorter, mut longer, mut same_len, mut unchanged) = (0, 0, 0, 0);
        for seed in 0..600 {
            let bytes = bytes_of(seed);
            let mut text = "abcdef".to_owned();
            mutate(&mut Unstructured::new(&bytes), &mut text).expect("mutated");
            match text.len().cmp(&6) {
                std::cmp::Ordering::Less => {
                    shorter += 1;
                    assert_eq!(text.len(), 5);
                }
                std::cmp::Ordering::Greater => {
                    longer += 1;
                    assert_eq!(text.len(), 7);
                }
                std::cmp::Ordering::Equal => {
                    same_len += 1;
                    unchanged += usize::from(text == "abcdef");
                }
            }
        }
        assert!(
            shorter > 50 && longer > 50 && same_len > 50,
            "{shorter} {longer} {same_len}"
        );
        assert!(unchanged < same_len, "a replacement never changed a byte");
    }

    #[test]
    fn a_block_comment_ends_only_at_a_star_and_a_slash_together() {
        let plain = Lenient::default();
        assert_eq!(strip_comments("/* a * b */1", plain).as_deref(), Some(" 1"));
        assert_eq!(strip_comments("/* a / b */1", plain).as_deref(), Some(" 1"));
        assert_eq!(strip_comments("/* ** */1", plain).as_deref(), Some(" 1"));
        assert_eq!(strip_comments("/* a *", plain), None);
    }

    #[test]
    fn a_comma_is_put_between_two_values_that_have_none() {
        for (text, expected) in [
            ("[1 [2]]", "[1 ,[2]]"),
            ("[1] [2]", "[1] ,[2]"),
            ("{} {}", "{} ,{}"),
            (r#"["a" {"b":1}]"#, r#"["a" ,{"b":1}]"#),
            ("[1 2]", "[1 ,2]"),
            (r#"{"a":1 "b":2}"#, r#"{"a":1 ,"b":2}"#),
            ("[{} 1]", "[{} ,1]"),
            ("[[] []]", "[[] ,[]]"),
            ("[1,2]", "[1,2]"),
            ("[]", "[]"),
        ] {
            assert_eq!(insert_missing_commas(text), expected, "{text}");
        }
    }

    #[test]
    fn a_raw_control_in_a_string_is_written_as_its_escape_and_a_space_is_not_one() {
        assert_eq!(escape_controls("\"a b\"", true), "\"a b\"");
        assert_eq!(escape_controls("\"a\tb\"", true), "\"a\\u0009b\"");
        assert_eq!(
            escape_controls("\"a\u{1f}b\" x\u{1}", true),
            "\"a\\u001fb\" x\u{1}"
        );
        assert_eq!(escape_controls("\"a\\\n\"", true), "\"a\\\n\"");
        assert_eq!(escape_controls("\"a\tb\"", false), "\"a\tb\"");
    }

    #[test]
    fn a_reference_read_returns_what_the_parser_said_and_a_merge_of_nothing_the_text() {
        assert_eq!(reference("[1, 2]"), Ok(serde_json::json!([1, 2])));
        assert_eq!(
            reference("{\"a\": /* c */ 1,}"),
            Ok(serde_json::json!({"a": 1}))
        );
        assert!(reference("[1,").is_err());
        assert_eq!(
            round_trips("{\"a\": 1} // c"),
            Some("{\"a\": 1} // c".to_owned())
        );
        assert_eq!(round_trips("{}"), Some("{}".to_owned()));
        assert_eq!(round_trips("{\"a\": "), None);
    }

    #[test]
    fn a_comment_is_a_block_at_an_even_place_when_asked_and_a_line_otherwise() {
        assert_eq!(comment_text(true, 0, "m"), "/* m */");
        assert_eq!(comment_text(true, 2, "m"), "/* m */");
        assert_eq!(comment_text(true, 1, "m"), "// m");
        assert_eq!(comment_text(false, 0, "m"), "// m");
        assert_eq!(comment_text(false, 2, "m"), "// m");
    }

    #[test]
    fn a_drawn_configuration_has_the_comments_the_bom_and_the_endings_its_draws_say() {
        // Draws that are all false: no comment, no mark, LF, no BOM.
        let plain = drawn_parts(&mut Unstructured::new(&[0; 64])).expect("parts");
        assert!(
            plain.marks.is_empty() && !plain.bom && plain.newline == "\n",
            "{:?}",
            plain.marks
        );
        assert!(!plain.text.contains("//") && !plain.text.contains("/*"));
        // Draws that are all true: five comments, a BOM, CRLF, a trailing comma.
        let full = drawn_parts(&mut Unstructured::new(&[0xff; 64])).expect("parts");
        assert_eq!(full.marks.len(), 5);
        assert!(full.bom && full.newline == "\r\n");
        assert!(full.text.starts_with('\u{feff}'));
        assert!(full.text.contains("/* mark-0-"), "{}", full.text);
        assert!(full.text.contains("// mark-1-"), "{}", full.text);
        assert!(
            full.text.contains("\"unrelated\": [1, 2], "),
            "a trailing comma: {}",
            full.text
        );
        assert!(!plain.text.contains("[1, 2],"));
        for mark in &full.marks {
            assert!(full.text.contains(mark.as_str()));
        }
    }
}

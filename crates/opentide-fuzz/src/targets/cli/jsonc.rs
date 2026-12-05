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
use crate::oracles;

/// The template an MCP host's file is merged with.
const TEMPLATE: &str = r#"{"servers":{"opentide":{"type":"stdio","command":"opentide","args":["mcp","start"],"env":{"OPENTIDE_REPO_ROOT":"/ws"}}}}"#;

/// The target. The first byte picks the operation (0 `merge`, 1
/// `merge_keeping_entries`, 2 `edit`, 3 a drawn configuration through both
/// merges), and for 0 to 2 the rest is the file, `\0`, and the template (a
/// JSON object; none: the MCP one).
pub fn target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let op = u.arbitrary::<u8>()? % 4;
    if op == 3 {
        return drawn(u);
    }
    let bytes = rest(u);
    let (text, template) = match bytes.iter().position(|b| *b == 0) {
        Some(at) => (&bytes[..at], &bytes[at + 1..]),
        None => (bytes, TEMPLATE.as_bytes()),
    };
    let text = String::from_utf8_lossy(text).into_owned();
    let template = String::from_utf8_lossy(template).into_owned();
    let template =
        Json::parse(&template).unwrap_or_else(|_| Json::parse(TEMPLATE).unwrap_or(Json::Null));
    let _read = jsonc::parse(&text);
    match op {
        0 => merged(&text, &template, false),
        1 => merged(&text, &template, true),
        _ => edited(&text),
    }
    Ok(())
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

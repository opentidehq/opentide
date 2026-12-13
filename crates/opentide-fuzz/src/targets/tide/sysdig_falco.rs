//! `sysdig_falco` (the nightly's reach of 2026-12-13, #3572): the Falco macros
//! and lists of `platforms/sysdig.toml` (sysdig-falco-1.0 rev. 3, #3493,
//! #3560), through every reader of the file.
//!
//! A mode byte ([`objects::mode`]): raw, the rest is the file's text, judged
//! against the tenants of the specifications' fixtures; generated, a tenant
//! snapshot (`generate::sysdig`) and a file over it
//! (`generate::sysdig_falco`), with a state file for some tenants.
//!
//! - `opentide_workspace::sysdig_falco::read` from a `MemoryFs` is `parse` of
//!   the text, and with 1.3.0's `sysdig-falco.toml` beside it, the same with
//!   `sysdig_falco_file_moved` first;
//! - every span of every entry and issue lies in the text, on character
//!   boundaries, and an entry's `name` (and each string item of a list),
//!   decoded by `opentide_analysis::toml_string`, is what the reader read;
//! - every name a condition `references` is one of its `identifiers`;
//! - `opentide_analysis::sysdig_falco::diagnostics` keeps every issue's code,
//!   places every finding in the text, and gives the same twice;
//!   `highlight_tokens` are in the text, in order, apart, one line each;
//! - generated: a file with no fault reads without an issue and gives back the
//!   entries it wrote; one with a fault has an issue; a state file saved
//!   loads as itself (or is refused, when an id is no canonical integer);
//! - the editor (`MessageSession`, the file open at its place in a workspace
//!   that holds the snapshots): hover over each name, completion in each
//!   `tenants` array and a diagnostic pull answer without `-32603`, and
//!   every range they give lies in the text.

use std::path::Path;

use arbitrary::Unstructured;
use opentide_analysis::sysdig_falco::{diagnostics, highlight_tokens};
use opentide_analysis::toml_string;
use opentide_core::sysdig::Tenants;
use opentide_workspace::MemoryFs;
use opentide_workspace::catalogs::sysdig as catalog;
use opentide_workspace::sysdig_falco::{
    self as reader, Body, Entry, Kind, Read, Span, State, StateEntry,
};
use serde_json::{Value, json};

use super::objects::{self, Mode};
use crate::generate::{self, Draw};
use crate::input::text;
use crate::{known, oracles};

/// The workspace the file is read in, in memory.
const ROOT: &str = "/ws";

/// The tenants a raw file is judged against: the specifications' fixtures
/// name `sysdig-eu3` and `sysdig-us2`, the generator `eu3` and `us2`.
const RAW_TENANTS: [&str; 4] = ["sysdig-eu3", "sysdig-us2", "eu3", "us2"];

/// The target: see the module.
pub fn run(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    match objects::mode(u) {
        Mode::Raw => {
            let text = text(u);
            let tenants: Vec<String> = RAW_TENANTS.iter().map(|t| (*t).to_owned()).collect();
            let read = check(text, &tenants, None);
            editor(text, &read, &[]);
        }
        Mode::Generated => generated(u),
    }
    Ok(())
}

fn generated(u: &mut Unstructured<'_>) {
    let mut draw = Draw::new(u);
    let (files, names) = generate::sysdig::snapshot(&mut draw);
    let drawn = generate::sysdig_falco::file(&mut draw);
    let fs = MemoryFs::new();
    for (path, body) in &files {
        fs.write(Path::new(ROOT).join(path), body.as_str());
    }
    for tenant in &names.tenants {
        if draw.chance(1, 2) {
            states(&mut draw, &fs, tenant, &drawn);
        }
    }
    let snapshots = catalog::tenant_names(&fs, Path::new(ROOT), |_, _| {});
    let read = check(&drawn.text, &drawn.tenants, Some(&snapshots));
    as_written(&drawn, &read);
    editor(&drawn.text, &read, &files);
}

/// The entries of `drawn` as `tenant`'s state file records them, saved and
/// loaded back.
fn states(
    draw: &mut Draw<'_, '_>,
    fs: &MemoryFs,
    tenant: &str,
    drawn: &generate::sysdig_falco::File,
) {
    let mut state = State::empty(tenant);
    let mut canonical = true;
    for entry in &drawn.entries {
        if !draw.chance(1, 2) {
            continue;
        }
        let id = if draw.chance(1, 10) {
            canonical = false;
            format!("0{}", draw.range(0, 99))
        } else {
            draw.range(1, 9_999_999).to_string()
        };
        let key = reader::Key {
            kind: if entry.macro_ {
                Kind::Macro
            } else {
                Kind::List
            },
            name: entry.name.clone(),
            append: entry.append,
        };
        let version = draw.chance(1, 3).then(|| draw.range(1, 9).unsigned_abs());
        state.put(StateEntry::new(&key, id, version));
    }
    if reader::save_state(fs, Path::new(ROOT), &state).is_err() {
        known::fail(
            "sysdig_falco_state_save",
            "a state file was not saved in memory",
        );
        return;
    }
    let loaded = reader::load_state(fs, Path::new(ROOT), tenant);
    match (&loaded, state.entries.is_empty(), canonical) {
        // Saving no entries deletes the file: it loads as empty.
        (Ok(back), true, _) | (Ok(back), false, true) if *back == state => {}
        (Err(_), false, false) => {}
        _ => known::fail(
            "sysdig_falco_state_round_trip",
            &format!("saved {state:?}, loaded {loaded:?}"),
        ),
    }
}

/// The readers of `text` against `tenants` and `snapshots`, held to one
/// another; returns what the file reader read.
fn check(text: &str, tenants: &[String], snapshots: Option<&Tenants>) -> Read {
    let read = reader::parse(text, tenants);
    same_on_disk(text, tenants, &read);
    for issue in &read.issues {
        span_in(text, &issue.span, issue.code);
    }
    for entry in &read.entries {
        entry_spans(text, entry);
        decoded_as_read(text, entry);
        if let Body::Condition(condition) = &entry.body {
            let words = reader::identifiers(condition);
            for name in reader::references(condition) {
                if !words.contains(&name) {
                    known::fail(
                        "sysdig_falco_reference_not_identifier",
                        &format!("{name:?} of {condition:?} is no identifier of it"),
                    );
                }
            }
        }
    }
    let found = diagnostics(text, tenants, snapshots);
    for diagnostic in &found {
        span_in(text, &diagnostic.span, &diagnostic.code);
    }
    for issue in &read.issues {
        if !found.iter().any(|d| d.code == issue.code) {
            known::fail(
                "sysdig_falco_issue_dropped",
                &format!(
                    "the reader's {} is not among the file's findings",
                    issue.code
                ),
            );
        }
    }
    oracles::deterministic(text.as_bytes(), || {
        format!("{:?}", diagnostics(text, tenants, snapshots))
    });
    tokens(text);
    read
}

/// `read` from a filesystem is `parse` of its text; 1.3.0's file beside it
/// adds `sysdig_falco_file_moved`, first, and changes nothing else.
fn same_on_disk(text: &str, tenants: &[String], parsed: &Read) {
    let fs = MemoryFs::new();
    fs.write(Path::new(ROOT).join(reader::FILE), text);
    let on_disk = reader::read(&fs, Path::new(ROOT), tenants);
    if on_disk != *parsed {
        known::fail(
            "sysdig_falco_read_differs",
            "read from disk is not parse of the text",
        );
    }
    fs.write(Path::new(ROOT).join(reader::MOVED_FILE), "");
    let moved = reader::read(&fs, Path::new(ROOT), tenants);
    let first = moved.issues.first().map(|issue| issue.code);
    if first != Some(reader::MOVED_CODE)
        || moved.issues.get(1..) != Some(&parsed.issues[..])
        || moved.entries != parsed.entries
    {
        known::fail(
            "sysdig_falco_moved_file",
            "the moved file's issue is not first, or it changed the rest",
        );
    }
}

/// `span` lies in `text`, from one character boundary to another.
fn span_in(text: &str, span: &Span, what: &str) -> bool {
    let ok = span.start <= span.end
        && span.end <= text.len()
        && text.is_char_boundary(span.start)
        && text.is_char_boundary(span.end);
    if !ok {
        known::fail(
            "sysdig_falco_span",
            &format!("{what}: {span:?} is outside a text of {} bytes", text.len()),
        );
    }
    ok
}

fn entry_spans(text: &str, entry: &Entry) {
    let mut spans = vec![
        &entry.span,
        &entry.name_span,
        &entry.body_span,
        &entry.tenants_span,
    ];
    spans.extend(&entry.tenant_spans);
    spans.extend(&entry.item_spans);
    spans.extend(entry.description_span.iter());
    spans.extend(entry.append_span.iter());
    spans.extend(entry.enabled_span.iter());
    for span in spans {
        span_in(text, span, &entry.name);
    }
}

/// The `name` and each item of a list, decoded where the reader says they
/// are written, are what it read; each decoded byte maps into its string.
fn decoded_as_read(text: &str, entry: &Entry) {
    let mut pairs = vec![(&entry.name_span, entry.name.as_str())];
    if let Body::Items(items) = &entry.body
        && items.len() == entry.item_spans.len()
    {
        pairs.extend(
            entry
                .item_spans
                .iter()
                .zip(items.iter().map(String::as_str)),
        );
    }
    for (span, value) in pairs {
        if !span_in(text, span, value) {
            continue;
        }
        let Some(raw) = text.get(span.clone()) else {
            continue;
        };
        // A value that is no string (a number item, a name of another type)
        // decodes to nothing.
        let Some(decoded) = toml_string::decode(raw, span.start) else {
            continue;
        };
        if decoded.text != value {
            known::fail(
                "sysdig_falco_decoded_differs",
                &format!(
                    "{raw:?} decodes to {:?}, the reader read {value:?}",
                    decoded.text
                ),
            );
        }
        if decoded
            .starts
            .iter()
            .zip(&decoded.ends)
            .any(|(start, end)| start > end || *start < span.start || *end > span.end)
        {
            known::fail(
                "sysdig_falco_decoded_place",
                &format!("a byte of {raw:?} maps outside {span:?}"),
            );
        }
    }
}

/// The highlight tokens lie in the text, in order, apart, one line each.
fn tokens(text: &str) {
    let mut end = 0;
    for token in highlight_tokens(text) {
        let span = token.span.start..token.span.end;
        if !span_in(text, &span, &token.capture) {
            return;
        }
        let one_line = text.get(span.clone()).is_some_and(|t| !t.contains('\n'));
        if span.start < end || span.start == span.end || !one_line {
            known::fail(
                "sysdig_falco_tokens",
                &format!(
                    "token {span:?} ({}) overlaps, is empty or spans lines",
                    token.capture
                ),
            );
        }
        end = span.end;
    }
}

/// A generated file reads as written: with no fault, no issue and the
/// entries it wrote; with one, at least one issue.
fn as_written(drawn: &generate::sysdig_falco::File, read: &Read) {
    if drawn.fault {
        if read.issues.is_empty() {
            known::fail(
                "sysdig_falco_fault_missed",
                "a file with a fault read clean",
            );
        }
        return;
    }
    let mut want = drawn.entries.clone();
    let mut got: Vec<generate::sysdig_falco::Written> = read
        .entries
        .iter()
        .map(|entry| generate::sysdig_falco::Written {
            macro_: entry.kind() == Kind::Macro,
            name: entry.name.clone(),
            append: entry.append,
            enabled: entry.enabled,
        })
        .collect();
    want.sort();
    got.sort();
    if !read.issues.is_empty() || got != want {
        known::fail(
            "sysdig_falco_clean_file",
            &format!(
                "a file with no fault read {:?}, entries {got:?}",
                read.issues
            ),
        );
    }
}

/// The editor on the file, open at its place in a scratch workspace that
/// holds `files` (the snapshots): hover over each name, completion in each
/// `tenants` array, a diagnostic pull.
fn editor(text: &str, read: &Read, files: &[(String, String)]) {
    let Ok(scratch) = tempfile::tempdir() else {
        return;
    };
    let base = scratch.path();
    for (path, body) in files {
        write(&base.join(path), body);
    }
    let file = base.join(reader::FILE);
    write(&file, text);
    let uri = opentide_lsp::uri::path_to_uri(&file.display().to_string());
    let root = opentide_lsp::uri::path_to_uri(&base.display().to_string());
    let mut session = opentide_lsp::MessageSession::new();
    let mut id = 0u64;
    let mut ask = |session: &mut opentide_lsp::MessageSession, method: &str, params: Value| {
        id += 1;
        let message = json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params });
        answered(text, &session.handle(&message.to_string()));
    };
    ask(
        &mut session,
        "initialize",
        json!({
            "processId": null,
            "rootUri": root,
            "capabilities": { "textDocument": { "diagnostic": {} } },
        }),
    );
    notify(&mut session, "initialized", json!({}), text);
    notify(
        &mut session,
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "toml", "version": 1, "text": text } }),
        text,
    );
    let mut offsets = Vec::new();
    for entry in read.entries.iter().take(8) {
        offsets.push(entry.name_span.start.saturating_add(1));
        offsets.push(entry.tenants_span.end.saturating_sub(1));
        offsets.extend(entry.tenant_spans.first().map(|span| span.start + 1));
    }
    for offset in offsets {
        let position = position(text, offset);
        let at = json!({ "textDocument": { "uri": uri }, "position": position });
        ask(&mut session, "textDocument/hover", at.clone());
        ask(&mut session, "textDocument/completion", at);
    }
    ask(
        &mut session,
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": uri } }),
    );
    ask(&mut session, "shutdown", Value::Null);
    notify(&mut session, "exit", Value::Null, text);
}

fn write(path: &Path, body: &str) {
    if let Some(parent) = path.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    let _ = std::fs::write(path, body);
}

fn notify(session: &mut opentide_lsp::MessageSession, method: &str, params: Value, text: &str) {
    let message = json!({ "jsonrpc": "2.0", "method": method, "params": params });
    answered(text, &session.handle(&message.to_string()));
}

/// No answer is an internal error, and every range a diagnostic or a hover
/// gives lies in the text ([`oracles::ranges_valid`]).
fn answered(text: &str, replies: &[String]) {
    for reply in replies {
        let Ok(message) = serde_json::from_str::<Value>(reply) else {
            known::fail(
                "sysdig_falco_editor_json",
                "the server wrote a message that is no JSON",
            );
            continue;
        };
        if message["error"]["code"] == json!(-32603) {
            known::fail(
                "sysdig_falco_editor_internal",
                &message["error"].to_string(),
            );
        }
        let mut ranges = Vec::new();
        collect_ranges(&message, &mut ranges);
        let ranges: Vec<opentide_core::Range> = ranges.iter().filter_map(range_of).collect();
        oracles::ranges_valid(text, &ranges);
    }
}

/// An LSP range as the engine's, `None` when a number is missing or too big.
fn range_of(range: &Value) -> Option<opentide_core::Range> {
    let at = |end: &str| -> Option<opentide_core::Position> {
        Some(opentide_core::Position {
            line: u32::try_from(range[end]["line"].as_u64()?).ok()?,
            character: u32::try_from(range[end]["character"].as_u64()?).ok()?,
        })
    };
    Some(opentide_core::Range {
        start: at("start")?,
        end: at("end")?,
    })
}

/// The `range` members of the diagnostics and hovers of `message`.
fn collect_ranges(message: &Value, out: &mut Vec<Value>) {
    let result = &message["result"];
    let params = &message["params"];
    let lists = [&result["items"], &params["diagnostics"]];
    for list in lists {
        for item in list.as_array().into_iter().flatten() {
            if item["range"].is_object() {
                out.push(item["range"].clone());
            }
        }
    }
    if result["contents"].is_object() && result["range"].is_object() {
        out.push(result["range"].clone());
    }
}

/// The LSP position (UTF-16) of the byte `offset` of `text`, floored to a
/// character boundary and clamped to the text.
fn position(text: &str, offset: usize) -> Value {
    let mut offset = offset.min(text.len());
    while !text.is_char_boundary(offset) {
        offset -= 1;
    }
    let before = text.get(..offset).unwrap_or_default();
    let line = before.matches('\n').count();
    let start = before.rfind('\n').map_or(0, |at| at + 1);
    let character: usize = before
        .get(start..)
        .unwrap_or_default()
        .chars()
        .map(char::len_utf16)
        .sum();
    json!({ "line": line, "character": character })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_position_counts_utf16_units_on_its_line() {
        assert_eq!(
            position("ab\ncé😀d", 10),
            json!({ "line": 1, "character": 4 })
        );
        assert_eq!(position("ab\nc", 99), json!({ "line": 1, "character": 1 }));
        // Inside a character: floored to its start.
        assert_eq!(position("é", 1), json!({ "line": 0, "character": 0 }));
    }

    #[test]
    fn the_ranges_of_diagnostics_and_hovers_are_collected() {
        let range =
            json!({ "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 1 } });
        let mut out = Vec::new();
        collect_ranges(
            &json!({ "result": { "items": [{ "range": range }] } }),
            &mut out,
        );
        collect_ranges(
            &json!({ "params": { "diagnostics": [{ "range": range }] } }),
            &mut out,
        );
        collect_ranges(
            &json!({ "result": { "contents": {}, "range": range } }),
            &mut out,
        );
        assert_eq!(out.len(), 3);
    }
}

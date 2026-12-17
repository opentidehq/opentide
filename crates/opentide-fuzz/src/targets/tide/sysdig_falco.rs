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
//!   every range they give lies in the text;
//! - the editor on a Sysdig rule (#3604): in a workspace of the file alone, a
//!   rule object whose condition uses a macro's name (or a list's, in an `in`
//!   list) for a tenant the entry is for, hovered over that name, says the
//!   text Sysdig joins for it: the base's condition and the appends' with a
//!   space, the base's items and the appends' with `, `, under the heading
//!   and the file the hover names.

use std::path::Path;

use arbitrary::Unstructured;
use opentide_analysis::sysdig_falco::{diagnostics, highlight_tokens};
use opentide_analysis::toml_string;
use opentide_core::sysdig::{Definition, DefinitionKind, Tenants};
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
    rule_hovers(text);
}

/// The most names a file's hovers are asked of.
const HOVERED_NAMES: usize = 8;

/// The words of Falco's condition language: a name that is one is no
/// identifier the hover reads as a macro's or a list's.
const WORDS: [&str; 38] = [
    "and",
    "or",
    "not",
    "in",
    "pmatch",
    "intersects",
    "contains",
    "icontains",
    "bcontains",
    "startswith",
    "bstartswith",
    "endswith",
    "glob",
    "iglob",
    "regex",
    "exists",
    "tolower",
    "toupper",
    "b64",
    "basename",
    "len",
    "join",
    "concat",
    "getopt",
    "oneof",
    "anyof",
    "allof",
    "val",
    "true",
    "false",
    "null",
    "yes",
    "no",
    "on",
    "off",
    "evt",
    "proc",
    "fd",
];

/// The head of the rule object a hover is asked in.
const RULE_HEAD: &str = "name: Hover over a definition
metadata:
  uuid: 3e8e661b-cb66-4c02-8654-0ab0c367f8d0
  schema: rule::1.0
  version: 1
  created: '2026-11-02'
  modified: '2026-11-02'
  tlp: clear
  author: Detection Engineering
  organisation:
    uuid: 5f3c2a10-7b6e-4c1d-9a8f-2e4b6d0c1a73
    name: Detection Engineering
description: A rule that uses one name of the workspace's definitions.
configurations:
  sysdig:
    enabled: true
    schema: platform::sysdig::1.0
    status: STAGING
    source: syscall
    output: A name was used
    priority: NOTICE
";

/// A name a rule's condition can use as one word: letters, digits and `_`,
/// not starting with a digit, none of Falco's words.
fn is_plain_name(name: &str) -> bool {
    let mut chars = name.chars();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
        && !WORDS.contains(&name.to_ascii_lowercase().as_str())
}

/// A tenant name a YAML flow sequence holds as it is.
fn is_plain_tenant(tenant: &str) -> bool {
    !tenant.is_empty()
        && tenant
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
        && !WORDS.contains(&tenant.to_ascii_lowercase().as_str())
        && tenant.parse::<f64>().is_err()
}

/// The text Sysdig joins for `name` on `tenant` from the entries `definitions`
/// holds for it (sysdig-falco 1.0, Resolution): the base's, then the appends'
/// in file order, a macro's conditions with a space and a list's items with
/// `, `. `None` when the name is not one base's on the tenant, or has no
/// text.
fn joined(
    definitions: &[Definition],
    kind: DefinitionKind,
    name: &str,
    tenant: &str,
) -> Option<String> {
    let of = |append: bool| -> Vec<&Definition> {
        definitions
            .iter()
            .filter(|d| d.name == name && d.append == append && d.deploys_to(tenant))
            .collect()
    };
    let [base] = of(false)[..] else {
        return None;
    };
    let pieces = |d: &Definition| -> Vec<String> {
        match kind {
            DefinitionKind::Macro => vec![d.condition.clone()],
            DefinitionKind::List => d.items.clone(),
        }
    };
    let parts: Vec<String> = std::iter::once(base)
        .chain(of(true))
        .flat_map(pieces)
        .collect();
    let text = match kind {
        DefinitionKind::Macro => parts.join(" "),
        DefinitionKind::List => parts.join(", "),
    };
    (!text.is_empty()).then_some(text)
}

/// One hover: a rule of `tenants` that uses the macro or list `name`, and
/// what the entries give it there.
struct Question<'a> {
    kind: DefinitionKind,
    name: &'a str,
    tenants: Vec<&'a str>,
    /// The text Sysdig joins for the name on every tenant of the rule; `None`
    /// when no base defines it on any of them.
    text: Option<String>,
}

/// The names a hover is asked of, the first [`HOVERED_NAMES`] the rule's
/// condition can use as a word, each once for the tenants (a flow sequence
/// holds as they are) that have one text of it, and once for a configured
/// tenant none of its bases is for, where no bundled default defines it
/// either.
fn questions<'a>(definitions: &'a [Definition], configured: &'a [String]) -> Vec<Question<'a>> {
    let catalog = opentide_falco::Catalog::cached();
    let mut asked: Vec<Question<'a>> = Vec::new();
    let mut names = 0;
    for definition in definitions {
        let (kind, name) = (definition.kind, definition.name.as_str());
        let clash = definitions
            .iter()
            .any(|d| d.name == definition.name && d.kind != kind);
        let seen = asked.iter().any(|q| q.kind == kind && q.name == name);
        if clash || seen || !is_plain_name(name) || names >= HOVERED_NAMES {
            continue;
        }
        names += 1;
        let mut tenants: Vec<&str> = Vec::new();
        for tenant in definitions
            .iter()
            .filter(|d| d.kind == kind && d.name == name)
            .flat_map(|d| &d.tenants)
            .filter(|t| is_plain_tenant(t))
        {
            if !tenants.contains(&tenant.as_str()) {
                tenants.push(tenant);
            }
        }
        let texts: Vec<(&str, Option<String>)> = tenants
            .iter()
            .map(|t| (*t, joined(definitions, kind, name, t)))
            .collect();
        if let Some((_, Some(first))) = texts.iter().find(|(_, text)| text.is_some()) {
            let same: Vec<&str> = texts
                .iter()
                .filter(|(_, text)| text.as_ref() == Some(first))
                .map(|(t, _)| *t)
                .collect();
            asked.push(Question {
                kind,
                name,
                tenants: same,
                text: Some(first.clone()),
            });
        }
        let in_catalog = match kind {
            DefinitionKind::Macro => catalog.macros.contains_key(name),
            DefinitionKind::List => catalog.lists.contains_key(name),
        };
        // A name with no base at all is unknown, not a definition that is
        // missing on a tenant.
        let has_base = definitions
            .iter()
            .any(|d| d.kind == kind && d.name == name && !d.append);
        let lacking = configured.iter().find(|t| {
            has_base
                && is_plain_tenant(t)
                && !definitions
                    .iter()
                    .any(|d| d.kind == kind && d.name == name && !d.append && d.deploys_to(t))
        });
        if let Some(tenant) = lacking
            && !in_catalog
        {
            asked.push(Question {
                kind,
                name,
                tenants: vec![tenant.as_str()],
                text: None,
            });
        }
    }
    asked
}

/// The hover over a name of `sysdig.toml` in a Sysdig rule (#3604): for each
/// of the first macros and lists the file defines, the editor on a rule that
/// uses the name says the entries' text as Sysdig joins it, where it is
/// defined, and for a tenant with no base that it is not defined there. The
/// workspace is the file alone: no snapshot adds an entry of the name.
fn rule_hovers(text: &str) {
    let fs = MemoryFs::new();
    fs.write(Path::new(ROOT).join(reader::FILE), text);
    let Ok(workspace) = opentide_workspace::catalogs::falco::workspace(&fs, Path::new(ROOT)) else {
        return;
    };
    let definitions: Vec<Definition> = workspace.definitions.to_vec();
    let asked = questions(&definitions, &workspace.tenants);
    if asked.is_empty() {
        return;
    }
    let Ok(scratch) = tempfile::tempdir() else {
        return;
    };
    let base = scratch.path();
    write(&base.join(reader::FILE), text);
    let root = opentide_lsp::uri::path_to_uri(&base.display().to_string());
    let mut session = opentide_lsp::MessageSession::new();
    let init = json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {
        "processId": null, "rootUri": root, "capabilities": {},
    } });
    answered("", &session.handle(&init.to_string()));
    notify(&mut session, "initialized", json!({}), "");
    let mut opened: Vec<(String, String)> = Vec::new();
    for (n, question) in asked.iter().enumerate() {
        let name = question.name;
        let (what, used) = match question.kind {
            DefinitionKind::Macro => ("macro", format!("{name} and proc.tty != 0")),
            DefinitionKind::List => ("list", format!("proc.name in ({name})")),
        };
        let tenants = question.tenants.join(", ");
        let rule = format!("{RULE_HEAD}    tenants: [{tenants}]\n    condition: {used}\n");
        let path = base.join(format!("objects/rules/hover-{n}.yaml"));
        write(&path, &rule);
        let uri = opentide_lsp::uri::path_to_uri(&path.display().to_string());
        opened.push((uri.clone(), rule.clone()));
        let open = json!({ "jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            "textDocument": { "uri": uri, "languageId": "opentide-yaml", "version": 1, "text": rule },
        } });
        // Opening a rule publishes the diagnostics of the others, too: each
        // is held to the text of its own file.
        for reply in session.handle(&open.to_string()) {
            let of = serde_json::from_str::<Value>(&reply)
                .ok()
                .and_then(|message| message["params"]["uri"].as_str().map(str::to_owned));
            let own = opened
                .iter()
                .find(|(opened_uri, _)| Some(opened_uri) == of.as_ref())
                .map_or(rule.as_str(), |(_, text)| text.as_str());
            answered(own, &[reply]);
        }
        let Some(at) = rule.find(&format!("{used}\n")) else {
            continue;
        };
        let at = at + used.find(name).unwrap_or(0) + 1;
        let message = json!({ "jsonrpc": "2.0", "id": 100 + n, "method": "textDocument/hover", "params": {
            "textDocument": { "uri": uri }, "position": position(&rule, at),
        } });
        let replies = session.handle(&message.to_string());
        answered(&rule, &replies);
        let hover = replies
            .iter()
            .filter_map(|reply| serde_json::from_str::<Value>(reply).ok())
            .find(|reply| reply["id"] == json!(100 + n))
            .and_then(|reply| {
                reply["result"]["contents"]["value"]
                    .as_str()
                    .map(str::to_owned)
            });
        let head = format!("**`{name}`** ({what}, workspace definition)\n\n");
        let expected = match (&question.text, question.kind) {
            (Some(text), DefinitionKind::Macro) => format!(
                "{head}```falco\n{text}\n```\n\nDefined in `{}`.",
                reader::FILE
            ),
            (Some(text), DefinitionKind::List) => {
                format!("{head}`{text}`\n\nDefined in `{}`.", reader::FILE)
            }
            (None, _) => format!(
                "{head}Defined in `{}`.\n\nIt is not defined for {}: Sysdig has no `{name}` there.",
                reader::FILE,
                opentide_falco::tenants_shown(&question.tenants)
            ),
        };
        if hover.as_deref() != Some(expected.as_str()) {
            known::fail(
                "sysdig_falco_workspace_hover",
                &format!(
                    "hover over {what} {name:?} for {tenants:?} in a rule says {hover:?}, \
                     the entries of {text:?} give {expected:?}"
                ),
            );
        }
    }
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

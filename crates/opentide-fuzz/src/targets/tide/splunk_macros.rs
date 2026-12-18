//! `splunk_macros` (the nightly's reach of 2026-12-18, #3733): the search
//! macros of `platforms/splunk.toml` (splunk-macros-1.0, #3554), through the
//! reader, the call scanner, resolution, expansion and the editor's reads.
//!
//! A mode byte ([`objects::mode`]): raw, the rest is the file's text (and,
//! after a form feed, the search that calls its macros; none: a search over
//! its entries), judged against fixed tenants and no snapshot; generated, a
//! file (`generate::splunk_macros`) and a search over it, in a workspace of
//! `MemoryFs` that may hold tenants' snapshots, read the way `validate` and
//! the editor read it.
//!
//! - `opentide_workspace::splunk_macros::read` from a `MemoryFs` is `parse`
//!   of the text, and every span of every entry and issue lies in the text,
//!   on character boundaries;
//! - `opentide_analysis::splunk_macros::diagnostics` keeps every issue's code,
//!   places every finding in the text, and gives the same twice;
//! - `calls` of a search gives ordered, disjoint spans inside it;
//! - `expand` of a search on each tenant gives pieces and findings inside the
//!   text and the search, an expansion bounded by the budget, the same twice,
//!   and a source offset inside the search for every byte of it; `resolve`
//!   answers each call with a found macro or one of its four codes;
//! - the editor's reads (`query_diagnostics`, `hover`, `completions`) in the
//!   scope of the workspace answer at every call and at every offset of a
//!   short search, with every diagnostic range inside the search;
//! - generated: a file with no fault reads without an issue and gives back
//!   the entries it wrote; one with a fault has an issue; the workspace read
//!   from the `MemoryFs` holds the enabled entries and the readable
//!   snapshots.

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;

use arbitrary::Unstructured;
use opentide_analysis::splunk_macros::diagnostics;
use opentide_analysis::tide::splunk_macros as editor;
use opentide_analysis::tide::with_splunk_macros;
use opentide_core::splunk_macros::{
    MacroWorkspace, SIZE_LIMIT, Scanned, Tenant, calls, expand, resolve,
};
use opentide_workspace::MemoryFs;
use opentide_workspace::splunk_macros::{self as reader, Entry, Read};

use super::objects::{self, Mode};
use crate::generate::{self, Draw};
use crate::input::text;
use crate::{known, oracles};

/// The workspace the file is read in, in memory.
const ROOT: &str = "/ws";

/// The tenants a raw file is judged against: the ones the generator writes.
fn raw_tenants() -> Vec<Tenant> {
    generate::splunk_macros::TENANTS
        .iter()
        .map(|(name, app)| Tenant {
            name: (*name).to_owned(),
            app: (*app).to_owned(),
        })
        .collect()
}

/// The target: see the module.
pub fn run(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    match objects::mode(u) {
        Mode::Raw => {
            let whole = text(u);
            let (file, search) = whole.split_once('\u{c}').unwrap_or((whole, ""));
            let tenants = raw_tenants();
            let read = check_file(file, &tenants);
            let search = if search.is_empty() {
                search_over(&read)
            } else {
                search.to_owned()
            };
            let workspace = MacroWorkspace {
                macros: read.macros().into(),
                tenants,
                snapshots: BTreeMap::new(),
                path: reader::FILE.to_owned(),
            };
            check_search(&search, &workspace);
        }
        Mode::Generated => generated(u),
    }
    Ok(())
}

/// A search that calls each entry of `read`, with as many arguments as it
/// takes.
fn search_over(read: &Read) -> String {
    let mut out = String::from("index=main");
    for entry in &read.entries {
        let values: Vec<&str> = entry.args.iter().map(|_| "x").collect();
        if values.is_empty() {
            out.push_str(&format!(" `{}`", entry.name));
        } else {
            out.push_str(&format!(" `{}({})`", entry.name, values.join(", ")));
        }
    }
    out
}

fn generated(u: &mut Unstructured<'_>) {
    let mut draw = Draw::new(u);
    let drawn = generate::splunk_macros::file(&mut draw);
    let search = generate::splunk_macros::search(&mut draw, &drawn);
    let fs = MemoryFs::new();
    let root = Path::new(ROOT);
    fs.write(root.join(reader::FILE), drawn.text.as_str());
    for (tenant, _) in &drawn.tenants {
        if draw.chance(1, 2) {
            let (meta, macros) = generate::splunk_macros::snapshot(&mut draw, tenant);
            let folder = opentide_workspace::catalogs::splunk::folder(root, tenant);
            fs.write(folder.join("meta.json"), meta);
            // A snapshot of a tenant with no macros file is one a sync left
            // half written: unread, and the tenant resolves as without one.
            if draw.chance(9, 10) {
                fs.write(folder.join("macros.json"), macros);
            }
        }
    }
    let tenants: Vec<Tenant> = drawn
        .tenants
        .iter()
        .map(|(name, app)| Tenant {
            name: name.clone(),
            app: app.clone(),
        })
        .collect();
    let read = check_file(&drawn.text, &tenants);
    as_written(&drawn, &read);
    // The workspace as `validate` and the editor read it: the configuration
    // folder, the file's entries and the snapshots. A configuration the
    // reader refuses has no workspace.
    let mut unread = 0;
    if let Ok(workspace) = reader::workspace(&fs, root, |_, _| unread += 1) {
        if workspace.macros.len() != read.macros().len() {
            known::fail(
                "splunk_macros_workspace_entries",
                &format!(
                    "the workspace holds {} entries, the file's read {}",
                    workspace.macros.len(),
                    read.macros().len()
                ),
            );
        }
        check_search(&search, &workspace);
    } else {
        let workspace = MacroWorkspace {
            macros: read.macros().into(),
            tenants,
            snapshots: BTreeMap::new(),
            path: reader::FILE.to_owned(),
        };
        check_search(&search, &workspace);
    }
}

/// A file drawn without a fault reads without an issue and gives back what
/// it wrote; one with a fault has an issue.
fn as_written(drawn: &generate::splunk_macros::File, read: &Read) {
    if drawn.fault {
        if read.issues.is_empty() {
            known::fail(
                "splunk_macros_fault_unseen",
                &format!("no issue in a file with a fault:\n{}", drawn.text),
            );
        }
        return;
    }
    if !read.issues.is_empty() {
        known::fail(
            "splunk_macros_clean_issue",
            &format!("{:?} in:\n{}", read.issues, drawn.text),
        );
        return;
    }
    let mut want = drawn.entries.clone();
    let mut got: Vec<generate::splunk_macros::Written> = read
        .entries
        .iter()
        .map(|entry| generate::splunk_macros::Written {
            name: entry.name.clone(),
            args: entry.args.clone(),
            enabled: entry.enabled,
        })
        .collect();
    want.sort();
    got.sort();
    if got != want {
        known::fail(
            "splunk_macros_entries_differ",
            &format!("wrote {want:?}, read {got:?}"),
        );
    }
}

fn span_in(text: &str, span: &std::ops::Range<usize>, what: &str) -> bool {
    let ok = span.start <= span.end
        && span.end <= text.len()
        && text.is_char_boundary(span.start)
        && text.is_char_boundary(span.end);
    if !ok {
        known::fail(
            "splunk_macros_span",
            &format!("{what}: {span:?} is outside a text of {} bytes", text.len()),
        );
    }
    ok
}

fn entry_spans(text: &str, entry: &Entry) {
    let mut spans = vec![
        &entry.span,
        &entry.name_span,
        &entry.tenants_span,
        &entry.definition.span,
    ];
    spans.extend(entry.args_span.iter());
    spans.extend(&entry.arg_spans);
    spans.extend(&entry.tenant_spans);
    spans.extend(entry.validation.iter().map(|v| &v.span));
    for span in spans {
        span_in(text, span, &entry.name);
    }
}

/// The readers of `text` against `tenants`, held to one another; returns what
/// the file reader read.
fn check_file(text: &str, tenants: &[Tenant]) -> Read {
    let read = reader::parse(text, tenants);
    let fs = MemoryFs::new();
    fs.write(Path::new(ROOT).join(reader::FILE), text);
    if reader::read(&fs, Path::new(ROOT), tenants) != read {
        known::fail(
            "splunk_macros_read_differs",
            "read from disk is not parse of the text",
        );
    }
    for issue in &read.issues {
        span_in(text, &issue.span, issue.code);
    }
    for entry in &read.entries {
        entry_spans(text, entry);
    }
    let found = diagnostics(text, tenants);
    for diagnostic in &found {
        span_in(text, &diagnostic.span, diagnostic.code);
    }
    for issue in &read.issues {
        if !found.iter().any(|d| d.code == issue.code) {
            known::fail(
                "splunk_macros_issue_dropped",
                &format!(
                    "the reader's {} is not among the file's findings",
                    issue.code
                ),
            );
        }
    }
    oracles::deterministic(text.as_bytes(), || {
        format!("{:?}", diagnostics(text, tenants))
    });
    read
}

/// The search's calls, their resolution and expansion on each tenant of
/// `workspace`, and the editor's reads of them.
fn check_search(search: &str, workspace: &MacroWorkspace) {
    let scanned = calls(search);
    let mut end = 0;
    for item in &scanned {
        let span = item.span();
        if span_in(search, &span, "a call") && span.start < end {
            known::fail(
                "splunk_macros_calls_overlap",
                &format!("{span:?} starts before the call before it ends ({end})"),
            );
        }
        end = end.max(span.end);
        if let Scanned::Call(call) = item {
            span_in(search, &call.name_span, &call.name);
            if call.name_span.start < call.span.start || call.span.end < call.name_span.end {
                known::fail(
                    "splunk_macros_name_outside_call",
                    &format!("{:?} is outside {:?}", call.name_span, call.span),
                );
            }
        }
    }
    for tenant in &workspace.tenants {
        for item in &scanned {
            if let Scanned::Call(call) = item {
                match resolve(
                    workspace,
                    tenant,
                    &call.name,
                    call.arity(),
                    &editor::catalogue,
                ) {
                    Ok(_) => {}
                    Err(unresolved) => {
                        if !unresolved.code.starts_with("splunk_macro_") {
                            known::fail(
                                "splunk_macros_unresolved_code",
                                &format!("{} is no macro code", unresolved.code),
                            );
                        }
                    }
                }
            }
        }
        let expanded = expand(search, workspace, tenant, &editor::catalogue);
        if expanded.text.len() > search.len().saturating_add(SIZE_LIMIT.saturating_mul(2)) {
            known::fail(
                "splunk_macros_expansion_size",
                &format!(
                    "a search of {} bytes expanded to {}",
                    search.len(),
                    expanded.text.len()
                ),
            );
        }
        for piece in &expanded.pieces {
            span_in(&expanded.text, &piece.range, "a piece");
            span_in(search, &piece.call, "a piece's call");
        }
        for finding in &expanded.findings {
            span_in(search, &finding.span, finding.code);
        }
        for at in sample(expanded.text.len()) {
            let source = expanded.source_offset(at);
            if source > search.len() {
                known::fail(
                    "splunk_macros_source_offset",
                    &format!(
                        "byte {at} of the expansion comes from {source}, past the search's {}",
                        search.len()
                    ),
                );
            }
            let _ = expanded.piece_at(at);
        }
        oracles::deterministic(search.as_bytes(), || {
            format!(
                "{:?}",
                expand(search, workspace, tenant, &editor::catalogue)
            )
        });
    }
    editor_reads(search, workspace);
}

/// A few offsets of a text of `len` bytes: the ends and a spread between.
fn sample(len: usize) -> Vec<usize> {
    let mut out = vec![0, len];
    out.extend((1..8).map(|n| len * n / 8));
    out
}

/// The editor's reads in the scope of `workspace`: diagnostics, and hover and
/// completion at the calls and at every offset of a short search.
fn editor_reads(search: &str, workspace: &MacroWorkspace) {
    let scope = Arc::new(workspace.clone());
    with_splunk_macros(Some(scope), || {
        let found = editor::query_diagnostics(search, None);
        let ranges: Vec<_> = found.iter().map(|d| d.range).collect();
        oracles::ranges_valid(search, &ranges);
        let mut offsets = sample(search.len());
        if search.len() <= 400 {
            offsets.extend(0..=search.len());
        }
        for item in calls(search) {
            if let Scanned::Call(call) = item {
                offsets.push(call.name_span.start + 1);
                offsets.push(call.span.end);
            }
        }
        for at in offsets {
            if at > search.len() || !search.is_char_boundary(at) {
                continue;
            }
            let _ = editor::hover(search, at, None);
            let _ = editor::completions(search, at, None);
        }
    });
}

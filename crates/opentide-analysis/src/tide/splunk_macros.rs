//! A Splunk rule's macro calls (splunk-macros-1.0, #3554): each call of the
//! block's `query` resolved on every tenant the rule deploys to, and the
//! search checked again by the SPL engine with its calls expanded
//! ([`opentide_core::splunk_macros`]), an engine error in an expansion
//! reported at the call as `splunk_macro_expansion`, naming the macros.
//!
//! The workspace's macros are in scope on the calling thread
//! ([`with_splunk_macros`]), as the Falco definitions are: the language
//! server sets them per request from its root, `validate`'s and `lint`'s
//! jobs per file. Outside a scope, or in a workspace with no `[[macros]]`
//! entry and no Splunk snapshot, nothing is resolved: the calls stay
//! opaque, as they always were, and the bundled catalogue alone would only
//! warn of every call it does not list.

use std::cell::RefCell;
use std::ops::Range;
use std::sync::Arc;

use opentide_core::splunk_macros::{
    Expanded, Found, Macro, MacroWorkspace, Scanned, Tenant, calls, expand, resolve,
};
use opentide_core::tree::Node;
use opentide_core::{ByteSpan, CompletionKind, Diagnostic, LineIndex, Severity, codes};

use crate::tide::yaml::YamlNode;

thread_local! {
    /// The workspace's Splunk macros for the analysis running on this thread.
    static SPLUNK_MACROS: RefCell<Option<Arc<MacroWorkspace>>> = const { RefCell::new(None) };
}

/// Runs `f` with `workspace` as the workspace's Splunk macros: a Splunk
/// block's calls then resolve against them. `None` keeps an enclosing
/// scope; the scope is the calling thread's, and nothing outlives the call.
pub fn with_splunk_macros<R>(workspace: Option<Arc<MacroWorkspace>>, f: impl FnOnce() -> R) -> R {
    let Some(workspace) = workspace else {
        return f();
    };
    struct Restore(Option<Arc<MacroWorkspace>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let previous = self.0.take();
            SPLUNK_MACROS.with(|cell| *cell.borrow_mut() = previous);
        }
    }
    let previous = SPLUNK_MACROS.with(|cell| cell.replace(Some(workspace)));
    let _restore = Restore(previous);
    f()
}

/// The workspace's Splunk macros in scope ([`with_splunk_macros`]).
#[must_use]
pub fn scoped() -> Option<Arc<MacroWorkspace>> {
    SPLUNK_MACROS.with(|cell| cell.borrow().clone())
}

/// The arities the bundled catalogue (`data/catalogs/spl/macros.toml`) gives
/// `name`, read from its signature (`name(a, b)` takes two): empty when it
/// does not list the name.
#[must_use]
pub fn catalogue(name: &str) -> Vec<usize> {
    opentide_spl::Catalog::cached()
        .macros
        .iter()
        .filter(|row| row.name == name)
        .map(|row| {
            row.signature
                .as_deref()
                .and_then(|s| s.split_once('('))
                .map_or(0, |(_, args)| {
                    args.trim_end_matches(')')
                        .split(',')
                        .filter(|a| !a.trim().is_empty())
                        .count()
                })
        })
        .collect()
}

/// A finding of a search's calls, at a byte span of the search.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpanFinding {
    /// The bytes of the search it is at: the outermost call.
    pub span: Range<usize>,
    /// The code.
    pub code: &'static str,
    /// Error or warning.
    pub severity: Severity,
    /// What is wrong.
    pub message: String,
}

/// The tenants a Splunk block's `tenants` names, when it names any.
#[must_use]
pub fn block_tenants(block: Option<Node<'_>>) -> Option<Vec<String>> {
    block
        .and_then(|b| b.get("tenants"))
        .and_then(|t| t.as_sequence())
        .map(|tenants| {
            tenants
                .iter()
                .filter_map(|t| t.as_str().map(str::to_owned))
                .collect()
        })
}

/// The tenants the Splunk block of the Tide object `source` names.
#[must_use]
pub fn object_tenants(source: &str) -> Option<Vec<String>> {
    let object = crate::tide::yaml::parse(opentide_core::strip_bom(source))?;
    block_tenants(
        object
            .node()
            .get("configurations")
            .and_then(|c| c.get("splunk")),
    )
}

/// The errors the SPL engine finds in `search`, as (code, start, end, message).
fn engine_errors(search: &str) -> Vec<(String, usize, usize, String)> {
    let lines = LineIndex::new(search);
    opentide_spl::analyze(search)
        .diagnostics
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| {
            let start = lines.offset(d.range.start);
            let end = lines.offset(d.range.end).max(start);
            (d.code, start, end, d.message)
        })
        .collect()
}

/// `expanded`'s text with each empty group `()` an expansion wrote blanked
/// out, offsets kept: Splunk reads `()` as no term (the CIM add-on's
/// `cim_*_indexes` macros default to it), where the engine wants one.
fn checked_text(expanded: &Expanded) -> String {
    let mut text = expanded.text.clone().into_bytes();
    for piece in &expanded.pieces {
        // A group already blanked is spaces now, so the scan steps over it.
        for at in piece.range.clone() {
            if text.get(at) != Some(&b'(') {
                continue;
            }
            // The first byte after it that is no whitespace, inside the piece.
            let close = (at + 1..piece.range.end)
                .find(|&i| !text.get(i).is_some_and(u8::is_ascii_whitespace));
            if let Some(close) = close
                && text.get(close) == Some(&b')')
            {
                for byte in text.get_mut(at..=close).into_iter().flatten() {
                    *byte = b' ';
                }
            }
        }
    }
    // Only ASCII bytes were replaced, by ASCII: the text is still UTF-8.
    String::from_utf8(text).unwrap_or_else(|_| expanded.text.clone())
}

/// The engine's errors over `expanded` that its expansions caused, each at
/// the outermost call it comes from, on `tenant`. `original` holds the
/// errors of the search as written, by (code, start): one at the same place
/// outside every expansion is the search's own, reported as before.
fn expansion_findings(
    expanded: &Expanded,
    tenant: &Tenant,
    original: &[(String, usize)],
    out: &mut Vec<SpanFinding>,
) {
    if expanded.pieces.is_empty() {
        return;
    }
    let text = checked_text(expanded);
    for (code, start, _, message) in engine_errors(&text) {
        let piece = match expanded.piece_at(start) {
            Some(piece) => piece,
            None => {
                let from = expanded.source_offset(start);
                if original.iter().any(|(c, at)| *c == code && *at == from) {
                    continue;
                }
                // Caused next to an expansion: the one just before it, else
                // the first after.
                let Some(piece) = expanded
                    .outermost()
                    .filter(|p| p.range.end <= start)
                    .last()
                    .or_else(|| expanded.outermost().next())
                else {
                    continue;
                };
                piece
            }
        };
        let finding = SpanFinding {
            span: piece.call.clone(),
            code: codes::SPLUNK_MACRO_EXPANSION,
            severity: Severity::Error,
            message: format!(
                "with `{}` expanded on tenant '{}', the search does not parse: {code}: {message}",
                piece.chain.join("` → `"),
                tenant.name
            ),
        };
        if !out.contains(&finding) {
            out.push(finding);
        }
    }
}

/// Every finding of `search`'s calls on each tenant of `workspace` the rule
/// deploys to (its block's `tenants`, `named`, else every Splunk tenant):
/// the resolution's, then the expansion's, each at its outermost call. A
/// rule that deploys to several tenants is reported once per tenant.
#[must_use]
pub fn search_findings(
    search: &str,
    workspace: &MacroWorkspace,
    named: Option<&[String]>,
) -> Vec<SpanFinding> {
    let scanned = calls(search);
    if scanned.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    let original: Vec<(String, usize)> = engine_errors(search)
        .into_iter()
        .map(|(code, start, _, _)| (code, start))
        .collect();
    for tenant in workspace.rule_tenants(named) {
        let expanded = expand(search, workspace, tenant, &catalogue);
        for finding in &expanded.findings {
            let finding = SpanFinding {
                span: finding.span.clone(),
                code: finding.code,
                severity: finding.severity,
                message: finding.message.clone(),
            };
            if !out.contains(&finding) {
                out.push(finding);
            }
        }
        expansion_findings(&expanded, tenant, &original, &mut out);
    }
    out
}

/// [`search_findings`] as diagnostics in the query's own coordinates, with
/// the macros in scope; none outside a scope, or with nothing but the
/// catalogue to resolve against.
#[must_use]
pub fn query_diagnostics(search: &str, block: Option<Node<'_>>) -> Vec<Diagnostic> {
    let Some(workspace) = scoped().filter(|w| !w.is_empty()) else {
        return Vec::new();
    };
    let named = block_tenants(block);
    let lines = LineIndex::new(search);
    search_findings(search, &workspace, named.as_deref())
        .into_iter()
        .map(|found| {
            let range = lines.range(ByteSpan::new(found.span.start, found.span.end));
            let diagnostic = Diagnostic::error(found.code, found.message, range);
            diagnostic.with_severity(found.severity)
        })
        .collect()
}

/// The call of `search` at `offset`, if one holds it.
#[must_use]
pub fn call_at(search: &str, offset: usize) -> Option<opentide_core::splunk_macros::Call> {
    calls(search).into_iter().find_map(|scanned| match scanned {
        Scanned::Call(call) if call.span.start < offset && offset < call.span.end => Some(call),
        _ => None,
    })
}

/// What a call resolves to on each tenant the rule deploys to.
#[must_use]
pub fn resolutions<'a>(
    workspace: &'a MacroWorkspace,
    named: Option<&[String]>,
    name: &str,
    arity: usize,
) -> Vec<(&'a Tenant, Result<Found<'a>, String>)> {
    workspace
        .rule_tenants(named)
        .into_iter()
        .map(|tenant| {
            let found = resolve(workspace, tenant, name, arity, &catalogue).map_err(|u| u.message);
            (tenant, found)
        })
        .collect()
}

/// The hover of a call: per tenant, the macro it resolves to, where it is
/// defined, its definition and the call's expansion.
#[must_use]
pub fn hover(search: &str, offset: usize, named: Option<&[String]>) -> Option<String> {
    let workspace = scoped().filter(|w| !w.is_empty())?;
    let call = call_at(search, offset)?;
    let written = search.get(call.span.clone()).unwrap_or_default();
    let mut out = format!("**`{}`** (search macro)\n", call.name);
    for (tenant, found) in resolutions(&workspace, named, &call.name, call.arity()) {
        out.push_str(&format!("\n**{}**: ", tenant.name));
        match found {
            Ok(Found::Macro(m)) => {
                let source = match m.origin {
                    opentide_core::splunk_macros::Origin::File(_) => workspace.path.as_str(),
                    opentide_core::splunk_macros::Origin::Snapshot => "the tenant's snapshot",
                };
                let expansion = expand(written, &workspace, tenant, &catalogue).text;
                out.push_str(&describe(m, tenant, source, &expansion));
            }
            Ok(Found::Catalogue) => {
                out.push_str("documented by the bundled catalogue; not expanded\n");
            }
            Err(message) => {
                out.push_str(&message);
                out.push('\n');
            }
        }
    }
    Some(out)
}

fn describe(m: &Macro, tenant: &Tenant, source: &str, expansion: &str) -> String {
    let mut out = format!(
        "`{}` in app '{}' ({}), from {source}{}\n\n```spl\n{}\n```\n",
        m.signature(),
        m.app_on(&tenant.app),
        m.sharing.as_str(),
        if m.iseval { ", an eval expression" } else { "" },
        m.definition
    );
    if !m.description.is_empty() {
        out.push_str(&format!("\n{}\n", m.description));
    }
    out.push_str(&format!("\nExpands to:\n\n```spl\n{expansion}\n```\n"));
    out
}

/// Completion of a macro name inside a call being typed at `offset`: the
/// names the file and the snapshots define for the rule's tenants, each with
/// its signature.
#[must_use]
pub fn completions(
    search: &str,
    offset: usize,
    named: Option<&[String]>,
) -> Option<Vec<opentide_core::CompletionItem>> {
    let workspace = scoped().filter(|w| !w.is_empty())?;
    let before = search.get(..offset)?;
    // Inside a call's name: an odd number of backticks before, and only
    // name characters since the last one.
    let open = before.rfind('`')?;
    if before.matches('`').count() % 2 == 0 {
        return None;
    }
    let typed = before.get(open + 1..)?;
    if !typed
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
    {
        return None;
    }
    let tenants: Vec<&Tenant> = workspace.rule_tenants(named);
    let mut items: Vec<opentide_core::CompletionItem> = Vec::new();
    let snapshots = tenants
        .iter()
        .filter_map(|t| workspace.snapshots.get(&t.name))
        .flat_map(|s| s.iter());
    let file = workspace
        .macros
        .iter()
        .filter(|m| tenants.iter().any(|t| m.deploys_to(&t.name)));
    for m in file.chain(snapshots) {
        let label = m.signature();
        if items.iter().any(|item| item.label == label) {
            continue;
        }
        let mut item = opentide_core::CompletionItem::new(label, CompletionKind::Macro);
        item.detail = Some(format!("{} ({})", m.stanza(), m.sharing.as_str()));
        item.documentation = Some(m.definition.clone());
        item.insert_text = Some(m.name.clone());
        items.push(item);
    }
    Some(items)
}

#[cfg(test)]
mod tests;

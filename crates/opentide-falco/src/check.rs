//! The checks of a condition and of an output template: the diagnostics, and
//! the highlight tokens handed back with them, from the one parse and the
//! one walk of its tree (#1612, ADR 0014 §5a, ADR 0017 §3.3). The rules are
//! libsinsp's (`compile`, `cst`) and Falco's rule loader's (`loader`,
//! `event_types`); this file runs them in order and turns what they find into
//! diagnostics. The walk hands each element to [`crate::highlight::capture`].

use crate::catalog::Lookup;
use crate::event_types::EventCodes;
use crate::highlight::{self, Element};
use crate::loader::{
    BARE_OPERAND_REFUSED_SOURCE, TOO_LONG, TUNED, collect_bare_list_operands, collect_identifiers,
    collect_list_identifiers, collect_listed_names, expand_in_ast, expand_lists, leading_bool_op,
    misplaced_lists,
};
use crate::{AnalyzeResult, Catalog, Context, compile, cst, cut, expr, lower};
use opentide_core::{ByteSpan, Diagnostic, Range, Severity, codes, span_to_range};
use opentide_highlight::{HighlightSpec, tokens_from_spans};
use opentide_parse::walk_once;
use rowan::NodeOrToken;
use vstd::prelude::*;

// The text's span of a span of the text with a prefix before it, proved with
// Verus (#2644): inside the text, and in order when the span is. A normal
// build erases the specs and proofs.
/// `start..end`, a span of the text with `prefix` bytes before it, as a span
/// of the text of `len` bytes: the prefix taken off, clamped to the text.
#[verus_spec(r =>
    ensures
        r.0 <= len,
        r.1 <= len,
        start <= end ==> r.0 <= r.1,
        prefix <= start <= prefix + len ==> r.0 == start - prefix,
        prefix <= end <= prefix + len ==> r.1 == end - prefix,
)]
fn in_text(prefix: usize, len: usize, start: usize, end: usize) -> (usize, usize) {
    (
        start.saturating_sub(prefix).min(len),
        end.saturating_sub(prefix).min(len),
    )
}

#[expect(
    clippy::expect_used,
    reason = "loads the HighlightSpec compiled in (highlights/spec.toml): a bad spec fails the tests, never a user's document"
)]
pub(crate) fn analyze_lines(text: &str, ctx: &Context) -> AnalyzeResult {
    let spec = HighlightSpec::shared().expect("highlight spec");
    // One parse and one walk of it serve the highlighting and the checks (#1612).
    let tree = cst::parse_memo(text);
    let mut spans = Vec::new();
    walk(&tree.0, text, |span, capture| {
        spans.push((span, highlight::reference(capture, text, span, ctx)));
    });
    AnalyzeResult {
        diagnostics: condition_diagnostics(text, ctx, &tree),
        tokens: tokens_from_spans(spec, text, &spans).unwrap_or_default(),
    }
}

/// Walks `root`, the tree of `text`, once, in preorder: each element's capture
/// (`highlight::capture`) is handed to `highlight` in document order. A node
/// that is one highlighted span is captured whole, and the walk captures
/// nothing inside it.
pub(crate) fn walk(
    root: &crate::SyntaxNode,
    text: &str,
    mut highlight: impl FnMut(ByteSpan, &'static str),
) {
    // The depth of the node captured whole that the walk is inside.
    let mut whole: Option<usize> = None;
    walk_once(root, |element: Element, depth| {
        count_visit();
        if whole.is_some_and(|d| depth > d) {
            return;
        }
        whole = None;
        let parent = match &element {
            NodeOrToken::Token(token) => token.parent().map(|p| p.kind()),
            NodeOrToken::Node(_) => None,
        };
        if let Some(capture) = highlight::capture(&element, parent, text) {
            if element.as_node().is_some() {
                whole = Some(depth);
            }
            highlight(highlight::span(element.text_range()), capture);
        }
    });
}

#[cfg(test)]
thread_local! {
    /// The elements the walk visited on this thread: [`visits`].
    static VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts one element visit, in tests (ADR 0014 §7).
#[inline]
fn count_visit() {
    #[cfg(test)]
    VISITS.set(VISITS.get() + 1);
}

/// How many elements the walk visited on this thread.
#[cfg(test)]
pub(crate) fn visits() -> usize {
    VISITS.get()
}

// unproved(vendor): which conditions Falco refuses or warns about, and where, is
// its loader's and compiler's; tests replay the answers recorded from Falco
#[expect(
    clippy::too_many_lines,
    reason = "Falco's checks of one condition in its order: a refusal returns the findings before it"
)]
fn condition_diagnostics(text: &str, ctx: &Context, tree: &cst::Parsed) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    if text.trim().is_empty() {
        // Falco's rules schema: "Value must be non-empty".
        out.push(Diagnostic::error(
            codes::FALCO_PARSE_ERROR,
            "the condition is empty: Falco requires a non-empty condition (Value must be non-empty)",
            range(text, ByteSpan::new(0, text.len())),
        ));
        return out;
    }
    let lead = leading_bool_op(text);
    match (ctx.append, lead) {
        (Some(true), None) => out.push(Diagnostic::error(
            codes::FALCO_APPEND_CONDITION,
            "the condition of a tuning (`append_to_rule`) is appended to the tuned rule's condition: start it with `and` or `or`",
            range(text, ByteSpan::new(text.len() - text.trim_start().len(), text.trim_end().len())),
        )),
        (Some(false), Some((s, e))) => {
            out.push(Diagnostic::error(
                codes::FALCO_APPEND_CONDITION,
                "a condition that starts with `and` or `or` only extends another rule's: set `append_to_rule`, or remove the leading operator",
                range(text, ByteSpan::new(s, e)),
            ));
            return out;
        }
        _ => {}
    }
    // Falco appends a tuning's condition to the tuned rule's: `<rule> <text>`.
    let prefix = if lead.is_some() {
        format!("{TUNED} ")
    } else {
        String::new()
    };
    let full = format!("{prefix}{text}");
    let to_text = |(s, e): (usize, usize)| {
        let (s, e) = in_text(prefix.len(), text.len(), s, e);
        ByteSpan::new(s, e)
    };

    // libsinsp's AST of the text before list expansion, read off the tree,
    // or its refusal, its message and cursor (`lower`, `cst::Refusal`); in
    // the text libsinsp reads, the tuned rule's condition before a fragment.
    let original = lower::lower(tree, text).map_err(|e| expr::ParseError {
        offset: e.offset + prefix.len(),
        ..e
    });
    if let Some(misplaced) = original
        .as_ref()
        .ok()
        .and_then(|ast| misplaced_lists(ast, ctx))
    {
        for (span, message) in misplaced {
            out.push(Diagnostic::error(
                codes::FALCO_MISPLACED_LIST,
                message,
                range(text, to_text((span.start, span.end))),
            ));
        }
        return out;
    }

    // Sysdig's validator for `k8s_audit` refuses a list operator whose right
    // side is not a list in parentheses (#3494): a deploy error, so an
    // error here, with the parenthesised list as the fix. Judged on the text
    // before expansion, where a block list's bare name is still written.
    let mut bare = Vec::new();
    if ctx.sysdig
        && ctx.source() == BARE_OPERAND_REFUSED_SOURCE
        && let Ok(original) = &original
    {
        collect_bare_list_operands(original, &mut bare);
    }
    for (op, value, span) in &bare {
        out.push(
            Diagnostic::error(
                codes::FALCO_BARE_LIST_OPERAND,
                format!(
                    "Sysdig refuses `{op} {value}` in a `k8s_audit` rule: put the list in parentheses, `{op} ({value})`"
                ),
                range(text, to_text((span.start, span.end))),
            )
            .with_suggestion(format!("({value})")),
        );
    }

    let expanded = expand_lists(&full, ctx);
    if expanded.too_long {
        out.push(Diagnostic::error(
            codes::FALCO_PARSE_ERROR,
            TOO_LONG.to_owned(),
            range(text, to_text((0, full.len()))),
        ));
        return out;
    }
    // Falco parses the text after expansion. When no list expanded, that is
    // the text already read; where the lists' items only stand in for their
    // names among a list's items, the AST already read takes them
    // (`expand_in_ast`, its spans in the text before expansion). Otherwise
    // the tree reads the expanded text, a second text as in Falco.
    let rewritten = expanded.text() != full;
    let mut in_place = false;
    let after = rewritten.then(|| {
        match original
            .as_ref()
            .ok()
            .and_then(|ast| expand_in_ast(ast, &full, &expanded, ctx))
        {
            Some(ast) => {
                in_place = true;
                Ok(ast)
            }
            None => lower::parse_plain(expanded.text()),
        }
    });
    // Where a span of the AST stands in the text before expansion.
    let place = |span: expr::Span| {
        if in_place {
            (span.start, span.end)
        } else {
            expanded.original(span)
        }
    };
    let ast = match after.as_ref().unwrap_or(&original) {
        Ok(ast) => ast,
        Err(e) => {
            let at = expanded.original(expr::Span {
                start: e.offset,
                end: e.offset.saturating_add(1),
            });
            let span = to_text(at);
            let span = if span.start == span.end && span.start > 0 && span.start >= text.len() {
                ByteSpan::new(text.len().saturating_sub(1), text.len())
            } else {
                span
            };
            out.push(Diagnostic::error(
                codes::FALCO_PARSE_ERROR,
                format!("{} (libsinsp)", e.message),
                range(text, span),
            ));
            return out;
        }
    };

    let catalog = Catalog::cached();
    let mut compiler = compile::Compiler::new(catalog, &ctx.field_source());
    compiler.sysdig = ctx.sysdig;
    compiler.tenants.clone_from(&ctx.tenants);
    compiler.definitions.clone_from(&ctx.definitions);
    if ctx.definitions.is_some() {
        compiler.reached = ctx
            .reached()
            .map(|r| r.into_iter().map(str::to_owned).collect());
    }
    compiler.condition(ast);
    for f in compiler.findings {
        let mut d = match f.level {
            compile::Level::Error => Diagnostic::error(f.code, f.message, Range::point(0, 0)),
            compile::Level::Warning => Diagnostic::warning(f.code, f.message, Range::point(0, 0)),
        };
        d.range = range(text, to_text(place(f.span)));
        if let Some(s) = f.suggestion {
            d = d.with_suggestion(s);
        }
        out.push(d);
    }

    let mut identifiers = Vec::new();
    collect_identifiers(ast, &mut identifiers);
    for (name, span) in identifiers {
        if name == TUNED && lead.is_some() {
            continue;
        }
        if let crate::WorkspaceName::NotDeployed(tenants) = ctx.workspace_macro(&name)
            && !ctx.macros.contains_key(&name)
        {
            out.push(Diagnostic::error(
                codes::SYSDIG_FALCO_NOT_DEPLOYED,
                crate::not_deployed(&name, "macro", &tenants),
                range(text, to_text(place(span))),
            ));
            continue;
        }
        if !ctx.is_macro(&name) {
            let at = range(text, to_text(place(span)));
            let mut d = if ctx.snapshotted() {
                // With a snapshot, the tenant's macros are known: one it
                // lacks is a rule Sysdig refuses (sysdig-1.1 1.7).
                Diagnostic::error(
                    codes::FALCO_UNKNOWN_MACRO,
                    format!(
                        "`{name}` is not a macro of this block nor of the snapshot of {}: Sysdig refuses a rule that names a macro its tenant lacks",
                        crate::tenants_shown(&ctx.lacking_macro(&name))
                    ),
                    at,
                )
            } else {
                Diagnostic::warning(
                    codes::FALCO_UNKNOWN_MACRO,
                    format!(
                        "`{name}` is not a macro of this block or of the Falco default rules; the tenant must define it"
                    ),
                    at,
                )
            };
            // A name the default rules define for another source is not a
            // typo: the macro is only missing from this source.
            // With a snapshot, a default macro is no excuse: it is the
            // tenant's macros that the rule can name.
            let elsewhere = !ctx.snapshotted() && catalog.macros.contains_key(&name);
            if !elsewhere && let Some(near) = macro_near_miss(catalog, ctx, &name) {
                d = d.with_suggestion(near);
            }
            out.push(d);
        }
    }

    // Judged on the text before expansion: after it, a known list is gone.
    let mut list_values = Vec::new();
    if let Ok(original) = &original {
        collect_list_identifiers(original, &mut list_values);
    }
    for (name, span) in list_values {
        // Already an error where Sysdig refuses the bare name.
        if ctx.is_list(&name) || bare.iter().any(|(_, _, at)| *at == span) {
            continue;
        }
        if let crate::WorkspaceName::NotDeployed(tenants) = ctx.workspace_list(&name) {
            out.push(Diagnostic::error(
                codes::SYSDIG_FALCO_NOT_DEPLOYED,
                crate::not_deployed(&name, "list", &tenants),
                range(text, to_text((span.start, span.end))),
            ));
            continue;
        }
        let at = range(text, to_text((span.start, span.end)));
        out.push(if ctx.snapshotted() {
            Diagnostic::error(
                codes::FALCO_UNKNOWN_LIST,
                format!(
                    "`{name}` is not a list of this block nor of the snapshot of {}: it is compared as the single value '{name}'",
                    crate::tenants_shown(&ctx.lacking_list(&name))
                ),
                at,
            )
        } else {
            Diagnostic::warning(
                codes::FALCO_UNKNOWN_LIST,
                format!(
                    "`{name}` is not a list of this block or of the Falco default rules: it is compared as the single value '{name}'"
                ),
                at,
            )
        });
    }

    // With a snapshot, a list name in parentheses some tenant lacks: the
    // compiler reports one on a typed field already.
    // Without a snapshot a name in parentheses is a value: nothing to collect.
    let mut listed = Vec::new();
    if ctx.snapshotted()
        && let Ok(original) = &original
    {
        collect_listed_names(original, &full, &mut listed);
    }
    for (name, span) in listed {
        if !ctx.unknown_listed(&name) {
            continue;
        }
        let at = range(text, to_text((span.start, span.end)));
        if out
            .iter()
            .any(|d| d.code == codes::FALCO_UNKNOWN_LIST && d.range == at)
        {
            continue;
        }
        out.push(Diagnostic::error(
            codes::FALCO_UNKNOWN_LIST,
            format!(
                "`{name}` is not a list of this block nor of the snapshot of {}: it is compared as the value '{name}'",
                crate::tenants_shown(&ctx.lacking_list(&name))
            ),
            at,
        ));
    }

    let mut newer = Vec::new();
    compile::newer_syntax(ast, !ctx.sysdig, &mut newer);
    for (span, message) in newer {
        out.push(Diagnostic::warning(
            codes::FALCO_NEWER_SYNTAX,
            message,
            range(text, to_text(place(span))),
        ));
    }

    let mut na = Vec::new();
    compile::unsafe_na_checks(ast, &mut na);
    for span in na {
        out.push(Diagnostic::warning(
            codes::FALCO_UNSAFE_NA_CHECK,
            "comparing a `ka.` or `jevt.` field with `<NA>`: such a field may hold the string `<NA>`, so the check does not tell a missing value apart",
            range(text, to_text(place(span))),
        ));
    }

    // Falco judges a tuning's event types on the tuned rule's condition with
    // the tuning's text appended (`<rule condition> <text>`).
    let tuned = if lead.is_some() {
        ctx.tuned_rule
            .as_deref()
            .and_then(|name| catalog.rules.get(name))
            .filter(|rule| rule.source == ctx.source())
            .and_then(|rule| {
                let combined = format!("{} {text}", rule.condition);
                let expanded = expand_lists(&combined, ctx);
                (!expanded.too_long)
                    .then(|| lower::parse_plain(expanded.text()).ok())
                    .flatten()
            })
    } else {
        None
    };
    let judged = if lead.is_none() {
        Some(ast)
    } else {
        tuned.as_ref()
    };
    if ctx.source() == "syscall"
        && !ctx.macro_condition
        && let Some(judged) = judged
        && !out.iter().any(|d| d.severity == Severity::Error)
    {
        let mut resolver = EventCodes::new(ctx);
        if let Some(codes_) = resolver.codes(judged, false, 0)
            && codes_.len() > 100
        {
            out.push(Diagnostic::warning(
                codes::FALCO_NO_EVTTYPE,
                format!(
                    "the rule matches {} event types: narrow it with `evt.type` (a macro such as `spawned_process` or `open_write`). Falco and Sysdig warn: this has a significant performance penalty",
                    codes_.len()
                ),
                range(text, ByteSpan::new(0, text.trim_end().len().min(text.len()))),
            ));
        }
    }
    out
}

/// A field the catalogue does not know for *source*, with a near miss.
pub(crate) fn unknown_field_finding(
    name: &str,
    source: &str,
    sysdig: bool,
    span: expr::Span,
) -> compile::Finding {
    let catalog = Catalog::cached();
    let shown = crate::catalog::display_source(source);
    let message = match catalog.lookup(name, source) {
        // A field of the upstream plugin of a Sysdig source's own events that
        // the tenant does not serve (`ct.time` for `awscloudtrail`).
        Lookup::OtherSource(field) if agent_only(field, sysdig) => {
            format!("`{name}` is a Sysdig agent field, not a Falco one")
        }
        Lookup::OtherSource(field) if serves_upstream(catalog, source, field) => {
            format!("`{name}` is not a field Sysdig serves for the `{shown}` source")
        }
        Lookup::OtherSource(field) => format!(
            "`{name}` is a field of the {} source, not of `{shown}`",
            field_sources(field, sysdig)
                .iter()
                .map(|s| format!("`{}`", crate::catalog::display_source(s)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        _ => format!("`{name}` is not a Falco field of the `{shown}` source"),
    };
    // A source Sysdig runs no field validator for deploys the rule all the
    // same (`azure_platformlogs`): a warning, not a refusal.
    let (level, message) = if sysdig && unvalidated(catalog, source) {
        (
            compile::Level::Warning,
            format!("{message}; Sysdig runs no field validator for it, so the rule deploys"),
        )
    } else {
        (compile::Level::Error, message)
    };
    compile::Finding {
        code: codes::FALCO_UNKNOWN_FIELD,
        level,
        message,
        span,
        suggestion: field_near_miss(catalog, name, source),
    }
}

/// Whether Sysdig deploys an output naming a field outside the catalogue key
/// `source`'s list: it validates no field there, or no output field.
pub(crate) fn outputs_unvalidated(catalog: &Catalog, source: &str) -> bool {
    catalog
        .sysdig
        .get(source)
        .is_some_and(|s| s.validates != crate::catalog::Validates::Fields)
}

/// Whether Sysdig runs no field validator for the catalogue key `source`
/// ([`crate::catalog::Validates::Nothing`]).
pub(crate) fn unvalidated(catalog: &Catalog, source: &str) -> bool {
    catalog
        .sysdig
        .get(source)
        .is_some_and(|s| s.validates == crate::catalog::Validates::Nothing)
}

/// Whether `field` is one of the upstream plugin's fields for the events a
/// Sysdig source names (`ct.time` and `awscloudtrail`'s `aws_cloudtrail`).
pub(crate) fn serves_upstream(catalog: &Catalog, source: &str, field: &crate::Field) -> bool {
    catalog
        .sysdig
        .get(source)
        .and_then(|sysdig| sysdig.upstream.as_deref())
        .is_some_and(|upstream| field.applies_to(upstream))
}

/// The sources a field is of, as a rule writes them: under a Sysdig block,
/// Sysdig's name for an upstream source (`awscloudtrail` for
/// `aws_cloudtrail`).
pub(crate) fn field_sources(field: &crate::Field, sysdig: bool) -> Vec<&str> {
    field
        .sources
        .iter()
        .map(|source| {
            // A profile's key (`syscall+sysdig`) is the source it profiles.
            let source = crate::catalog::display_source(source);
            if sysdig {
                opentide_core::sysdig::alias(source).unwrap_or(source)
            } else {
                source
            }
        })
        .collect()
}

/// A field only a Sysdig agent has (`dns.server_ip`), met outside a Sysdig
/// block: plain Falco has no such field for any source.
pub(crate) fn agent_only(field: &crate::Field, sysdig: bool) -> bool {
    !sysdig && field.origin == "sysdig"
}

/// A source's field names, prepared once for suggestions ([`near_miss`]).
struct SourceFields {
    names: Vec<&'static str>,
    prepared: opentide_core::suggest::Candidates,
}

#[cfg(test)]
thread_local! {
    /// Candidate sets prepared for a suggestion on this thread: a source's
    /// field names, or any set `near_miss` prepares.
    pub(crate) static FIELD_SETS_PREPARED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The field of `source` that `name` most likely means: [`near_miss`] over
/// [`Catalog::field_names_for`]. A source the catalog lists has its names
/// prepared once, on first use; each unknown field prepared all of them, most
/// of the analysis of a rule with one (ADR 0014, rule 2). Another source
/// keeps the call, so the table is bounded by the catalog.
pub(crate) fn field_near_miss(
    catalog: &'static Catalog,
    name: &str,
    source: &str,
) -> Option<String> {
    type Table = std::collections::HashMap<&'static str, std::sync::OnceLock<SourceFields>>;
    static TABLE: std::sync::OnceLock<Table> = std::sync::OnceLock::new();
    let unprepared = || near_miss(name, catalog.field_names_for(source).into_iter());
    if !std::ptr::eq(catalog, Catalog::cached()) {
        return unprepared();
    }
    let table = TABLE.get_or_init(|| compile::source_slots(catalog));
    let Some(slot) = table.get(source) else {
        return unprepared();
    };
    let fields = slot.get_or_init(|| {
        #[cfg(test)]
        FIELD_SETS_PREPARED.set(FIELD_SETS_PREPARED.get() + 1);
        let names: Vec<&'static str> = catalog.field_names_for(source).into_iter().collect();
        SourceFields {
            prepared: opentide_core::suggest::Candidates::new(names.iter().copied()),
            names,
        }
    });
    // `closest` over the names is `Candidates::closest` over them prepared.
    fields
        .prepared
        .closest(name)
        .and_then(|i| fields.names.get(i))
        .map(|s| (*s).to_owned())
}

/// The candidate `name` most likely means ([`opentide_core::suggest`]): a
/// field, an event, a macro or a rule of the Falco default rules.
pub fn near_miss<'a>(name: &str, candidates: impl Iterator<Item = &'a str>) -> Option<String> {
    #[cfg(test)]
    FIELD_SETS_PREPARED.set(FIELD_SETS_PREPARED.get() + 1);
    opentide_core::suggest::closest(name, candidates).map(str::to_string)
}

/// The macro `name` most likely means, among the block's and the default
/// rules'. The default rules' names are prepared once ([`near_miss`] prepared
/// all of them for each unknown macro); a block that defines macros of its
/// own keeps the call, which ranks both sets together.
fn macro_near_miss(catalog: &'static Catalog, ctx: &Context, name: &str) -> Option<String> {
    type Prepared = (Vec<&'static str>, opentide_core::suggest::Candidates);
    static PREPARED: std::sync::OnceLock<Prepared> = std::sync::OnceLock::new();
    if ctx.snapshotted() {
        // The block's and the tenants' macros: the defaults are not
        // consulted with a snapshot (sysdig-1.1 1.7).
        let names = ctx.macros.keys().map(String::as_str).chain(
            ctx.tenants
                .iter()
                .flat_map(|(_, names)| names.macros.keys().map(String::as_str)),
        );
        return near_miss(name, names);
    }
    if !ctx.macros.is_empty() || !std::ptr::eq(catalog, Catalog::cached()) {
        let names = ctx
            .macros
            .keys()
            .map(String::as_str)
            .chain(catalog.macros.keys().map(String::as_str));
        return near_miss(name, names);
    }
    let (names, prepared) = PREPARED.get_or_init(|| {
        #[cfg(test)]
        FIELD_SETS_PREPARED.set(FIELD_SETS_PREPARED.get() + 1);
        let names: Vec<&'static str> = catalog.macros.keys().map(String::as_str).collect();
        let prepared = opentide_core::suggest::Candidates::new(names.iter().copied());
        (names, prepared)
    });
    prepared
        .closest(name)
        .and_then(|i| names.get(i))
        .map(|s| (*s).to_owned())
}

fn range(text: &str, span: ByteSpan) -> Range {
    span_to_range(text, span)
}

// ---------------------------------------------------------------------------
// Output templates

/// Output-only placeholders Falco expands itself.
const OUTPUT_PLACEHOLDERS: &[&str] = &["container.info"];

#[expect(
    clippy::expect_used,
    reason = "loads the HighlightSpec compiled in (highlights/spec.toml): a bad spec fails the tests, never a user's document"
)]
#[expect(
    clippy::too_many_lines,
    reason = "one scan of the output: each `%` token is compiled, reported and highlighted before the next"
)]
pub(crate) fn analyze_output_lines(text: &str, ctx: &Context) -> AnalyzeResult {
    let spec = HighlightSpec::shared().expect("highlight spec");
    let catalog = Catalog::cached();
    let mut diagnostics = Vec::new();
    let mut spans: Vec<(ByteSpan, &str)> = Vec::new();
    let start = usize::from(text.starts_with('*'));
    let bytes = text.as_bytes();
    let mut j = start;
    while j < bytes.len() {
        if bytes[j] != b'%' {
            j += 1;
            continue;
        }
        let pct = j;
        if j == bytes.len() - 1 {
            diagnostics.push(Diagnostic::error(
                codes::FALCO_OUTPUT_SYNTAX,
                "invalid formatting syntax: formatting cannot end with a % (libsinsp)",
                range(text, ByteSpan::new(pct, pct + 1)),
            ));
            break;
        }
        let mut k = j + 1;
        while k < bytes.len() && bytes[k].is_ascii_digit() {
            k += 1;
        }
        if k == bytes.len() {
            diagnostics.push(Diagnostic::error(
                codes::FALCO_OUTPUT_SYNTAX,
                "invalid formatting syntax: formatting cannot end with a number (libsinsp)",
                range(text, ByteSpan::new(pct, k)),
            ));
            break;
        }
        // Past `%` and ASCII digits.
        let rest = cut(text, k, text.len());
        if let Some(p) = OUTPUT_PLACEHOLDERS.iter().find(|p| rest.starts_with(**p)) {
            diagnostics.push(Diagnostic::warning(
                codes::FALCO_DEPRECATED_FIELD,
                "%container.info is deprecated and no more useful, and will be dropped by Falco 1.0.0: the container plugin adds the container fields to the output itself",
                range(text, ByteSpan::new(pct, k + p.len())),
            ));
            spans.push((ByteSpan::new(pct, k + p.len()), "property"));
            j = k + p.len();
            continue;
        }
        // Shrink from the end until a prefix parses and compiles.
        let mut chosen: Option<usize> = None;
        let mut first_failure: Option<(expr::Expr, Vec<compile::Finding>)> = None;
        for (expr, consumed) in compile::output_prefixes(rest) {
            let mut compiler = compile::Compiler::new(catalog, &ctx.field_source());
            compiler.sysdig = ctx.sysdig;
            compiler.tenants.clone_from(&ctx.tenants);
            compiler.definitions.clone_from(&ctx.definitions);
            if ctx.definitions.is_some() {
                compiler.reached = ctx
                    .reached()
                    .map(|r| r.into_iter().map(str::to_owned).collect());
            }
            let ok = compiler.output_token(&expr);
            if ok {
                for f in compiler
                    .findings
                    .into_iter()
                    .filter(|f| f.level == compile::Level::Warning)
                {
                    diagnostics.push(Diagnostic::warning(
                        f.code,
                        f.message,
                        range(text, ByteSpan::new(k + f.span.start, k + f.span.end)),
                    ));
                }
                chosen = Some(consumed);
                break;
            }
            if first_failure.is_none() {
                first_failure = Some((expr, compiler.findings));
            }
        }
        match chosen {
            Some(consumed) => {
                spans.push((ByteSpan::new(pct, k + consumed), "property"));
                j = k + consumed;
            }
            None => {
                let (code, message, span, suggestion) = match first_failure {
                    Some((_, findings)) if !findings.is_empty() => {
                        let f = findings
                            .iter()
                            .find(|f| f.level == compile::Level::Error)
                            .unwrap_or(&findings[0])
                            .clone();
                        (
                            f.code,
                            f.message,
                            ByteSpan::new(k + f.span.start, k + f.span.end),
                            f.suggestion,
                        )
                    }
                    _ => (
                        codes::FALCO_OUTPUT_SYNTAX,
                        format!(
                            "unknown filter: `%{}` is not a field or a transformer (libsinsp)",
                            rest.split_whitespace().next().unwrap_or("")
                        ),
                        ByteSpan::new(
                            pct,
                            (k + rest.find(char::is_whitespace).unwrap_or(rest.len())).max(pct + 1),
                        ),
                        None,
                    ),
                };
                // Sysdig validates no output field of some sources
                // (`awscloudtrail`): such an output deploys all the same.
                let unchecked = code == codes::FALCO_UNKNOWN_FIELD
                    && ctx.sysdig
                    && outputs_unvalidated(catalog, &ctx.field_source());
                // (An `azure_platformlogs` token never gets here: its unknown
                // field is already a warning, so the token compiles.)
                let mut d = if unchecked {
                    Diagnostic::warning(
                        code,
                        format!(
                            "{message}; Sysdig does not validate this source's output fields, so the rule deploys"
                        ),
                        range(text, span),
                    )
                } else if ctx.known_source() {
                    Diagnostic::error(code, message, range(text, span))
                } else {
                    Diagnostic::warning(code, message, range(text, span))
                };
                if let Some(s) = suggestion {
                    d = d.with_suggestion(s);
                }
                if ctx.known_source() || code == codes::FALCO_OUTPUT_SYNTAX {
                    diagnostics.push(d);
                }
                j = k + 1;
            }
        }
    }
    AnalyzeResult {
        diagnostics,
        tokens: tokens_from_spans(spec, text, &spans).unwrap_or_default(),
    }
}

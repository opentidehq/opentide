//! The checks of a condition and of an output template: the diagnostics, and
//! the highlight tokens handed back with them, from the one parse and the
//! one walk of its tree (#1612, ADR 0014 §5a, ADR 0017 §3.3). The rules are
//! libsinsp's (`compile`, `parser`) and Falco's rule loader's (`loader`,
//! `event_types`); this file runs them in order and turns what they find into
//! diagnostics. The walk hands each element to [`crate::highlight::capture`].

use crate::catalog::Lookup;
use crate::event_types::EventCodes;
use crate::highlight::{self, Element};
use crate::loader::{
    TUNED, collect_identifiers, collect_list_identifiers, expand_lists, leading_bool_op,
    misplaced_lists,
};
use crate::{AnalyzeResult, Catalog, Context, compile, cst, cut, lower, parser};
use opentide_core::{ByteSpan, Diagnostic, Range, Severity, codes, span_to_range};
use opentide_highlight::{HighlightSpec, tokens_from_spans};
use opentide_parse::walk_once;
use rowan::NodeOrToken;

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
    if append_diagnostic(text, ctx, lead, &mut out) {
        return out;
    }
    // Falco appends a tuning's condition to the tuned rule's: `<rule> <text>`.
    let prefix = if lead.is_some() {
        format!("{TUNED} ")
    } else {
        String::new()
    };
    let full = format!("{prefix}{text}");
    let view = Condition {
        text,
        ctx,
        prefix: prefix.len(),
        tuning: lead.is_some(),
    };

    // libsinsp's AST of the text before list expansion: read off the tree
    // where it can be, parsed otherwise (`lower`).
    let original = match prefix
        .is_empty()
        .then(|| lower::lower(tree, text))
        .flatten()
    {
        Some(ast) => Ok(ast),
        None => parser::parse(&full),
    };
    if let Some(misplaced) = original
        .as_ref()
        .ok()
        .and_then(|ast| misplaced_lists(ast, ctx))
    {
        for (span, message) in misplaced {
            out.push(Diagnostic::error(
                codes::FALCO_MISPLACED_LIST,
                message,
                range(text, view.to_text((span.start, span.end))),
            ));
        }
        return out;
    }

    let expanded = expand_lists(&full, ctx);
    // Falco parses the text after expansion; when no list expanded, that is
    // the text already read.
    let after = (expanded.text != full).then(|| parser::parse(&expanded.text));
    let ast = match after.as_ref().unwrap_or(&original) {
        Ok(ast) => ast,
        Err(e) => {
            out.push(view.parse_error(&expanded, e));
            return out;
        }
    };

    view.compile_findings(ast, &expanded, &mut out);
    view.unknown_macros(ast, &expanded, &mut out);
    if let Ok(original) = &original {
        view.unknown_lists(original, &mut out);
    }
    view.syntax_warnings(ast, &expanded, &mut out);
    view.event_type_warning(ast, &mut out);
    out
}

/// The diagnostic for a tuning (`append_to_rule`) whose condition does not
/// fit its role; true when the rest of the checks are skipped.
fn append_diagnostic(
    text: &str,
    ctx: &Context,
    lead: Option<(usize, usize)>,
    out: &mut Vec<Diagnostic>,
) -> bool {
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
            return true;
        }
        _ => {}
    }
    false
}

/// One condition under check: its text, its block, and how far a tuning's
/// condition is shifted by the tuned rule's name put before it.
struct Condition<'a> {
    text: &'a str,
    ctx: &'a Context,
    /// Bytes put before `text` in the text that was parsed.
    prefix: usize,
    /// The condition starts with `and` or `or`: it extends another rule's.
    tuning: bool,
}

impl Condition<'_> {
    /// A span of the parsed text as a span of `text`.
    fn to_text(&self, (s, e): (usize, usize)) -> ByteSpan {
        let p = self.prefix;
        ByteSpan::new(
            s.saturating_sub(p).min(self.text.len()),
            e.saturating_sub(p).min(self.text.len()),
        )
    }

    /// A syntax error of the text after list expansion.
    fn parse_error(
        &self,
        expanded: &crate::loader::Expanded,
        e: &parser::ParseError,
    ) -> Diagnostic {
        let text = self.text;
        let at = expanded.original(parser::Span {
            start: e.offset,
            end: e.offset + 1,
        });
        let span = self.to_text(at);
        let span = if span.start == span.end && span.start > 0 && span.start >= text.len() {
            ByteSpan::new(text.len().saturating_sub(1), text.len())
        } else {
            span
        };
        Diagnostic::error(
            codes::FALCO_PARSE_ERROR,
            format!("{} (libsinsp)", e.message),
            range(text, span),
        )
    }

    /// What libsinsp's compiler finds in the condition.
    fn compile_findings(
        &self,
        ast: &parser::Expr,
        expanded: &crate::loader::Expanded,
        out: &mut Vec<Diagnostic>,
    ) {
        let mut compiler = compile::Compiler::new(Catalog::cached(), self.ctx.source());
        compiler.condition(ast);
        for f in compiler.findings {
            let mut d = match f.level {
                compile::Level::Error => Diagnostic::error(f.code, f.message, Range::point(0, 0)),
                compile::Level::Warning => {
                    Diagnostic::warning(f.code, f.message, Range::point(0, 0))
                }
            };
            d.range = range(self.text, self.to_text(expanded.original(f.span)));
            if let Some(s) = f.suggestion {
                d = d.with_suggestion(s);
            }
            out.push(d);
        }
    }

    /// An identifier that is no macro of the block or of the default rules.
    fn unknown_macros(
        &self,
        ast: &parser::Expr,
        expanded: &crate::loader::Expanded,
        out: &mut Vec<Diagnostic>,
    ) {
        let (ctx, catalog) = (self.ctx, Catalog::cached());
        let mut identifiers = Vec::new();
        collect_identifiers(ast, &mut identifiers);
        for (name, span) in identifiers {
            if name == TUNED && self.tuning {
                continue;
            }
            if !ctx.is_macro(&name) {
                let mut d = Diagnostic::warning(
                    codes::FALCO_UNKNOWN_MACRO,
                    format!(
                        "`{name}` is not a macro of this block or of the Falco default rules; the tenant must define it"
                    ),
                    range(self.text, self.to_text(expanded.original(span))),
                );
                let names = ctx
                    .macros
                    .keys()
                    .map(String::as_str)
                    .chain(catalog.macros.keys().map(String::as_str));
                if let Some(near) = near_miss(&name, names) {
                    d = d.with_suggestion(near);
                }
                out.push(d);
            }
        }
    }

    /// A value that names no list. Judged on the text before expansion:
    /// after it, a known list is gone.
    fn unknown_lists(&self, original: &parser::Expr, out: &mut Vec<Diagnostic>) {
        let mut list_values = Vec::new();
        collect_list_identifiers(original, &mut list_values);
        for (name, span) in list_values {
            if self.ctx.is_list(&name) {
                continue;
            }
            out.push(Diagnostic::warning(
                codes::FALCO_UNKNOWN_LIST,
                format!(
                    "`{name}` is not a list of this block or of the Falco default rules: it is compared as the single value '{name}'"
                ),
                range(self.text, self.to_text((span.start, span.end))),
            ));
        }
    }

    /// Syntax newer than the Falco the rules target, and `<NA>` checks.
    fn syntax_warnings(
        &self,
        ast: &parser::Expr,
        expanded: &crate::loader::Expanded,
        out: &mut Vec<Diagnostic>,
    ) {
        let text = self.text;
        let mut newer = Vec::new();
        compile::newer_syntax(ast, &mut newer);
        for (span, message) in newer {
            out.push(Diagnostic::warning(
                codes::FALCO_NEWER_SYNTAX,
                message,
                range(text, self.to_text(expanded.original(span))),
            ));
        }

        let mut na = Vec::new();
        compile::unsafe_na_checks(ast, &mut na);
        for span in na {
            out.push(Diagnostic::warning(
                codes::FALCO_UNSAFE_NA_CHECK,
                "comparing a `ka.` or `jevt.` field with `<NA>`: such a field may hold the string `<NA>`, so the check does not tell a missing value apart",
                range(text, self.to_text(expanded.original(span))),
            ));
        }
    }

    /// A syscall rule that matches too many event types, when nothing above
    /// is an error.
    fn event_type_warning(&self, ast: &parser::Expr, out: &mut Vec<Diagnostic>) {
        let (text, ctx) = (self.text, self.ctx);
        // Falco judges a tuning's event types on the tuned rule's condition with
        // the tuning's text appended (`<rule condition> <text>`).
        let tuned = if self.tuning {
            ctx.tuned_rule
                .as_deref()
                .and_then(|name| Catalog::cached().rules.get(name))
                .filter(|rule| rule.source == ctx.source())
                .and_then(|rule| {
                    let combined = format!("{} {text}", rule.condition);
                    parser::parse(&expand_lists(&combined, ctx).text).ok()
                })
        } else {
            None
        };
        let judged = if self.tuning {
            tuned.as_ref()
        } else {
            Some(ast)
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
    }
}

/// A field the catalogue does not know for *source*, with a near miss.
pub(crate) fn unknown_field_finding(
    name: &str,
    source: &str,
    span: parser::Span,
) -> compile::Finding {
    let catalog = Catalog::cached();
    let message = match catalog.lookup(name, source) {
        Lookup::OtherSource(field) => format!(
            "`{name}` is a field of the {} source, not of `{source}`",
            field
                .sources
                .iter()
                .map(|s| format!("`{s}`"))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        _ => format!("`{name}` is not a Falco field of the `{source}` source"),
    };
    compile::Finding {
        code: codes::FALCO_UNKNOWN_FIELD,
        level: compile::Level::Error,
        message,
        span,
        suggestion: field_near_miss(catalog, name, source),
    }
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
pub(crate) fn analyze_output_lines(text: &str, ctx: &Context) -> AnalyzeResult {
    let spec = HighlightSpec::shared().expect("highlight spec");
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
        let Some(next) = output_token(text, ctx, j, &mut diagnostics, &mut spans) else {
            break;
        };
        j = next;
    }
    AnalyzeResult {
        diagnostics,
        tokens: tokens_from_spans(spec, text, &spans).unwrap_or_default(),
    }
}

/// The `%` at byte `pct` of an output template: its diagnostics and token.
/// Where the scan resumes, or `None` when the template ends here.
fn output_token<'t>(
    text: &'t str,
    ctx: &Context,
    pct: usize,
    diagnostics: &mut Vec<Diagnostic>,
    spans: &mut Vec<(ByteSpan, &'t str)>,
) -> Option<usize> {
    let bytes = text.as_bytes();
    if pct == bytes.len() - 1 {
        diagnostics.push(Diagnostic::error(
            codes::FALCO_OUTPUT_SYNTAX,
            "invalid formatting syntax: formatting cannot end with a % (libsinsp)",
            range(text, ByteSpan::new(pct, pct + 1)),
        ));
        return None;
    }
    let mut k = pct + 1;
    while k < bytes.len() && bytes[k].is_ascii_digit() {
        k += 1;
    }
    if k == bytes.len() {
        diagnostics.push(Diagnostic::error(
            codes::FALCO_OUTPUT_SYNTAX,
            "invalid formatting syntax: formatting cannot end with a number (libsinsp)",
            range(text, ByteSpan::new(pct, k)),
        ));
        return None;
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
        return Some(k + p.len());
    }
    match longest_output_prefix(text, ctx, k, diagnostics) {
        Ok(consumed) => {
            spans.push((ByteSpan::new(pct, k + consumed), "property"));
            Some(k + consumed)
        }
        Err(findings) => {
            output_failure(text, ctx, (pct, k), &findings, diagnostics);
            Some(k + 1)
        }
    }
}

/// Shrink from the end of the text after `%` and its digits (at byte `k`)
/// until a prefix parses and compiles: the bytes it consumes, with the
/// warnings it raised pushed. Otherwise the findings of the first, longest
/// prefix that failed.
fn longest_output_prefix(
    text: &str,
    ctx: &Context,
    k: usize,
    diagnostics: &mut Vec<Diagnostic>,
) -> Result<usize, Vec<compile::Finding>> {
    let catalog = Catalog::cached();
    let rest = cut(text, k, text.len());
    let mut first_failure: Option<Vec<compile::Finding>> = None;
    for (expr, consumed) in compile::output_prefixes(rest) {
        let mut compiler = compile::Compiler::new(catalog, ctx.source());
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
            return Ok(consumed);
        }
        if first_failure.is_none() {
            first_failure = Some(compiler.findings);
        }
    }
    Err(first_failure.unwrap_or_default())
}

/// The diagnostic for the token at `(pct, k)` that no prefix compiled: the
/// first error of the longest prefix's findings, or an unknown filter.
fn output_failure(
    text: &str,
    ctx: &Context,
    (pct, k): (usize, usize),
    findings: &[compile::Finding],
    diagnostics: &mut Vec<Diagnostic>,
) {
    let rest = cut(text, k, text.len());
    let (code, message, span, suggestion) = if findings.is_empty() {
        (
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
        )
    } else {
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
    };
    let mut d = if ctx.known_source() {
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
}

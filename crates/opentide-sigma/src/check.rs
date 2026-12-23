//! The checks of sigma-1.0 and its highlight, in one walk over the tree (ADR 0014 §5a): [`walk`]
//! visits each element once, in preorder, keeps the nodes each document's checks need, hands
//! each token to the highlight, and when the walk is over runs the checks of each document on
//! what it kept.
//!
//! The walk keeps nodes, never tokens (a token's cursor is kept alive only until the next one);
//! the checks read a kept node's direct children through the typed AST ([`crate::ast`]), so no
//! check walks the tree again. The checks themselves are in `attributes.rs` (a document's keys),
//! `logsource.rs`, `search.rs` (search identifiers, field keys, modifiers and their values) and
//! `condition.rs` (what a condition refers to).
//!
//! Verus: out of scope (rule 5): the checks of sigma-1.0's rule profile mirror the specification; the wildcard pieces of the highlight are `wildcard`'s, proved

use crate::ast;
use crate::attributes::{self, Ctx, Top};
use crate::catalog::Document;
use crate::highlight::capture;
use crate::model::{self, Doc, Shape, key_of};
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use crate::wildcard::wildcards;
use crate::{Dialect, condition, logsource, search};
use foldhash::HashSet;
use opentide_core::{ByteSpan, Severity, codes};
use opentide_highlight::Capture;
use opentide_parse::ast::AstNode as _;
use opentide_parse::{Ancestors, walk_once};
use rowan::NodeOrToken;

/// One finding of a check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    /// Its `sigma_*` code.
    pub code: &'static str,
    /// Its severity (sigma-1.0, "Diagnostics").
    pub severity: Severity,
    /// What it says.
    pub message: String,
    /// Where it is, in bytes.
    pub span: ByteSpan,
    /// The name or text it suggests, when the code carries a suggestion.
    pub suggestion: Option<String>,
}

/// Where the checks of a document put their findings.
#[derive(Default)]
pub(crate) struct Sink {
    pub(crate) findings: Vec<Finding>,
}

impl Sink {
    /// Adds a finding and hands it back, to give it a suggestion.
    pub(crate) fn add(
        &mut self,
        code: &'static str,
        severity: Severity,
        span: ByteSpan,
        message: String,
    ) -> &mut Finding {
        let finding = Finding {
            code,
            severity,
            message,
            span,
            suggestion: None,
        };
        self.findings.push(finding);
        let last = self.findings.len() - 1;
        &mut self.findings[last]
    }

    pub(crate) fn error(&mut self, code: &'static str, span: ByteSpan, message: String) {
        self.add(code, Severity::Error, span, message);
    }

    pub(crate) fn warning(&mut self, code: &'static str, span: ByteSpan, message: String) {
        self.add(code, Severity::Warning, span, message);
    }

    pub(crate) fn hint(
        &mut self,
        code: &'static str,
        span: ByteSpan,
        message: String,
    ) -> &mut Finding {
        self.add(code, Severity::Hint, span, message)
    }

    /// A finding of `severity` with `suggestion` when there is one.
    pub(crate) fn suggest(
        &mut self,
        code: &'static str,
        severity: Severity,
        span: ByteSpan,
        message: String,
        suggestion: Option<&str>,
    ) {
        let finding = self.add(code, severity, span, message);
        finding.suggestion = suggestion.map(str::to_owned);
    }
}

/// Walks `root` once: the findings of the checks under `dialect`, and each token's highlight
/// capture handed to `highlight` in document order. `checks` is the dialect, and for each
/// document whether it has a syntax error (its checks do not run); `None` is the highlight
/// alone.
pub(crate) fn walk(
    root: &SyntaxNode,
    checks: Option<(Dialect, &[bool])>,
    mut highlight: impl FnMut(ByteSpan, Capture),
) -> Vec<Finding> {
    let mut w = Walker {
        broken: checks.map_or(&[], |(_, broken)| broken),
        collect: checks.is_some(),
        standard: matches!(checks, Some((Dialect::Standard, _))),
        ..Walker::default()
    };
    let mut ancestors: Ancestors<K> = Ancestors::default();
    walk_once(root, |element, depth| {
        count_visit();
        let above = ancestors.at(depth);
        w.leave(depth);
        match element {
            NodeOrToken::Node(node) => {
                w.node(&node, above, depth);
                ancestors.push(node.kind());
            }
            NodeOrToken::Token(token) => w.token(&token, above, &mut highlight),
        }
    });
    let mut sink = Sink {
        findings: std::mem::take(&mut w.findings),
    };
    let Some((dialect, _)) = checks else {
        return Vec::new();
    };
    let ctx = Ctx::new(dialect);
    for doc in &w.docs {
        document(&ctx, doc, &mut sink);
    }
    sink.findings
}

/// What the walk carries from one element to the next.
#[derive(Default)]
struct Walker<'b> {
    /// Findings of the walk itself (a repeated key, a value YAML cannot load).
    findings: Vec<Finding>,
    /// For each document, whether it has a syntax error (its checks do not run).
    broken: &'b [bool],
    /// Whether the walk keeps what the checks read (it does not for the highlight alone).
    collect: bool,
    /// Whether the checks are the standard dialect's.
    standard: bool,
    /// The documents entered so far, and what the walk kept of the ones whose checks run.
    entered: usize,
    docs: Vec<Doc>,
    /// How many findings the walk had when the document being walked was entered: an upper-case
    /// keyword under `standard` drops the document's findings since.
    doc_findings: usize,
    /// Whether the document being walked is one whose checks run.
    checked: bool,
    /// The document (of those entered) with a `%TAG` directive, which gives its tags other names:
    /// they are not judged.
    renamed_tags: Option<usize>,
    /// The depth of the field entry whose modifiers include `re`, while the walk is inside it:
    /// its values are regular expressions, so a `*` or a `?` in them is no wildcard.
    regex_entry: Option<usize>,
    /// The depth of the Sigma 1 aggregation, while the walk is inside it.
    aggregation: Option<usize>,
    /// The depth of a condition YAML cannot load, while the walk is inside it: its names are not
    /// checked.
    unloadable: Option<usize>,
}

impl Walker<'_> {
    /// The walk is at `depth`: what was open at that depth or below is closed.
    fn leave(&mut self, depth: usize) {
        for open in [
            &mut self.regex_entry,
            &mut self.aggregation,
            &mut self.unloadable,
        ] {
            if open.is_some_and(|d| depth <= d) {
                *open = None;
            }
        }
    }

    fn node(&mut self, node: &SyntaxNode, above: &[K], depth: usize) {
        let kind = node.kind();
        if kind == K::DOCUMENT {
            let broken = self.broken.get(self.entered).copied().unwrap_or(false);
            self.entered += 1;
            self.checked = self.collect && !broken;
            if self.checked {
                self.doc_findings = self.findings.len();
                self.docs.push(Doc {
                    node: Some(node.clone()),
                    ..Doc::default()
                });
            }
            return;
        }
        if kind == K::MAPPING_ENTRY && self.regex_entry.is_none() && has_regex(node) {
            self.regex_entry = Some(depth);
        }
        if !self.checked {
            return;
        }
        if self.unloadable.is_some() {
            return;
        }
        let Some(doc) = self.docs.last_mut() else {
            return;
        };
        match kind {
            K::CONDITION if model::is_unloadable(node) => self.unloadable = Some(depth),
            K::BLOCK_MAPPING | K::FLOW_MAPPING => {
                if let Some(found) = duplicate_keys(node) {
                    self.findings.extend(found);
                }
            }
            K::MAPPING_ENTRY => {
                if let Some(entry) = ast::MappingEntry::cast(node.clone()) {
                    // The top-level mapping of the document.
                    if depth == 3
                        && matches!(above.last(), Some(K::BLOCK_MAPPING | K::FLOW_MAPPING))
                    {
                        doc.top.push(entry);
                    } else if matches!(entry.key(), Some(ast::EntryKey::FieldKey(_))) {
                        // A field key is only ever a key of a search identifier's mapping, and
                        // a field's value is never one (the parser's `child_ctx`): no state is
                        // needed to find the fields.
                        doc.fields.push(entry);
                    }
                }
            }
            // A condition, and the names in it, are only ever in a `detection` or a `filter`
            // (the parser's `child_ctx`).
            K::CONDITION => {
                if let Some(c) = ast::Condition::cast(node.clone()) {
                    doc.conditions.push(c);
                }
            }
            K::AGGREGATION => {
                if self.aggregation.is_none() {
                    self.aggregation = Some(depth);
                    if let Some(a) = ast::Aggregation::cast(node.clone()) {
                        doc.aggregations.push(a);
                    }
                }
            }
            K::NAME_REF | K::OF_EXPR if self.aggregation.is_none() => {
                if let Some(e) = ast::CondExpr::cast(node.clone()) {
                    doc.refs.push(e);
                }
            }
            _ => {}
        }
    }

    fn token(
        &mut self,
        token: &SyntaxToken,
        above: &[K],
        highlight: &mut impl FnMut(ByteSpan, Capture),
    ) {
        let kind = token.kind();
        if self.standard && self.checked && matches!(kind, K::AND_KW | K::OR_KW) {
            self.upper_keyword(token);
        }
        if self.checked && matches!(kind, K::DIRECTIVE | K::TAG | K::INT | K::TIMESTAMP) {
            self.loads(token);
        }
        let Some(capture) = capture(token, above) else {
            return;
        };
        let range = token.text_range();
        if range.is_empty() {
            return;
        }
        let parent = above.last().copied();
        let wildcards = match kind {
            K::PLAIN | K::SQUOTED | K::DQUOTED => {
                parent == Some(K::SCALAR)
                    && self.regex_entry.is_none()
                    && above.contains(&K::SEARCH_IDENTIFIER)
            }
            K::NAME => parent == Some(K::OF_EXPR),
            _ => false,
        };
        if wildcards {
            split_wildcards(token, capture, highlight);
        } else {
            highlight(model::span(range), capture);
        }
    }

    /// Reports a value or a key YAML cannot load, wherever it is in the document: PyYAML stops
    /// there, so pySigma refuses the rule. The other checks read it as they do an alias. `token` is
    /// one of a kind that can hold such a value, or a directive.
    fn loads(&mut self, token: &SyntaxToken) {
        match token.kind() {
            K::DIRECTIVE => {
                if token.text().split([' ', '\t']).next() == Some("%TAG") {
                    self.renamed_tags = Some(self.entered);
                }
            }
            K::TAG if self.renamed_tags == Some(self.entered) => {}
            _ => {
                if let Some(message) = model::load_fault(token) {
                    self.findings.push(Finding {
                        code: codes::SIGMA_ATTRIBUTE_TYPE,
                        severity: Severity::Error,
                        message,
                        span: model::span(token.text_range()),
                        suggestion: None,
                    });
                }
            }
        }
    }

    /// The parser reads `AND` and `OR` between two operands as keywords, for HarfangLab's tenant
    /// (it never reads the dialect, ADR 0015); pySigma's are lower case, and standard Sigma
    /// refuses the upper-case ones. The first one breaks the document, as a syntax error does:
    /// one `sigma_parse_error` and no other check of it.
    fn upper_keyword(&mut self, token: &SyntaxToken) {
        // The lower-case keyword, every rule's, is read without an allocation (ADR 0014).
        let word = model::word(token.text());
        if !word.bytes().any(|b| b.is_ascii_uppercase()) {
            return;
        }
        let lower = word.to_ascii_lowercase();
        self.checked = false;
        self.docs.pop();
        self.findings.truncate(self.doc_findings);
        self.findings.push(Finding {
            code: codes::SIGMA_PARSE_ERROR,
            severity: Severity::Error,
            message: format!(
                "`{word}` is not a keyword in standard Sigma: pySigma's keywords are lower case, write `{lower}`"
            ),
            span: model::span(token.text_range()),
            suggestion: None,
        });
    }
}

/// Whether the field key of `entry` has the modifier `re`.
fn has_regex(entry: &SyntaxNode) -> bool {
    entry
        .children()
        .find(|n| n.kind() == K::FIELD_KEY)
        .is_some_and(|key| {
            key.children_with_tokens()
                .filter_map(NodeOrToken::into_token)
                .any(|t| t.kind() == K::MODIFIER && crate::model::piece(&t) == "re")
        })
}

/// A key that a mapping repeats: PyYAML keeps the last, so a selection would lose a test.
fn duplicate_keys(mapping: &SyntaxNode) -> Option<Vec<Finding>> {
    let entries = model::entries(mapping);
    if entries.len() < 2 {
        return None;
    }
    let mut seen: HashSet<String> = HashSet::default();
    let mut found = Vec::new();
    for entry in &entries {
        // An alias key has no text to compare.
        let Some((key, span)) = key_of(entry) else {
            continue;
        };
        if !seen.insert(key.clone()) {
            found.push(Finding {
                code: codes::SIGMA_DUPLICATE_KEY,
                severity: Severity::Error,
                message: format!(
                    "the key `{key}` repeats one of this mapping: YAML keeps the last, and the first is lost"
                ),
                span,
                suggestion: None,
            });
        }
    }
    (!found.is_empty()).then_some(found)
}

/// Hands `token`'s text to the highlight in pieces: each unescaped `*` and `?` an operator, the
/// text between them `capture`. A backslash escapes `*`, `?` and a backslash.
fn split_wildcards(
    token: &SyntaxToken,
    capture: Capture,
    highlight: &mut impl FnMut(ByteSpan, Capture),
) {
    let start = usize::from(token.text_range().start());
    let text = token.text();
    let mut piece = 0;
    for i in wildcards(text) {
        if piece < i {
            highlight(ByteSpan::new(start + piece, start + i), capture);
        }
        highlight(ByteSpan::new(start + i, start + i + 1), Capture::OPERATOR);
        piece = i + 1;
    }
    if piece < text.len() {
        highlight(ByteSpan::new(start + piece, start + text.len()), capture);
    }
}

/// The checks of one document, on what the walk kept.
fn document(ctx: &Ctx, doc: &Doc, sink: &mut Sink) {
    let top: Vec<Top> = doc
        .top
        .iter()
        .filter_map(|entry| {
            let (name, span) = key_of(entry)?;
            Some(Top {
                name,
                span,
                entry: entry.clone(),
            })
        })
        .collect();
    let Some(first) = top.first() else {
        // No mapping: an empty document is ignored; a list or a scalar is no rule.
        if let Some(value) = doc
            .node
            .as_ref()
            .and_then(|n| ast::Document::cast(n.clone()))
            .and_then(|d| d.value())
        {
            let shape = Shape::of(Some(value));
            if let (Some(span), false) = (shape.span(), matches!(shape, Shape::Alias(_))) {
                sink.error(
                    codes::SIGMA_ATTRIBUTE_TYPE,
                    span,
                    "a Sigma document is a mapping of attributes (title, logsource, detection, ...)"
                        .to_owned(),
                );
            }
        }
        return;
    };
    let kind = attributes::classify(&top);
    attributes::document(ctx, kind, &top, first.span, sink);
    let ls = logsource::check(ctx, kind, &top, sink);
    match kind {
        Document::Correlation => {}
        Document::Filter | Document::Detection => {
            if kind == Document::Filter
                && let Some(filter) = attributes::find(&top, "filter")
            {
                attributes::filter(filter, sink);
            }
            search::section(ctx, kind, &top, &ls, doc, sink);
            condition::check(ctx, kind, &top, doc, sink);
        }
    }
}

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

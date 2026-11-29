//! I/O-free EQL engine for Elastic Security `eql` rules: parse, the checks
//! Elasticsearch's EQL builder makes after the grammar, the function
//! catalog, highlighting, hover, completion, and signature help.
//!
//! Builder checks follow `x-pack/plugin/eql/.../parser/LogicalPlanBuilder.java`
//! and `AbstractBuilder.java`: `maxspan` units, `runs`, sequence and sample
//! sizes, missing events, pipes, and Endgame syntax Elasticsearch rejects.
//! `check::semantics` adds the Verifier's literal type checks and the planner's
//! field-versus-field rule; `lexical` follows the lexer where the grammar
//! cannot (nested block comments, the expression-depth pre-scan).
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead.

#![expect(
    missing_docs,
    reason = "imported from language-server with public items undocumented: crates/AGENTS.md, Lints"
)]
#![expect(
    clippy::too_many_lines,
    reason = "engine dispatchers match every node kind in one function"
)]
mod assist;
/// The typed AST `cargo xtask codegen` writes from `eql.ungram`. Public but hidden, as SPL's
/// and KQL's, so that the accessors no check reads yet are not dead code.
#[doc(hidden)]
#[path = "generated/ast.rs"]
pub mod ast;
mod ast_ext;
mod builder;
mod catalog;
mod catalog_model;
mod check;
mod ecs;
mod highlight;
// The lexer, the comment pre-scan, the parser and the kinds: public but hidden, as the typed
// AST, for the crate's corpus, tree and conformance tests (`tests/`). Not an API.
#[doc(hidden)]
pub mod lexer;
#[doc(hidden)]
pub mod lexical;
mod nav;
mod parsed;
#[doc(hidden)]
pub mod parser;
mod regex;
#[doc(hidden)]
pub mod syntax;

pub use assist::{completions, hover, signature_help};
pub use catalog::Catalog;
pub use catalog_model::{FunctionRow, ParamRow, PipeRow};
pub use ecs::ecs_diagnostics;

use opentide_core::{ByteSpan, Diagnostic};
use opentide_highlight::HighlightToken;
use opentide_parse::ast::AstNode;

/// `text[start..end]`, a range this crate computes: a token's bounds, a
/// character's, or an ASCII byte's, so its ends are char boundaries. A range
/// that is not fails a debug assertion and reads as empty.
pub(crate) fn cut(text: &str, start: usize, end: usize) -> &str {
    let piece = text.get(start..end);
    debug_assert!(piece.is_some(), "{start}..{end} in {} bytes", text.len());
    piece.unwrap_or_default()
}
#[doc(hidden)]
pub use syntax::{Lang, SyntaxKind, SyntaxNode, SyntaxToken};

/// Units `LogicalPlanBuilder.visitSequenceParams` accepts.
const MAXSPAN_UNITS: &[(&str, u64)] = &[
    ("ms", 1),
    ("s", 1_000),
    ("m", 60_000),
    ("h", 3_600_000),
    ("d", 86_400_000),
];

const MAX_RUNS: u64 = 100;
/// A sequence expands to at most this many queries after `runs`.
const MAX_SEQUENCE_QUERIES: u64 = 256;
const KEYWORD_WORDS: &[&str] = &[
    "and", "any", "by", "false", "in", "join", "like", "maxspan", "not", "null", "of", "or",
    "regex", "sample", "sequence", "true", "until", "where", "with",
];
const MAX_SAMPLE_QUERIES: usize = 5;

pub struct AnalyzeResult {
    pub diagnostics: Vec<Diagnostic>,
    pub tokens: Vec<HighlightToken>,
}

/// Parses `source` as Elasticsearch reads it (the lexer ends a block comment where its lexer
/// does, nested ones too), with what `lexical` finds about its comments.
pub(crate) fn parse_prepared(source: &str) -> Option<(parsed::Parsed, lexical::Prepared)> {
    let prepared = lexical::prepare(source);
    Some((parsed::parse(source), prepared))
}

thread_local! {
    /// The steps of the analysis's inner loops on this thread: [`steps`].
    static STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts one step of an inner loop: a child looked at for a span or hover, an operand typed,
/// a run level folded, a parent climbed.
pub(crate) fn step() {
    STEPS.set(STEPS.get().wrapping_add(1));
}

/// How many steps of its inner loops the analysis has taken on this thread. For the tests that
/// hold the work to linear in the query (`tests/analysis_runs.rs`): counted, not timed, so the
/// checks are deterministic. Not API.
#[doc(hidden)]
pub fn steps() -> usize {
    STEPS.get()
}

#[cfg(test)]
thread_local! {
    /// The elements the analysis's walk visited on this thread: [`visits`].
    static VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts one element the analysis's walk visited, in tests (ADR 0014 §7).
#[inline]
pub(crate) fn count_visit() {
    #[cfg(test)]
    VISITS.set(VISITS.get() + 1);
}

/// How many elements the analysis's walk visited on this thread.
#[cfg(test)]
pub(crate) fn visits() -> usize {
    VISITS.get()
}

/// Analyze an EQL query: its diagnostics and highlight tokens. The findings'
/// ranges come from one line table ([`opentide_core::with_line_index`]).
pub fn analyze(source: &str) -> AnalyzeResult {
    opentide_core::with_line_index(source, || check::analyze_lines(source))
}

/// The EQL [`QueryEngine`](opentide_highlight::QueryEngine) (#1953):
/// [`analyze`] behind the shared interface.
#[derive(Debug, Clone, Copy, Default)]
pub struct Engine;

impl opentide_highlight::QueryEngine for Engine {
    fn language(&self) -> opentide_core::LanguageId {
        opentide_core::LanguageId::Eql
    }

    fn analyze_for(
        &self,
        source: &str,
        _setting: &opentide_highlight::Setting<'_>,
    ) -> opentide_highlight::AnalyzeResult {
        let r = analyze(source);
        opentide_highlight::AnalyzeResult {
            diagnostics: r.diagnostics,
            tokens: r.tokens,
        }
    }

    fn hover(
        &self,
        source: &str,
        offset: usize,
        _setting: &opentide_highlight::Setting<'_>,
    ) -> Option<String> {
        hover(source, offset)
    }

    fn completions(
        &self,
        source: &str,
        offset: usize,
        _setting: &opentide_highlight::Setting<'_>,
    ) -> Vec<opentide_core::CompletionItem> {
        completions(source, offset)
    }

    fn signature_help(
        &self,
        source: &str,
        offset: usize,
        _setting: &opentide_highlight::Setting<'_>,
    ) -> Option<opentide_core::SignatureHelp> {
        signature_help(source, offset)
    }
}

/// One `sequence` in a query, for rule-level checks such as Tide's
/// scheduling advisories.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SequenceInfo {
    /// The `sequence` keyword.
    pub span: ByteSpan,
    /// `with maxspan=...`, when the sequence has one.
    pub maxspan: Option<Maxspan>,
}

/// A sequence's `maxspan` clause.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Maxspan {
    /// The value and unit (`5m`).
    pub span: ByteSpan,
    /// Length in milliseconds; `None` when Elasticsearch rejects the value
    /// (`eql_maxspan_unit` reports why).
    pub millis: Option<u64>,
}

/// Every `sequence` in the query, with its `maxspan` in milliseconds.
pub fn sequences(source: &str) -> Vec<SequenceInfo> {
    let Some((parsed, _)) = parse_prepared(source) else {
        return Vec::new();
    };
    parsed
        .syntax
        .descendants()
        .filter_map(ast::Sequence::cast)
        .map(|sequence| {
            let maxspan = sequence
                .params()
                .next()
                .and_then(|p| p.maxspan())
                .map(|unit| Maxspan {
                    span: nav::span(unit.syntax()),
                    millis: maxspan_millis(&unit, source),
                });
            SequenceInfo {
                span: nav::first_child_span(sequence.syntax()),
                maxspan,
            }
        })
        .collect()
}

fn maxspan_millis(unit: &ast::TimeUnit, source: &str) -> Option<u64> {
    let value = unit
        .value()
        .and_then(|v| nav::text(v.syntax(), source).parse::<u64>().ok())
        .filter(|v| *v > 0)?;
    let suffix = nav::text(unit.unit()?.syntax(), source);
    let factor = MAXSPAN_UNITS.iter().find(|(n, _)| *n == suffix)?.1;
    Some(value.saturating_mul(factor))
}

/// Each valid `with maxspan=` in the query: its span and length in
/// milliseconds. Tide compares these with the rule's `scheduling`
/// ([elastic-1.0] Advisories). [`sequences`] also lists sequences without one.
pub fn sequence_maxspans(source: &str) -> Vec<(ByteSpan, u64)> {
    sequences(source)
        .into_iter()
        .filter_map(|s| s.maxspan)
        .filter_map(|m| m.millis.map(|ms| (m.span, ms)))
        .collect()
}

/// Whether `source` parses without an error: the parse alone, with no
/// analysis, for the throughput benchmark (`cargo bench --bench throughput`, ADR
/// 0014). Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn parses(source: &str) -> bool {
    parser::parse(source).errors.is_empty()
}

/// Whether the grammar reports an error in `source`, and the `Debug` names of
/// the kinds of its tree, nodes and tokens in preorder: what the corpus gate of
/// `opentide-analysis` reads. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_kinds(source: &str) -> (bool, Vec<String>) {
    opentide_parse::debug_kinds::<syntax::Lang>(&parser::parse(source))
}

/// For each syntax error of `source`, the `Debug` names of the nodes it was recorded in: what
/// the corpus gate of `opentide-analysis` reads to check that an invalid fixture fails in
/// the production it names. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_error_kinds(source: &str) -> Vec<Vec<String>> {
    opentide_parse::debug_error_kinds::<syntax::Lang>(&parser::parse(source))
}

/// The `Debug` names of the node kinds the grammar declares, the error node
/// left out: the productions the corpus gate of `opentide-analysis` asks a
/// fixture of. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_node_kinds() -> Vec<String> {
    syntax::node_kinds()
}

#[cfg(test)]
mod tests;

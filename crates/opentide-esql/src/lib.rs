//! I/O-free ES|QL engine: parse, catalog diagnostics, highlighting, hover,
//! completion, and signature help for Elastic Security `esql` rules.
//!
//! The catalog is Elastic's generated function and command definitions
//! (`data/catalogs/esql/`). Names the catalog does not know are diagnostics, not
//! parse errors: Kibana 9.4 and 9.5 drop an unknown command from a
//! non-aggregating rule and run the rest, so the editor has to say so.
//!
//! # Stack versions
//!
//! [`analyze`] checks a query against every stack elastic-1.0 supports
//! (Kibana 8.19 and 9.x). [`analyze_for`] takes an optional [`StackTarget`]
//! (`"9.5"`, `"serverless"`: the tenant `version` key proposed in
//! opentidehq/specifications#59) and checks against that stack only.
//!
//! # Output columns
//!
//! [`output_columns`] returns the column names a query produces when they can
//! be known without the index mappings.
//!
//! # Indices
//!
//! [`analyze_for`] reads the indices `FROM` names ([`source_indices`]). Where
//! the workspace declares Elastic indices, an undeclared one is
//! `elastic_dataset_not_declared`. Where every one holds ECS documents
//! (`logs-*`), columns read straight from them are checked against ECS
//! ([`ecs_diagnostics`]) and the columns `visibility.toml` declares for them.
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
pub mod catalog;
mod catalog_model;
mod columns;
mod ecs;
mod gates;
// The lexer, the parser and the kinds: public but hidden, as the typed AST, for the crate's
// corpus, tree and conformance tests (`tests/`). Not an API.
#[doc(hidden)]
pub mod lexer;
#[doc(hidden)]
pub mod parser;
#[doc(hidden)]
pub mod syntax;
mod tree;

// What the generated typed AST names from the crate root (`use crate::{..}`).
#[doc(hidden)]
pub use syntax::{Lang, SyntaxKind, SyntaxNode, SyntaxToken};

/// The typed AST `cargo xtask codegen` writes from `esql.ungram`.
#[doc(hidden)]
#[path = "generated/ast.rs"]
pub mod ast;
pub mod version;

pub use catalog::{Catalog, CommandRow, FunctionRow, Lifecycle, StackVersion, TypeRow};
pub use columns::output_columns;
pub use ecs::{ecs_diagnostics, source_indices};
pub use version::{Availability, RELEASES, StackTarget};

/// `text[start..end]`, a range this crate computes: a token's bounds, a
/// character's, or an ASCII byte's, so its ends are char boundaries. A range
/// that is not fails a debug assertion and reads as empty.
pub(crate) fn cut(text: &str, start: usize, end: usize) -> &str {
    let piece = text.get(start..end);
    debug_assert!(piece.is_some(), "{start}..{end} in {} bytes", text.len());
    piece.unwrap_or_default()
}

use gates::{
    SyntaxElement, element_span, first_token, is_named, nodes_after, parts, span_of, text_of,
};
use opentide_core::{
    ByteSpan, CompletionItem, Diagnostic, ParameterInformation, Range, Severity, SignatureHelp,
    SignatureInformation, codes, span_to_range,
};
use opentide_highlight::{HighlightSpec, HighlightToken, tokens_from_spans};
use rowan::NodeOrToken;
use std::collections::HashMap;
use syntax::SyntaxKind as K;

pub struct AnalyzeResult {
    pub diagnostics: Vec<Diagnostic>,
    pub tokens: Vec<HighlightToken>,
}

/// The production names of the ES|QL tree's named nodes (`from_command`), for
/// the corpus gate in `opentide-analysis`. Not API.
#[doc(hidden)]
pub fn production_names() -> Vec<&'static str> {
    tree::production_names()
}

/// Whether the ES|QL parser reports a problem in `source`, and the production
/// names of its tree's named nodes in preorder, for the corpus gate in
/// `opentide-analysis`. Not API.
#[doc(hidden)]
pub fn debug_kinds(source: &str) -> (bool, Vec<&'static str>) {
    tree::named_kinds(source)
}

/// For each syntax error of `source`, the production names of the nodes it was recorded in,
/// for the corpus gate in `opentide-analysis`. Not API.
#[doc(hidden)]
#[must_use]
pub fn debug_error_kinds(source: &str) -> Vec<Vec<&'static str>> {
    tree::error_kinds(source)
}

/// How many times this thread has parsed an ES|QL query: one per call of an
/// entry point (`tests/entry_points.rs`). Not API.
#[doc(hidden)]
pub fn parses() -> usize {
    tree::parses()
}

/// The lossless tree of `source`, for the typed AST's tests
/// (`tests/ast_accessors.rs`). Not API.
#[doc(hidden)]
pub fn syntax_tree(source: &str) -> SyntaxNode {
    SyntaxNode::new_root(parser::parse(source).green)
}

/// Analyze against every supported stack (8.19 and 9.x). Same as
/// `analyze_for(source, None)`.
pub fn analyze(source: &str) -> AnalyzeResult {
    analyze_for(source, None)
}

/// The ES|QL [`QueryEngine`](opentide_highlight::QueryEngine) (#1953):
/// [`analyze`] behind the shared interface.
///
/// The stack is the setting's ([`StackTarget::parse`]); a query on its own
/// has no Elastic tenant, so no stack target.
#[derive(Debug, Clone, Copy, Default)]
pub struct Engine;

impl opentide_highlight::QueryEngine for Engine {
    fn language(&self) -> opentide_core::LanguageId {
        opentide_core::LanguageId::Esql
    }

    fn analyze_for(
        &self,
        source: &str,
        setting: &opentide_highlight::Setting<'_>,
    ) -> opentide_highlight::AnalyzeResult {
        let r = analyze_for(source, setting.stack.and_then(StackTarget::parse));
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

/// Analyze for one stack.
///
/// With `None`, a name or form that some supported stack lacks is
/// information (a warning when the newest stack lacks it too: a removed
/// form). With `Some(target)`, a name or form that target lacks is a warning;
/// what other stacks lack is not reported. Snapshot-only names are an error
/// either way.
pub fn analyze_for(source: &str, target: Option<StackTarget>) -> AnalyzeResult {
    with_lines(source, || analyze_with_lines(source, target))
}

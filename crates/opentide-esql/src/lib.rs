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
//! (Kibana 8.19 and 9.x). [`analyze_with`] takes an optional [`StackTarget`]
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
//! [`analyze_with`] reads the indices `FROM` names ([`source_indices`]). Where
//! the workspace declares Elastic indices, an undeclared one is
//! `elastic_dataset_not_declared`. Where every one holds ECS documents
//! (`logs-*`), columns read straight from them are checked against ECS
//! ([`ecs_diagnostics`]) and the columns `visibility.toml` declares for them.
//!
//! # The queries inside `KQL()` and `QSTR()`
//!
//! The string of `KQL("…")` is parsed and checked as KQL the way Elasticsearch reads it
//! ([`opentide_kuery::elasticsearch`]), and the string of `QSTR("…")` as Lucene; the findings
//! and the highlight are at their place in the string. [`query_at`] gives the query the cursor
//! is in, for hover and completion.
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![expect(
    missing_docs,
    reason = "imported from language-server with public items undocumented: crates/AGENTS.md, Lints"
)]
mod assist;
pub mod catalog;
mod catalog_model;
mod check;
mod columns;
mod ecs;
mod embedded;
mod highlight;
// The grammar the parser is proved equal to: read by a proof run alone.
#[cfg(verus_keep_ghost)]
#[doc(hidden)]
pub mod grammar;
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
pub use columns::{filtered_columns, output_columns, redefines_column, removes_column};
pub use ecs::{ecs_diagnostics, source_indices};
pub use embedded::{InnerQuery, query_at};
pub use version::{Availability, RELEASES, StackTarget};

pub use assist::{completions, hover, signature_help};
pub use check::requests_document_id;
#[doc(hidden)]
pub use check::suggestion_scans;

use opentide_core::text::cut;

pub use opentide_highlight::AnalyzeResult;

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
pub fn parse_count() -> usize {
    tree::parse_count()
}

/// Whether `source` parses without an error: the parse alone, with no
/// analysis, as the other query crates' `parses` do, for the throughput
/// benchmark (`cargo bench --bench throughput`, ADR 0014). Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn parses(source: &str) -> bool {
    !tree::parse(source).has_error()
}

/// The lossless tree of `source`, for the typed AST's tests
/// (`tests/ast_accessors.rs`). Not API.
#[doc(hidden)]
pub fn syntax_tree(source: &str) -> SyntaxNode {
    SyntaxNode::new_root(parser::parse(source).green)
}

/// What `opentide-lower` reads of a query beside its tree. Not API.
///
/// Verus: out of scope (rule 1): each function hands on another's answer.
#[doc(hidden)]
pub mod reading {
    use crate::SyntaxNode;

    /// The value of a string literal; `None` at an invalid escape.
    #[must_use]
    pub fn string_value(raw: &str) -> Option<String> {
        crate::check::string_value(raw)
    }

    /// A dotted name with its backquotes read; `None` for one with a parameter.
    #[must_use]
    pub fn name(node: &SyntaxNode, source: &str) -> Option<String> {
        crate::columns::qualified_of(node, source)
    }

    /// The columns a `DISSECT` pattern sets.
    #[must_use]
    pub fn dissect_keys(pattern: &str) -> Option<Vec<String>> {
        crate::columns::dissect_keys(pattern)
    }

    /// The columns a `GROK` pattern sets.
    #[must_use]
    pub fn grok_names(pattern: &str) -> Option<Vec<String>> {
        crate::columns::grok_names(pattern)
    }
}

/// Whether the query's own pipeline has a `LIMIT` command: read from the tree,
/// so a string, a comment, or a `FORK` branch or `EXPLAIN` subquery that
/// mentions one does not count (#2813).
#[must_use]
pub fn has_top_level_limit(source: &str) -> bool {
    let root = syntax_tree(source);
    root.children()
        .find(|n| n.kind() == SyntaxKind::QUERY)
        .is_some_and(|query| {
            query
                .children()
                .any(|command| command.kind() == SyntaxKind::LIMIT_COMMAND)
        })
}

/// Analyze against every supported stack (8.19 and 9.x). Same as
/// `analyze_with(source, None)`.
pub fn analyze(source: &str) -> AnalyzeResult {
    analyze_with(source, None)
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
    ) -> AnalyzeResult {
        analyze_with(source, setting.stack.and_then(StackTarget::parse))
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
pub fn analyze_with(source: &str, target: Option<StackTarget>) -> AnalyzeResult {
    check::with_lines(source, || check::analyze_with_lines(source, target))
}

#[cfg(test)]
mod tests;

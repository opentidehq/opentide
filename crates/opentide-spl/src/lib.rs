//! I/O-free SPL engine. Catalogs compiled in; unknown commands are never silently eaten.
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![expect(
    missing_docs,
    reason = "imported from language-server with public items undocumented: crates/AGENTS.md, Lints"
)]

mod arguments;
mod assist;
mod catalog;
mod check;
mod cim;
mod declared;
#[cfg(verus_keep_ghost)]
#[doc(hidden)]
pub mod grammar;
mod hidden;
mod highlight;
mod lexer;
mod operands;
mod parser;
mod perf;
mod scan;
mod search_operators;
#[doc(hidden)]
pub mod syntax;

pub use assist::{completions, hover, signature_help};
pub use catalog::Catalog;
#[cfg(debug_assertions)]
#[doc(hidden)]
pub use check::unknown_command_findings;

#[cfg(debug_assertions)]
#[doc(hidden)]
pub use scan::nested_scans;

// What the generated typed AST names from the crate root (`use crate::{..}`).
#[doc(hidden)]
pub use syntax::{Lang, SyntaxKind, SyntaxNode, SyntaxToken};

/// The typed AST `cargo xtask codegen` writes from `spl.ungram`.
#[doc(hidden)]
#[path = "generated/ast.rs"]
pub mod ast;

pub use catalog_model::{CommandOption, CommandRow, DatamodelRow, FieldRow, FunctionRow, MacroRow};

mod catalog_model;
mod index;
mod parens;
mod types;

pub use opentide_highlight::AnalyzeResult;

/// The byte offset of the first token of `source` that is not white space or a
/// ```` ``` ```` comment: where its first command (or its first search term)
/// starts. `source.len()` when it has none.
#[must_use]
pub fn code_start(source: &str) -> usize {
    let (root, _) = parser::parse(source);
    root.descendants_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
        .find(|token| {
            !matches!(
                token.kind(),
                syntax::SyntaxKind::WHITESPACE | syntax::SyntaxKind::COMMENT
            )
        })
        .map_or(source.len(), |token| {
            usize::from(token.text_range().start())
        })
}

/// Analyzes `source`: syntax errors, the catalog checks, and highlighting,
/// on the pure-Rust parser (`parser.rs`, the walk of `check.rs`).
pub fn analyze(source: &str) -> AnalyzeResult {
    check::analyze(source)
}

/// The Splunk SPL [`QueryEngine`](opentide_highlight::QueryEngine) (#1953):
/// [`analyze`] behind the shared interface.
#[derive(Debug, Clone, Copy, Default)]
pub struct Engine;

impl opentide_highlight::QueryEngine for Engine {
    fn language(&self) -> opentide_core::LanguageId {
        opentide_core::LanguageId::Spl
    }

    fn analyze_for(
        &self,
        source: &str,
        _setting: &opentide_highlight::Setting<'_>,
    ) -> AnalyzeResult {
        analyze(source)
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

/// Whether `source` parses without an error: the parse alone, with no
/// analysis, for the throughput benchmark (`cargo bench --bench throughput`, ADR
/// 0014). Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn parses(source: &str) -> bool {
    parser::parse(source).1.errors.is_empty()
}

/// The tree of `source` when it parses without a syntax error, `None` otherwise: a broken
/// tree's parts are not certain. For `opentide-analysis`'s backtest classification, which reads
/// the typed tree and never the text. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn syntax_tree(source: &str) -> Option<SyntaxNode> {
    let (root, parse) = parser::parse(source);
    parse.errors.is_empty().then_some(root)
}

/// Whether the grammar reports an error in `source`, and the `Debug` names of
/// the kinds of its tree, nodes and tokens in preorder: what the corpus gate of
/// `opentide-analysis` reads. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_kinds(source: &str) -> (bool, Vec<String>) {
    opentide_parse::debug_kinds::<Lang>(&parser::parse(source).1)
}

/// For each syntax error of `source`, the `Debug` names of the nodes it was recorded in: what
/// the corpus gate of `opentide-analysis` reads to check that an invalid fixture fails in
/// the production it names. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_error_kinds(source: &str) -> Vec<Vec<String>> {
    opentide_parse::debug_error_kinds::<Lang>(&parser::parse(source).1)
}

/// The `Debug` names of the node kinds the grammar declares, the error node
/// left out: the productions the corpus gate of `opentide-analysis` asks a
/// fixture of. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_node_kinds() -> Vec<String> {
    (SyntaxKind::SOURCE_FILE as u16..SyntaxKind::ERROR as u16)
        .map(|raw| {
            format!(
                "{:?}",
                <Lang as rowan::Language>::kind_from_raw(rowan::SyntaxKind(raw))
            )
        })
        .collect()
}

#[cfg(test)]
mod tests;

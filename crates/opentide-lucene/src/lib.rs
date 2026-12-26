//! I/O-free engine for the Lucene classic query syntax, as Elasticsearch's
//! `query_string` reads it (Elastic Security rules with `language: lucene`),
//! as Carbon Black Cloud watchlist queries use it, and as Graylog event
//! definitions and searches use it ([`graylog`]).
//!
//! Boolean operators are upper case only: a lower-case `and` between two
//! clauses is a search term, so the clause list silently widens. Clauses have
//! no precedence (`a OR b AND c` is `a +b +c`), escapes are dropped one
//! backslash at a time, and a tab or newline inside a range glues tokens.
//! `/regexp/` bodies are Lucene's own regular-expression grammar
//! ([`regexp`]). Those are the checks this engine adds after the grammar.
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![expect(
    missing_docs,
    reason = "imported from language-server with public items undocumented: crates/AGENTS.md, Lints"
)]
mod assist;
pub mod carbon_black;
mod check;
mod ecs;
#[cfg(verus_keep_ghost)]
mod grammar;
pub mod graylog;
pub mod graylog_schema;
mod highlight;
mod lexer;
mod parser;
pub mod reading;
pub mod regexp;
mod scan;
mod syntax;
#[cfg(test)]
mod tests;
mod tree;

#[doc(hidden)]
pub use syntax::{Lucene as Lang, SyntaxKind, SyntaxNode};

pub use assist::{completions, completions_dialect, fields, hover, hover_dialect};
pub use ecs::ecs_diagnostics;

/// The tree of `source` and its errors as indented text, for the snapshot
/// tests of the parser (`tests/trees.rs`). Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_parse(source: &str) -> String {
    parser::debug(source)
}

/// The `Debug` name of each lexeme's kind of `source`, with its byte range: what
/// `tests/lexer_corpus.rs` and `tests/keywords.rs` read. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_lex(source: &str) -> Vec<(String, std::ops::Range<usize>)> {
    lexer::lex(source, false)
        .iter()
        .map(|l| {
            let kind = syntax::SyntaxKind::from_raw(l.kind);
            (format!("{kind:?}"), l.range.into())
        })
        .collect()
}

/// The text of the tree [`analyze`] parses of `source`, and the kind of each of its errors:
/// what `tests/parser_depth.rs` reads. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_roundtrip(source: &str) -> (String, Vec<opentide_parse::ErrorKind>) {
    let (root, parse) = parser::parse(source);
    (
        root.to_string(),
        parse.errors.iter().map(|e| e.kind).collect(),
    )
}

/// The grammar's nesting limit (`(`, `field:(`): deeper is one `TooDeep` error. Not part of
/// the API.
#[doc(hidden)]
pub const DEBUG_MAX_DEPTH: u32 = parser::MAX_DEPTH;

use opentide_core::platform::PlatformId;
use opentide_core::text::cut;

use tree::Tree;
use vstd::prelude::*;

/// Which product runs the query. One grammar serves them all, but for Carbon
/// Black's bare networks; the diagnostics differ where the products do.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Dialect {
    /// Elasticsearch `query_string` (Elastic Security `language: lucene`).
    #[default]
    Elastic,
    /// Carbon Black Cloud watchlist queries (Solr's classic parser, default
    /// operator AND). Deploy joins the lines of the query with spaces.
    CarbonBlack,
    /// Graylog searches and event definitions (graylog-1.0): OpenSearch or
    /// Elasticsearch `query_string`, unchanged, with leading wildcards off.
    /// Elastic's checks, without the ECS and Kibana KQL advice, plus
    /// Graylog's own ([`graylog`]).
    Graylog,
    /// The query in ES|QL's `QSTR("…")` (#4475): Elasticsearch's `query_string`.
    Esql {
        /// `QSTR`'s default, unless its options say `"lenient": false`: a regexp Lucene rejects
        /// matches nothing instead of failing the query.
        lenient: bool,
    },
}

impl Dialect {
    /// Whether the network of an IPv4 field is one term, its `/` bare
    /// (`netconn_ipv4:192.168.0.0/24`): Carbon Black Cloud documents that form.
    /// In every other product that `/` opens a regular expression.
    pub(crate) fn bare_networks(self) -> bool {
        self == Dialect::CarbonBlack
    }

    /// The dialect of a detection platform, as a `configurations` key:
    /// `carbon_black_cloud` and `graylog` have their own, every other
    /// platform (and none) is Elastic's.
    pub fn for_platform(platform: &str) -> Self {
        match PlatformId::parse(platform) {
            Some(PlatformId::CarbonBlackCloud) => Dialect::CarbonBlack,
            Some(PlatformId::Graylog) => Dialect::Graylog,
            Some(
                PlatformId::Sentinel
                | PlatformId::MicrosoftDefender
                | PlatformId::Splunk
                | PlatformId::SentinelOne
                | PlatformId::Crowdstrike
                | PlatformId::Harfanglab
                | PlatformId::Elastic
                | PlatformId::Sysdig
                | PlatformId::Bitdefender
                | PlatformId::Exabeam
                | PlatformId::GoogleSecops
                | PlatformId::Datadog,
            )
            | None => Dialect::Elastic,
        }
    }
}

pub use opentide_highlight::AnalyzeResult;

/// Whether the Lucene query string grammar accepts `source`: no syntax error.
/// The Kibana KQL engine asks it of a query Kibana rejects (a sign the query
/// was written for `language: lucene`); pass it to `opentide_kuery::analyze`.
#[must_use]
pub fn parses(source: &str) -> bool {
    parser::accepts(source, Dialect::Elastic)
}

/// [`parses`] as `dialect` reads `source` ([`Dialect::bare_networks`]). For the
/// exclusions compiler. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn parses_dialect(source: &str, dialect: Dialect) -> bool {
    parser::accepts(source, dialect)
}

/// The tree of `source` when it parses without a syntax error, `None` otherwise: a broken tree's
/// parts are not certain. For `opentide-analysis`'s backtest classification, which reads the tree
/// and never the text. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn syntax_tree(source: &str) -> Option<SyntaxNode> {
    syntax_tree_in(source, Dialect::Elastic)
}

/// [`syntax_tree`] as `dialect` reads `source`: a Carbon Black network is one term. Not part of
/// the API.
#[doc(hidden)]
#[must_use]
pub fn syntax_tree_in(source: &str, dialect: Dialect) -> Option<SyntaxNode> {
    let (root, parse) = parser::parse_in(source, dialect);
    parse.errors.is_empty().then_some(root)
}

/// The parse [`analyze`] runs, tree included, and its error count: the
/// throughput benchmark's parse (`cargo bench --bench throughput`, ADR 0014).
/// Not API.
#[doc(hidden)]
#[must_use]
pub fn parse_tree(source: &str) -> usize {
    Tree::parse(source).errors.len()
}

pub fn analyze(source: &str) -> AnalyzeResult {
    analyze_with(source, Dialect::Elastic)
}

/// The Lucene query string [`QueryEngine`](opentide_highlight::QueryEngine) (#1953):
/// [`analyze`] behind the shared interface.
///
/// The dialect is the platform's ([`Dialect::for_platform`]): Elastic's, the
/// default, unless it names Carbon Black Cloud or Graylog.
#[derive(Debug, Clone, Copy, Default)]
pub struct Engine;

impl opentide_highlight::QueryEngine for Engine {
    fn language(&self) -> opentide_core::LanguageId {
        opentide_core::LanguageId::Lucene
    }

    fn analyze_for(
        &self,
        source: &str,
        setting: &opentide_highlight::Setting<'_>,
    ) -> AnalyzeResult {
        analyze_with(source, Dialect::for_platform(setting.platform))
    }

    fn hover(
        &self,
        source: &str,
        offset: usize,
        setting: &opentide_highlight::Setting<'_>,
    ) -> Option<String> {
        hover_dialect(source, offset, Dialect::for_platform(setting.platform))
    }

    fn completions(
        &self,
        source: &str,
        offset: usize,
        setting: &opentide_highlight::Setting<'_>,
    ) -> Vec<opentide_core::CompletionItem> {
        completions_dialect(source, offset, Dialect::for_platform(setting.platform))
    }
}

pub fn analyze_with(source: &str, dialect: Dialect) -> AnalyzeResult {
    check::analyze_with(source, dialect)
}

/// Whether the grammar reports an error in `source`, and the `Debug` names of
/// the kinds of its tree, nodes and tokens in preorder: what the corpus gate of
/// `opentide-analysis` reads. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_kinds(source: &str) -> (bool, Vec<String>) {
    opentide_parse::debug_kinds::<syntax::Lucene>(&parser::parse(source).1)
}

/// For each syntax error of `source`, the `Debug` names of the nodes it was recorded in: what
/// the corpus gate of `opentide-analysis` reads to check that an invalid fixture fails in
/// the production it names. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_error_kinds(source: &str) -> Vec<Vec<String>> {
    opentide_parse::debug_error_kinds::<syntax::Lucene>(&parser::parse(source).1)
}

/// The `Debug` names of the node kinds the grammar declares, the error node
/// left out: the productions the corpus gate of `opentide-analysis` asks a
/// fixture of. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_node_kinds() -> Vec<String> {
    syntax::node_kinds()
}

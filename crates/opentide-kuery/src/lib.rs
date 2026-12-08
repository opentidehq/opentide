//! I/O-free Kibana Query Language (`kuery`) engine: parse, Kibana's literal
//! rules, Lucene syntax that KQL reads as plain text, highlighting, hover, and
//! completion. `kuery` is Elastic's KQL; Kusto KQL is the `kql` language.
//!
//! The grammar follows Kibana's `kuery/grammar/grammar.peggy` at
//! elastic/kibana@1623175defbc. Two Kibana
//! behaviours sit below the grammar and are checked here: an unquoted literal
//! ends at an unescaped `not` followed by whitespace (before Kibana 9.6:
//! [`Kibana`]), and Lucene operators
//! (`[a TO b]`, `_exists_`, `~`, `^`, `/re/`) are searched as literal text.
//!
//! The parser is pure Rust: a logos lexer and a hand-written recursive-descent
//! grammar (`parser`) over the `opentide-parse` toolkit, into a lossless rowan
//! tree (`syntax`).
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead.

/// `text[start..end]`, a range this crate computes: a token's bounds, or an
/// ASCII byte's, so its ends are char boundaries. A range that is not fails a
/// debug assertion and reads as empty.
pub(crate) fn cut(text: &str, start: usize, end: usize) -> &str {
    let piece = text.get(start..end);
    debug_assert!(piece.is_some(), "{start}..{end} in {} bytes", text.len());
    piece.unwrap_or_default()
}

mod assist;
mod check;
mod ecs;
mod highlight;
mod lexer;
mod parser;
mod scan;
mod syntax;
#[cfg(test)]
mod tests;

/// The tree of `source` and its errors as indented text, for the snapshot
/// tests of the parser (`tests/trees.rs`). Not part of the API.
#[doc(hidden)]
pub fn debug_parse(source: &str) -> String {
    parser::debug(source)
}

pub use assist::{completions, fields, hover};
pub use ecs::ecs_diagnostics;

/// Whether Kibana's KQL grammar accepts `source` as written: no syntax error,
/// without the masking of a trailing `or`, `and` or `not` that [`analyze`]
/// applies. The Lucene engine asks it of a query it rejects (a sign the query
/// was written for `language: kuery`).
#[must_use]
pub fn parses(source: &str) -> bool {
    parser::accepts(source, false)
}

/// The parse [`analyze`] runs, tree included, and its error count: the
/// throughput benchmark's parse (`cargo bench --bench throughput`, ADR 0014).
/// Not API.
#[doc(hidden)]
#[must_use]
pub fn parse_tree(source: &str) -> usize {
    parser::parse(source, true).1.errors.len()
}

pub use opentide_highlight::AnalyzeResult;

/// Parses a Kibana KQL query as Kibana reads it, checks it, and highlights it.
///
/// `lucene_parses` is the Lucene grammar's verdict on a text (pass
/// `opentide_lucene::parses`): a query Kibana rejects and Lucene accepts is one
/// sign that it was written for `language: lucene`. The Lucene engine depends
/// on this one ([`parses`]), so it cannot be called from here.
pub fn analyze(source: &str, lucene_parses: fn(&str) -> bool) -> AnalyzeResult {
    check::analyze(source, lucene_parses, Kibana::Unknown)
}

/// [`analyze`] for a query that runs on `kibana`: the checks that depend on
/// Kibana's release read it (#3124).
pub fn analyze_on(source: &str, lucene_parses: fn(&str) -> bool, kibana: Kibana) -> AnalyzeResult {
    check::analyze(source, lucene_parses, kibana)
}

/// The Kibana a query runs on, as far as a check depends on it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Kibana {
    /// No release known: a check that depends on one holds for the oldest
    /// tracked release.
    #[default]
    Unknown,
    /// A release line, `MAJOR.MINOR`.
    Line(u32, u32),
    /// Elastic Cloud Serverless, later than every release line.
    Serverless,
}

impl Kibana {
    /// The stack a workspace targets, as `opentide_highlight::Setting`'s
    /// `stack` names it and `opentide_esql::StackTarget::parse` reads it:
    /// `serverless` (any case), or `MAJOR.MINOR` in digits. Anything else
    /// (`nine`, `9`, `9.6.1`) and `None` are [`Kibana::Unknown`].
    #[must_use]
    pub fn from_stack(stack: Option<&str>) -> Self {
        let Some(text) = stack.map(str::trim) else {
            return Self::Unknown;
        };
        if text.eq_ignore_ascii_case("serverless") {
            return Self::Serverless;
        }
        let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
        match text.split_once('.') {
            Some((major, minor)) if digits(major) && digits(minor) => {
                match (major.parse(), minor.parse()) {
                    (Ok(major), Ok(minor)) => Self::Line(major, minor),
                    _ => Self::Unknown,
                }
            }
            _ => Self::Unknown,
        }
    }

    /// Whether Kibana reads a `not` inside an unquoted value as text: from
    /// 9.6 (elastic/kibana#297585), and on Serverless. Before, the value
    /// ends at the `not ` and the query fails.
    pub(crate) fn reads_embedded_not(self) -> bool {
        match self {
            Self::Unknown => false,
            Self::Line(major, minor) => (major, minor) >= (9, 6),
            Self::Serverless => true,
        }
    }

    /// Whether Kibana reads a `not` that white space and no clause follow
    /// (`response:200 and not `) as text, the value `not`: from 9.6
    /// (`grammar.peggy`'s `TrailingNot`, on the 9.6 branch and not on 9.5),
    /// and on Serverless; the same releases as [`Kibana::reads_embedded_not`]
    /// (#3253). Before, the query fails there.
    pub(crate) fn reads_trailing_not(self) -> bool {
        self.reads_embedded_not()
    }
}

/// The Kibana KQL [`QueryEngine`](opentide_highlight::QueryEngine) (#1953).
///
/// The engine tells a Lucene query from a Kibana one partly by whether the
/// Lucene grammar accepts it, and Lucene sits above this crate: the registry
/// passes [`Engine::lucene_parses`], as [`analyze`]'s callers do.
#[derive(Debug, Clone, Copy)]
pub struct Engine {
    /// Whether the Lucene grammar accepts a query (`opentide_lucene::parses`).
    pub lucene_parses: fn(&str) -> bool,
}

impl opentide_highlight::QueryEngine for Engine {
    fn language(&self) -> opentide_core::LanguageId {
        opentide_core::LanguageId::Kuery
    }

    fn analyze_for(
        &self,
        source: &str,
        setting: &opentide_highlight::Setting<'_>,
    ) -> AnalyzeResult {
        // Only Kibana reads the stack: OpenSearch Dashboards (or any other
        // platform) runs its own fork of the grammar, checked as the oldest
        // tracked Kibana (#3253).
        let kibana = if matches!(setting.platform, "" | "elastic") {
            Kibana::from_stack(setting.stack)
        } else {
            Kibana::Unknown
        };
        analyze_on(source, self.lucene_parses, kibana)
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
}

/// Whether the grammar reports an error in `source`, and the `Debug` names of
/// the kinds of its tree, nodes and tokens in preorder: what the corpus gate of
/// `opentide-analysis` reads. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_kinds(source: &str) -> (bool, Vec<String>) {
    opentide_parse::debug_kinds::<syntax::Kuery>(&parser::parse(source, false).1)
}

/// For each syntax error of `source`, the `Debug` names of the nodes it was recorded in: what
/// the corpus gate of `opentide-analysis` reads to check that an invalid fixture fails in
/// the production it names. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_error_kinds(source: &str) -> Vec<Vec<String>> {
    opentide_parse::debug_error_kinds::<syntax::Kuery>(&parser::parse(source, false).1)
}

/// The `Debug` names of the node kinds the grammar declares, the error node
/// left out: the productions the corpus gate of `opentide-analysis` asks a
/// fixture of. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_node_kinds() -> Vec<String> {
    syntax::node_kinds()
}

/// The lexemes of `source` as [`parses`] lexes it: each one's kind, by its
/// `Debug` name, and its byte range. What `tests/lexer_corpus.rs` reads. Not
/// part of the API.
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

/// The text of the tree [`parses`] builds of `source`, and the kind of each
/// of its errors: what `tests/parser_corpus.rs` and `tests/parser_depth.rs`
/// read. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_roundtrip(source: &str) -> (String, Vec<opentide_parse::ErrorKind>) {
    let (root, parse) = parser::parse(source, false);
    (
        root.to_string(),
        parse.errors.iter().map(|e| e.kind).collect(),
    )
}

/// The grammar's nesting limit (`(`, `field:(`, `field:{`): deeper is one
/// `TooDeep` error. Not part of the API.
#[doc(hidden)]
pub const DEBUG_MAX_DEPTH: u32 = parser::MAX_DEPTH;

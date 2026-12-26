//! I/O-free engine for Sigma: detection rules, correlation rules and filters (Sigma
//! specification 2.1.0), written as YAML, with a dialect per platform.
//!
//! The parser is pure Rust: a hand-written, context-aware lexer (`lexer`: YAML lexes by
//! indentation) and a hand-written grammar (`parser`) over the `opentide-parse` toolkit, into a
//! lossless rowan tree whose shape `sigma.ungram` states. It reads a YAML subset (documents,
//! comments, block and flow collections, plain, quoted and block scalars, anchors, aliases and
//! tags) and layers the Sigma structure on it by key path: search identifiers, field keys cut
//! into name and modifiers, the condition grammar (`1 of selection*`, `all of them`, `not`,
//! parentheses, Sigma 1's aggregation), correlation conditions and filters.
//!
//! [`analyze`] reports each document's first syntax error, else the checks of sigma-1.0 under
//! the dialect, and the highlight, from one walk of the tree (ADR 0014 §5a); [`hover`] and
//! [`completions`] read the catalogues. [`syntax_diagnostics`] is the parser's one finding,
//! `sigma_parse_error`, for the file's first error.
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead.
//!
//! Verus: out of scope (rule 1): the crate's entry points, glue over the lexer's tiling gate and
//! the wildcard reading, which are proved

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

pub mod assist;
mod attributes;
mod catalog_model;
mod check;
mod condition;
mod errors;
mod expression;
#[cfg(verus_keep_ghost)]
#[doc(hidden)]
pub mod grammar;
mod highlight;
mod lexer;
mod logsource;
mod model;
mod parser;
mod re2;
mod resolve;
pub mod rule;
mod search;
mod syntax;
mod wildcard;

/// The typed AST of `sigma.ungram`, written by `cargo xtask codegen`.
#[path = "generated/ast.rs"]
pub mod ast;
pub mod catalog;

pub use assist::{completions, hover};
pub use check::Finding;
pub use errors::syntax_diagnostics;
pub use opentide_highlight::AnalyzeResult;
pub use opentide_parse::SyntaxError;
pub use syntax::{Lang, SyntaxKind, SyntaxNode, SyntaxToken};

use opentide_core::platform::PlatformId;
use opentide_core::{ByteSpan, Diagnostic, LineIndex};
use opentide_highlight::{HighlightSpec, HighlightToken, tokens_in};
use vstd::prelude::*;

/// The dialect a Sigma file is read under: the same grammar with its own catalogues.
///
/// A dialect never reaches the lexer or the parser (ADR 0015): it picks which log sources,
/// fields and modifiers the checks accept.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub enum Dialect {
    /// The SigmaHQ taxonomy: log sources and fields are open, advice is a hint.
    #[default]
    Standard,
    /// HarfangLab's closed catalogue of products, categories, fields and modifiers.
    HarfangLab,
}

impl Dialect {
    /// The dialect of a platform's Sigma (`"harfanglab"` is HarfangLab's, any other platform
    /// the standard one).
    #[must_use]
    pub fn for_platform(platform: &str) -> Self {
        match PlatformId::parse(platform) {
            Some(PlatformId::Harfanglab) => Self::HarfangLab,
            Some(
                PlatformId::Sentinel
                | PlatformId::MicrosoftDefender
                | PlatformId::Splunk
                | PlatformId::SentinelOne
                | PlatformId::Crowdstrike
                | PlatformId::CarbonBlackCloud
                | PlatformId::Elastic
                | PlatformId::Sysdig
                | PlatformId::Bitdefender
                | PlatformId::Graylog
                | PlatformId::Exabeam
                | PlatformId::GoogleSecops
                | PlatformId::Datadog,
            )
            | None => Self::Standard,
        }
    }
}

/// A parsed Sigma file: its lossless tree and its syntax errors.
#[derive(Debug, Clone)]
pub struct Parsed {
    /// The root, a `SOURCE_FILE`: its text is the source.
    pub root: SyntaxNode,
    /// The syntax errors, in source order.
    pub errors: Vec<SyntaxError>,
}

/// Parses `source`.
#[must_use]
pub fn parse(source: &str) -> Parsed {
    let (root, parse) = parser::parse(source);
    Parsed {
        root,
        errors: parse.errors,
    }
}

/// The Sigma [`QueryEngine`](opentide_highlight::QueryEngine) (#1953): [`analyze`] behind the
/// shared interface. The setting's platform picks the dialect ([`Dialect::for_platform`]); a
/// Sigma file has no profile.
#[derive(Debug, Clone, Copy, Default)]
pub struct Engine;

impl opentide_highlight::QueryEngine for Engine {
    fn language(&self) -> opentide_core::LanguageId {
        opentide_core::LanguageId::Sigma
    }

    fn analyze_for(
        &self,
        source: &str,
        setting: &opentide_highlight::Setting<'_>,
    ) -> AnalyzeResult {
        analyze(source, Dialect::for_platform(setting.platform))
    }

    fn highlight(&self, source: &str) -> Vec<HighlightToken> {
        let Ok(spec) = HighlightSpec::shared() else {
            return Vec::new();
        };
        highlight(spec, source)
    }

    fn hover(
        &self,
        source: &str,
        offset: usize,
        setting: &opentide_highlight::Setting<'_>,
    ) -> Option<String> {
        hover(source, offset, Dialect::for_platform(setting.platform))
    }

    fn completions(
        &self,
        source: &str,
        offset: usize,
        setting: &opentide_highlight::Setting<'_>,
    ) -> Vec<opentide_core::CompletionItem> {
        completions(source, offset, Dialect::for_platform(setting.platform))
    }
}

/// Analyzes a Sigma file under `dialect`.
///
/// Each document that does not parse gets its first syntax error and nothing else: advice on a
/// tree that recovery rebuilt is noise, and pySigma reads nothing past the error either. The
/// documents after it are still checked.
#[must_use]
#[expect(
    clippy::expect_used,
    reason = "loads the HighlightSpec compiled in (highlights/spec.toml): a bad spec fails the tests, never a user's document"
)]
pub fn analyze(source: &str, dialect: Dialect) -> AnalyzeResult {
    let spec = HighlightSpec::shared().expect("highlight spec");
    let (root, parse) = parser::parse(source);
    let lines = LineIndex::new(source);
    let broken = errors::per_document(&root, &parse.errors, source);
    let mut spans: Vec<(ByteSpan, &'static str)> = Vec::new();
    // One walk for the checks and the highlight (ADR 0014 §5a).
    let findings = check::walk(
        &root,
        Some((dialect, &broken.documents)),
        |span, capture| {
            spans.push((span, capture.name()));
        },
    );
    let mut diagnostics: Vec<Diagnostic> = broken
        .errors
        .iter()
        .map(|error| errors::diagnostic(&root, error, source, &lines))
        .collect();
    diagnostics.extend(findings.into_iter().map(|f| {
        let start = f.span.start.min(source.len());
        let end = f.span.end.min(source.len()).max(start);
        let d = Diagnostic::error(f.code, f.message, lines.range(ByteSpan::new(start, end)))
            .with_severity(f.severity);
        match f.suggestion {
            Some(s) => d.with_suggestion(s),
            None => d,
        }
    }));
    diagnostics.sort_by_key(|d| (d.range.start.line, d.range.start.character));
    AnalyzeResult {
        diagnostics,
        tokens: tokens_in(spec, &lines, &spans).unwrap_or_default(),
    }
}

/// The findings of the checks of `source` under `dialect`, without the highlight, the line table
/// or the syntax errors: what the corpus tests count. A document that does not parse has none.
#[must_use]
pub fn findings(source: &str, dialect: Dialect) -> Vec<Finding> {
    let (root, parse) = parser::parse(source);
    let broken = errors::per_document(&root, &parse.errors, source);
    check::walk(&root, Some((dialect, &broken.documents)), |_, _| {})
}

/// The highlight tokens of `source`.
#[must_use]
pub fn highlight(spec: &HighlightSpec, source: &str) -> Vec<HighlightToken> {
    let spans = highlight_captures(source);
    tokens_in(spec, &LineIndex::new(source), &spans).unwrap_or_default()
}

/// The captures of `source`, each its span and the capture's name, in document order: what the
/// keyword test reads. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn highlight_captures(source: &str) -> Vec<(ByteSpan, &'static str)> {
    let (root, _) = parser::parse(source);
    let mut spans: Vec<(ByteSpan, &'static str)> = Vec::new();
    check::walk(&root, None, |span, capture| {
        spans.push((span, capture.name()));
    });
    spans
}

/// Whether `source` parses without an error: the parse alone, with no analysis, for the
/// throughput benchmark (`cargo bench --bench throughput`, ADR 0014). Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn parses(source: &str) -> bool {
    parser::parse(source).1.errors.is_empty()
}

/// Whether the grammar reports an error in `source`, and the `snake_case` names of the kinds of
/// its tree, nodes and tokens in preorder: what the corpus gate of `opentide-analysis` reads.
/// Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_kinds(source: &str) -> (bool, Vec<String>) {
    let (root, parse) = parser::parse(source);
    let kinds = root
        .descendants_with_tokens()
        .map(|e| syntax::snake_case(e.kind()))
        .collect();
    (!parse.errors.is_empty(), kinds)
}

/// For each syntax error of `source`, the `snake_case` names of the nodes it was recorded in,
/// root first: what the corpus gate reads to check that an invalid fixture fails in the
/// production it names. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_error_kinds(source: &str) -> Vec<Vec<String>> {
    let (_, parse) = parser::parse(source);
    parse
        .errors
        .iter()
        .map(|e| {
            e.within
                .iter()
                .map(|&k| syntax::snake_case(SyntaxKind::from_raw(k)))
                .collect()
        })
        .collect()
}

/// The `snake_case` names of the node kinds the grammar declares, the error node left out: the
/// productions the corpus gate asks a fixture of. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_node_kinds() -> Vec<String> {
    syntax::node_kinds()
}

/// The lexings the parser reads of `source`, before its tiling gate: YAML's tokens, and those with
/// the field keys and conditions cut into pieces when there are any. Each its lexemes' kinds and
/// byte ranges: what the lexer corpus test holds to tile, so the gate never replaces one. Not part
/// of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_lexings(source: &str) -> Vec<Vec<(SyntaxKind, std::ops::Range<usize>)>> {
    parser::lexings(source).into_iter().map(ranges).collect()
}

/// The tree of `source` and how many syntax errors it has: what the `.ungram` conformance test
/// reads. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_syntax(source: &str) -> (SyntaxNode, usize) {
    let (root, parse) = parser::parse(source);
    (root, parse.errors.len())
}

/// The toolkit's kinds for the language: what `opentide_parse::conformance::check` takes. Not
/// part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_grammar() -> opentide_parse::Grammar {
    parser::GRAMMAR
}

/// The text of the tree of `source` and how many syntax errors it has: a lossless tree's text
/// is the source. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_roundtrip(source: &str) -> (String, usize) {
    let (root, parse) = parser::parse(source);
    (root.to_string(), parse.errors.len())
}

/// The lexemes of the first lexing of `source` (YAML's tokens, before a field key or a
/// condition is cut into pieces), each its kind and byte range: what the lexer corpus test
/// reads. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_lex(source: &str) -> Vec<(SyntaxKind, std::ops::Range<usize>)> {
    ranges(lexer::lex(source))
}

/// Each lexeme's kind and byte range.
fn ranges(lexemes: Vec<opentide_parse::Lexeme>) -> Vec<(SyntaxKind, std::ops::Range<usize>)> {
    lexemes
        .into_iter()
        .map(|l| (SyntaxKind::from_raw(l.kind), l.range.into()))
        .collect()
}

/// The syntax errors of `source`: what the parser corpus test reads to tell the grammar's
/// errors from a toolkit guard's. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_errors(source: &str) -> Vec<SyntaxError> {
    parser::parse(source).1.errors
}

/// What the `re` modifier's check says of a regular expression: `None` when RE2 takes it, else
/// the error. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_regex(pattern: &str) -> Option<String> {
    search::regex_error(pattern)
}

/// The tree of `source` and its errors, as text, for snapshots. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_tree(source: &str) -> String {
    let (root, parse) = parser::parse(source);
    let mut out = opentide_parse::debug_tree(&root, |k: SyntaxKind| format!("{k:?}"));
    out.push_str(&opentide_parse::debug_errors(&parse.errors, |k| {
        format!("{:?}", SyntaxKind::from_raw(k))
    }));
    out
}

#[cfg(test)]
mod tests;

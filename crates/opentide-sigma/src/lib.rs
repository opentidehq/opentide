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
//! This is the parser layer. The checks, the catalogues, the highlight and the assists come
//! with the rest of the engine; [`syntax_diagnostics`] reports the one finding the parser
//! makes, `sigma_parse_error`.
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead.

mod catalog_model;
mod errors;
mod lexer;
mod parser;
mod resolve;
mod syntax;

/// The typed AST of `sigma.ungram`, written by `cargo xtask codegen`.
#[path = "generated/ast.rs"]
pub mod ast;
pub mod catalog;

pub use errors::syntax_diagnostics;
pub use opentide_parse::SyntaxError;
pub use syntax::{Lang, SyntaxKind, SyntaxNode, SyntaxToken};

/// The dialect a Sigma file is read under: the same grammar with its own catalogues.
///
/// A dialect never reaches the lexer or the parser (ADR 0015): it picks which log sources,
/// fields and modifiers the checks accept.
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
        match platform {
            "harfanglab" => Self::HarfangLab,
            _ => Self::Standard,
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
    lexer::lex(source)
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

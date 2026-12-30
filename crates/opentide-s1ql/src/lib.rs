//! I/O-free engine for S1QL 2.0, SentinelOne's query language: the bodies of STAR custom rules
//! (`configurations.sentinel_one.condition`) and `.s1ql` files (profile `rule`), and hunts
//! (`response.procedure.searches[]` with `system: sentinel_one`), which are `PowerQuery` pipelines
//! (profile `search`).
//!
//! The contract is `specs/languages/s1ql-1.0.md` of opentidehq/specifications. SentinelOne
//! publishes no grammar; the language is written from its references and held to the
//! behaviours they measured.
//!
//! The parser is pure Rust: a logos lexer (`lexer`) and a hand-written grammar (`parser`) over
//! the `opentide-parse` toolkit, into a lossless rowan tree whose shape `s1ql.ungram` states.
//! [`analyze`] reports the first syntax error, else the checks of the spec's profile, and the
//! highlight, from one walk of the tree. See `docs/engine/LANGUAGE.md`.
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead.
//!
//! Verus: out of scope (rule 1): the crate's entry points, glue over the proved lexer

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

pub mod assist;
pub mod catalog;
mod catalog_model;
mod check;
mod distance;
#[cfg(verus_keep_ghost)]
#[doc(hidden)]
pub mod grammar;
mod highlight;
pub mod hunt;
mod lexer;
mod parser;
pub mod reading;
mod syntax;
mod unreadable;

/// The typed AST of `s1ql.ungram`, written by `cargo xtask codegen`.
#[path = "generated/ast.rs"]
pub mod ast;

pub use assist::{completions, hover, signature_help};
pub use check::Finding;
pub use syntax::{Lang, SyntaxKind, SyntaxNode, SyntaxToken};

use opentide_core::{ByteSpan, Diagnostic, LineIndex, Severity, codes};
use opentide_highlight::{HighlightSpec, HighlightToken, tokens_in};
use opentide_parse::{ErrorKind, SyntaxError};

/// Where the text is injected: the profile it is read in, and which of the two bodies of a rule it
/// is, because two checks apply only to a correlation sub-query.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Context {
    /// The text is a correlation sub-query of a Tide rule
    /// (`condition.correlation.sub_queries[].query`): the length cap and the leading-`!` advice
    /// apply (`s1ql_subquery_too_long`, `s1ql_subquery_leading_not`).
    pub sub_query: bool,
    /// The text is a hunt: a pipeline (profile `search`). Else it is a rule body (`rule`).
    pub search: bool,
}

impl Context {
    /// A single-event body, or a `.s1ql` file.
    pub const RULE: Context = Context {
        sub_query: false,
        search: false,
    };
    /// A correlation sub-query of a Tide rule.
    pub const SUB_QUERY: Context = Context {
        sub_query: true,
        search: false,
    };
    /// A hunt of a Tide object (`response.procedure.searches[]`).
    pub const SEARCH: Context = Context {
        sub_query: false,
        search: true,
    };

    /// The context of a body in the profile of `setting`: a hunt, or a rule body.
    fn of(setting: &opentide_highlight::Setting<'_>) -> Self {
        match setting.profile {
            opentide_highlight::Profile::Search => Self::SEARCH,
            opentide_highlight::Profile::Rule | opentide_highlight::Profile::File => Self::RULE,
        }
    }
}

pub use opentide_highlight::AnalyzeResult;

/// Analyzes a rule body on its own (a `.s1ql` file, a single-event body).
#[must_use]
pub fn analyze(source: &str) -> AnalyzeResult {
    analyze_with(source, &Context::RULE)
}

/// The S1QL [`QueryEngine`](opentide_highlight::QueryEngine): [`analyze`] behind the shared
/// interface. A setting's search profile is a hunt; every other one is checked as a rule body.
#[derive(Debug, Clone, Copy, Default)]
pub struct Engine;

impl opentide_highlight::QueryEngine for Engine {
    fn language(&self) -> opentide_core::LanguageId {
        opentide_core::LanguageId::S1ql
    }

    fn analyze_for(
        &self,
        source: &str,
        setting: &opentide_highlight::Setting<'_>,
    ) -> AnalyzeResult {
        analyze_with(source, &Context::of(setting))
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
        assist::hover_with(source, offset, &Context::of(setting))
    }

    fn completions(
        &self,
        source: &str,
        offset: usize,
        setting: &opentide_highlight::Setting<'_>,
    ) -> Vec<opentide_core::CompletionItem> {
        assist::completions_with(source, offset, &Context::of(setting))
    }

    fn signature_help(
        &self,
        source: &str,
        offset: usize,
        setting: &opentide_highlight::Setting<'_>,
    ) -> Option<opentide_core::SignatureHelp> {
        assist::signature_help_with(source, offset, &Context::of(setting))
    }
}

/// Analyzes a query where `ctx` says it runs.
///
/// A query that does not parse gets its first syntax error and nothing else (a lone `|` is
/// `s1ql_pipe_in_rule` in a rule body): advice on a tree that recovery rebuilt is noise, and SentinelOne
/// reads nothing past the error either.
#[must_use]
#[expect(
    clippy::expect_used,
    reason = "loads the HighlightSpec compiled in (highlights/spec.toml): a bad spec fails the tests, never a user's document"
)]
pub fn analyze_with(source: &str, ctx: &Context) -> AnalyzeResult {
    let spec = HighlightSpec::shared().expect("highlight spec");
    let (root, parse) = parser::parse_as(source, ctx.search);
    let lines = LineIndex::new(source);
    let mut spans: Vec<(ByteSpan, &'static str)> = Vec::new();
    // One walk for the checks and the highlight (ADR 0014 §5a).
    let findings = check::walk(&root, source, *ctx, |span, capture| {
        spans.push((span, capture.name()));
    });
    let diagnostics = match first_error(&root, &parse.errors, source, ctx.search) {
        Some((code, message, span)) => {
            vec![Diagnostic::error(code, message, lines.range(span))]
        }
        None => findings
            .into_iter()
            .map(|f| {
                let start = f.span.start.min(source.len());
                let end = f.span.end.min(source.len()).max(start);
                let diagnostic =
                    Diagnostic::error(f.code, f.message, lines.range(ByteSpan::new(start, end)))
                        .with_severity(f.severity);
                match f.suggestion {
                    Some(suggestion) => diagnostic.with_suggestion(suggestion),
                    None => diagnostic,
                }
            })
            .collect(),
    };
    AnalyzeResult {
        diagnostics,
        tokens: tokens_in(spec, &lines, &spans).unwrap_or_default(),
    }
}

/// The findings of the checks of `source` where `ctx` says it runs, without the highlight or the
/// line table. A query that does not parse has its one syntax finding.
#[must_use]
pub fn findings(source: &str, ctx: &Context) -> Vec<Finding> {
    let (root, parse) = parser::parse_as(source, ctx.search);
    if let Some((code, message, span)) = first_error(&root, &parse.errors, source, ctx.search) {
        return vec![Finding {
            code,
            severity: Severity::Error,
            message,
            span,
            suggestion: None,
        }];
    }
    check::walk(&root, source, *ctx, |_, _| {})
}

/// The tree of `source`, a rule body, or a hunt where `search` is set, and, for a text that does
/// not parse, the code, message and span of its one syntax diagnostic. What reads the typed tree
/// of [`ast`] outside this crate starts here.
#[must_use]
pub fn tree(source: &str, search: bool) -> (SyntaxNode, Option<(&'static str, String, ByteSpan)>) {
    let (root, parse) = parser::parse_as(source, search);
    let error = first_error(&root, &parse.errors, source, search);
    (root, error)
}

/// The highlight tokens of `source`, a rule body.
#[must_use]
pub fn highlight(spec: &HighlightSpec, source: &str) -> Vec<HighlightToken> {
    let (root, _) = parser::parse(source);
    let mut spans: Vec<(ByteSpan, &'static str)> = Vec::new();
    check::walk(&root, source, Context::RULE, |span, capture| {
        spans.push((span, capture.name()));
    });
    tokens_in(spec, &LineIndex::new(source), &spans).unwrap_or_default()
}

/// The code, message and span of the diagnostic a query that does not parse gets: the first
/// syntax error is `s1ql_parse_error`, unless a `|` stands at or before it (a pipe counts as a
/// syntax error at its own offset), which is `s1ql_pipe_in_rule`, reported at the first pipe. A
/// hunt (`search`) has its pipes. `None` when the query parses.
fn first_error(
    root: &SyntaxNode,
    errors: &[SyntaxError],
    source: &str,
    search: bool,
) -> Option<(&'static str, String, ByteSpan)> {
    let error = errors.first()?;
    let (code, message, span) = parse_error(root, error, source);
    if !search && let Some(pipe) = check::first_pipe(root).filter(|pipe| pipe.start <= span.start) {
        return Some((
            codes::S1QL_PIPE_IN_RULE,
            "a rule body is one filter expression: SentinelOne refuses a `|` and the stages after it \
             (`Don't understand [|]`)"
                .to_owned(),
            pipe,
        ));
    }
    Some((code, message, span))
}

/// The longest stretch of the query a syntax error's message quotes, in characters.
const QUOTE_MAX: usize = 40;

/// `text` cut to [`QUOTE_MAX`] characters, with an ellipsis where it was cut.
fn quote(text: &str) -> String {
    match text.char_indices().nth(QUOTE_MAX) {
        Some((end, _)) => format!("{}…", text.get(..end).unwrap_or(text)),
        None => text.to_owned(),
    }
}

/// The code, message and span of a syntax error.
fn parse_error(
    root: &SyntaxNode,
    error: &SyntaxError,
    source: &str,
) -> (&'static str, String, ByteSpan) {
    let at = usize::from(error.anchor(source.len()));
    // The token where the parser stopped, if it is not the end.
    let next = token_right_of(root, error.gap.end())
        .filter(|t| t.text_range().start() == error.gap.end() && !t.text_range().is_empty());
    let span = next
        .as_ref()
        .map_or(ByteSpan::new(at, at), |t| check::span(t.text_range()));
    let message = match error.message.as_str() {
        // Why the token cannot be read is asked here, for the one error reported: the answer may
        // scan the rest of the text.
        parser::UNREADABLE => parser::unreadable(unreadable::reason(source, span.start)),
        message => message,
    };
    let here = source.get(span.start..span.end).unwrap_or("");
    let text = if message == parser::UNEXPECTED {
        if here.is_empty() {
            "S1QL syntax error at the end of the query".to_owned()
        } else {
            format!("S1QL syntax error near `{}`", quote(here))
        }
    } else if matches!(error.kind, ErrorKind::Syntax) && !here.is_empty() {
        format!("S1QL syntax error near `{}`: {message}", quote(here))
    } else {
        format!("S1QL syntax error: {message}")
    };
    (codes::S1QL_PARSE_ERROR, text, span)
}

/// `root.token_at_offset(offset).right_biased()` without the recursion: rowan's
/// `token_at_offset` descends once per tree level, and a query nested to the grammar's limit
/// is a tree thousands of levels deep. A scan of the tokens in order, on rowan's iterative
/// preorder.
fn token_right_of(root: &SyntaxNode, offset: rowan::TextSize) -> Option<SyntaxToken> {
    let mut found = None;
    for token in root
        .descendants_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
    {
        let range = token.text_range();
        if range.start() > offset {
            break;
        }
        // Up to two tokens hold the offset (one ends there, one starts there): the later one.
        if range.end() >= offset {
            found = Some(token);
        }
    }
    found
}

/// Whether `source` parses without an error: the parse alone, with no analysis, for the
/// throughput benchmark (ADR 0014). Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn parses(source: &str) -> bool {
    parser::parse(source).1.errors.is_empty()
}

/// [`parses`] of a hunt. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn parses_search(source: &str) -> bool {
    parser::parse_as(source, true).1.errors.is_empty()
}

/// Whether the grammar reports an error in `source`, and the `snake_case` names of the kinds of
/// its tree, nodes and tokens in preorder: what the corpus gate of `opentide-analysis` reads.
/// Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_kinds(source: &str) -> (bool, Vec<String>) {
    debug_kinds_as(source, false)
}

/// [`debug_kinds`] of a rule body, or of a hunt when `search` is set. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_kinds_as(source: &str, search: bool) -> (bool, Vec<String>) {
    let (root, parse) = parser::parse_as(source, search);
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
    debug_error_kinds_as(source, false)
}

/// [`debug_error_kinds`] of a rule body, or of a hunt when `search` is set. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_error_kinds_as(source: &str, search: bool) -> Vec<Vec<String>> {
    let (_, parse) = parser::parse_as(source, search);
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

/// [`debug_node_kinds`] of the nodes only a hunt has. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_search_node_kinds() -> Vec<String> {
    syntax::search_node_kinds()
}

/// The tree of `source` and how many syntax errors it has: what the `.ungram` conformance test
/// reads. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_syntax(source: &str) -> (SyntaxNode, usize) {
    debug_syntax_as(source, false)
}

/// [`debug_syntax`] of a rule body, or of a hunt when `search` is set. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_syntax_as(source: &str, search: bool) -> (SyntaxNode, usize) {
    let (root, parse) = parser::parse_as(source, search);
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
    debug_roundtrip_as(source, false)
}

/// [`debug_roundtrip`] of a rule body, or of a hunt when `search` is set. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_roundtrip_as(source: &str, search: bool) -> (String, usize) {
    let (root, parse) = parser::parse_as(source, search);
    (root.to_string(), parse.errors.len())
}

/// The lexemes of `source`, each its kind and byte range: what the lexer corpus test reads. Not
/// part of the API.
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
    debug_errors_as(source, false)
}

/// [`debug_errors`] of a rule body, or of a hunt when `search` is set. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_errors_as(source: &str, search: bool) -> Vec<SyntaxError> {
    parser::parse_as(source, search).1.errors
}

/// The tree of `source` and its errors, as text, for snapshots. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_tree(source: &str) -> String {
    debug_tree_as(source, false)
}

/// [`debug_tree`] of a rule body, or of a hunt when `search` is set. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_tree_as(source: &str, search: bool) -> String {
    let (root, parse) = parser::parse_as(source, search);
    let mut out = opentide_parse::debug_tree(&root, |k: SyntaxKind| format!("{k:?}"));
    out.push_str(&opentide_parse::debug_errors(&parse.errors, |k| {
        format!("{:?}", SyntaxKind::from_raw(k))
    }));
    out
}

#[cfg(test)]
mod tests;

//! I/O-free engine for LEQL, Rapid7's Log Entry Query Language: the queries of Rapid7 SIEM's
//! custom detection rules (`configurations.rapid7.query`), `.leql` searches and exceptions.
//!
//! The contract is `specs/languages/leql-1.0.md` of opentidehq/specifications. The grammar
//! follows Rapid7's published LEQL reference; no query has been compared with Rapid7's parser,
//! and nothing here calls Rapid7.
//!
//! The parser is pure Rust: a lexer by hand (`lexer`, a value reads by context) and a grammar
//! (`parser`) over the `opentide-parse` toolkit, into a lossless rowan tree whose shape
//! `leql.ungram` states. [`analyze`] reports the first syntax error, else the checks of the
//! profile, and the highlight, from one walk of the tree.
//!
//! The event types, keys and values are checked against a catalogue the user syncs from
//! Rapid7's JSON Schemas ([`mod@sync`], [`catalog`]). Without one the checks do not run, and
//! `leql_catalogue_not_synced` says so.
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead.
//!
//! Verus: out of scope (rule 1): the crate's entry points. The proofs are in `quoted`,
//! `number`, `closed`, `same` and `tiling`

// The loop contracts of the Verus proofs, on in a Verus run alone.
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod assist;
pub mod catalog;
mod catalog_model;
mod check;
mod closed;
mod highlight;
mod lexer;
mod number;
mod parser;
mod quoted;
mod same;
pub mod sync;
mod syntax;
mod tiling;

/// The typed AST of `leql.ungram`, written by `cargo xtask codegen`.
#[path = "generated/ast.rs"]
pub mod ast;

pub use assist::{completions, hover};
pub use number::{MAX_INTERVALS, Timeslice, cidr, integer, timeslice};
/// What every node of [`ast`] can do, such as give its place in the text.
pub use opentide_parse::ast::AstNode;
pub use quoted::write_value;
pub use syntax::{Lang, SyntaxKind, SyntaxNode, SyntaxToken};

use catalog::Catalog;
use opentide_core::{ByteSpan, Diagnostic, LineIndex, Severity, codes};
use opentide_highlight::{HighlightSpec, HighlightToken, tokens_in};
use opentide_parse::SyntaxError;

/// Which of LEQL's three profiles a query is read in.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum Profile {
    /// A detection rule's query: `from(event_type = …)` and one `where(…)`.
    Rule,
    /// A `.leql` file, a hunt, `opentide query`: every clause, no `from`.
    #[default]
    Search,
    /// An exclusion's filter or a Rapid7 LEQL exception: one `where(…)`.
    Exception,
}

/// Where the query runs.
#[derive(Debug, Clone, Copy, Default)]
pub struct Context<'a> {
    /// The profile its checks run under.
    pub profile: Profile,
    /// The synced catalogue; `None` and the catalogue checks say they did not run.
    pub catalog: Option<&'a Catalog>,
    /// The event types of a search's log sets, or an exception's event type. A search with
    /// none is read against all of them.
    pub event_types: &'a [&'a str],
}

/// One finding of a check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    /// Its `leql_*` code.
    pub code: &'static str,
    /// Its severity.
    pub severity: Severity,
    /// What it says.
    pub message: String,
    /// Where it is, in bytes.
    pub span: ByteSpan,
    /// The text that replaces the span to fix it, when the check knows it.
    pub suggestion: Option<String>,
}

pub use opentide_highlight::AnalyzeResult;

/// Analyzes a query on its own (a `.leql` file): the `search` profile, against the installed
/// catalogue.
#[must_use]
pub fn analyze(source: &str) -> AnalyzeResult {
    let installed = catalog::installed();
    analyze_with(
        source,
        &Context {
            catalog: installed.as_deref(),
            ..Context::default()
        },
    )
}

/// The LEQL [`QueryEngine`](opentide_highlight::QueryEngine), against the catalogue
/// [`catalog::install`] was given.
#[derive(Debug, Clone, Copy, Default)]
pub struct Engine;

fn profile_of(setting: &opentide_highlight::Setting<'_>) -> Profile {
    if setting.profile == opentide_highlight::Profile::Rule {
        Profile::Rule
    } else {
        Profile::Search
    }
}

impl opentide_highlight::QueryEngine for Engine {
    fn language(&self) -> opentide_core::LanguageId {
        opentide_core::LanguageId::Leql
    }

    fn analyze_for(
        &self,
        source: &str,
        setting: &opentide_highlight::Setting<'_>,
    ) -> AnalyzeResult {
        let installed = catalog::installed();
        analyze_with(
            source,
            &Context {
                profile: profile_of(setting),
                catalog: installed.as_deref(),
                event_types: &[],
            },
        )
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
        _setting: &opentide_highlight::Setting<'_>,
    ) -> Option<String> {
        hover(source, offset, catalog::installed().as_deref())
    }

    fn completions(
        &self,
        source: &str,
        offset: usize,
        _setting: &opentide_highlight::Setting<'_>,
    ) -> Vec<opentide_core::CompletionItem> {
        completions(source, offset, catalog::installed().as_deref())
    }
}

/// Analyzes a query where `ctx` says it runs.
///
/// A query that does not parse gets its first syntax error and nothing else: advice on a tree
/// that recovery rebuilt is noise.
#[must_use]
#[expect(
    clippy::expect_used,
    reason = "loads the HighlightSpec compiled in (highlights/spec.toml): a bad spec fails the tests, never a user's document"
)]
pub fn analyze_with(source: &str, ctx: &Context<'_>) -> AnalyzeResult {
    let spec = HighlightSpec::shared().expect("highlight spec");
    let (root, parse) = parser::parse(source);
    let lines = LineIndex::new(source);
    let mut spans: Vec<(ByteSpan, &'static str)> = Vec::new();
    // One walk for the checks and the highlight (ADR 0014 §5a).
    let findings = check::walk(&root, ctx, |span, capture| {
        spans.push((span, capture.name()));
    });
    let findings = match parse.errors.first() {
        Some(error) => vec![parse_error(error, source)],
        None => findings,
    };
    let diagnostics = findings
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
        .collect();
    AnalyzeResult {
        diagnostics,
        tokens: tokens_in(spec, &lines, &spans).unwrap_or_default(),
    }
}

/// The findings of the checks of `source` under `ctx`, without the highlight or the line
/// table. A query that does not parse has its one syntax finding.
#[must_use]
pub fn findings(source: &str, ctx: &Context<'_>) -> Vec<Finding> {
    let (root, parse) = parser::parse(source);
    if let Some(error) = parse.errors.first() {
        return vec![parse_error(error, source)];
    }
    check::walk(&root, ctx, |_, _| {})
}

/// `leql_unknown_key` for each of `keys`, which stand beside the query (a threshold's
/// `group_by` and `count_by`): read against the event type of `source` as its own keys are.
/// Each finding comes with the place of its key in `keys`, and has no span. Nothing where the
/// query does not parse or its event type has no catalogue.
#[must_use]
pub fn unknown_keys(source: &str, keys: &[&str], ctx: &Context<'_>) -> Vec<(usize, Finding)> {
    let (root, parse) = parser::parse(source);
    if !parse.errors.is_empty() {
        return Vec::new();
    }
    check::other_keys(&root, ctx, keys)
}

/// The highlight tokens of `source`.
#[must_use]
pub fn highlight(spec: &HighlightSpec, source: &str) -> Vec<HighlightToken> {
    let (root, _) = parser::parse(source);
    let mut spans: Vec<(ByteSpan, &'static str)> = Vec::new();
    check::walk(&root, &Context::default(), |span, capture| {
        spans.push((span, capture.name()));
    });
    tokens_in(spec, &LineIndex::new(source), &spans).unwrap_or_default()
}

/// Whether `a` and `b` are the same query, as deploy compares the query Rapid7 answers with the
/// compiled one: the same LEQL tokens, white space between them and quotes around the event
/// type of `from` aside. The words of the language (`where`, `AND`, `IN`, function names) are
/// compared without their ASCII case, as LEQL reads them; keys, values and strings are exact.
/// A query that does not parse is compared as text.
#[must_use]
pub fn same_query(a: &str, b: &str) -> bool {
    same::equal(&reading(a), &reading(b))
}

/// A detection rule's query as Log Search takes it: the event type of its `from` clause,
/// unquoted, and the clauses after that one. `None` when the query does not parse or has no
/// `from` clause.
#[must_use]
pub fn from_parts(source: &str) -> Option<(&str, &str)> {
    let (root, parse) = parser::parse(source);
    if !parse.errors.is_empty() {
        return None;
    }
    let from = root.children().find_map(ast::FromClause::cast)?;
    let value = from.event_type().and_then(|l| l.text())?.text_range();
    let written = source.get(usize::from(value.start())..usize::from(value.end()))?;
    let rest = source.get(usize::from(from.syntax().text_range().end())..)?;
    Some((quoted::body(written).unwrap_or(written), rest.trim()))
}

/// What `source` is compared as.
fn reading(source: &str) -> same::Reading<'_> {
    let (root, parse) = parser::parse(source);
    if !parse.errors.is_empty() {
        return same::Reading::Text(source);
    }
    let from_value = root
        .children()
        .find_map(ast::FromClause::cast)
        .and_then(|f| f.event_type())
        .and_then(|l| l.text())
        .map(|t| t.text_range());
    let tokens = root
        .descendants_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
        .filter(|t| t.kind() != SyntaxKind::WHITESPACE)
        .filter_map(|t| {
            let range = t.text_range();
            let text = source.get(usize::from(range.start())..usize::from(range.end()))?;
            Some(same::Token {
                text,
                from_value: Some(range) == from_value,
                word: (SyntaxKind::FROM_KW..=SyntaxKind::ISTARTS_WITH_ANY_KW).contains(&t.kind()),
            })
        })
        .collect();
    same::Reading::Tokens(tokens)
}

/// The first syntax error as a `leql_parse_error`.
fn parse_error(error: &SyntaxError, source: &str) -> Finding {
    let at = usize::from(error.anchor(source.len()));
    let start = usize::from(error.gap.end()).min(source.len());
    // The text where the parser stopped, up to the next space.
    let here = source
        .get(start..)
        .unwrap_or("")
        .split(char::is_whitespace)
        .next()
        .unwrap_or("");
    let here: String = here.chars().take(40).collect();
    let (span, message) = if here.is_empty() {
        (
            ByteSpan::new(at, at),
            format!("LEQL syntax error: {}", error.message),
        )
    } else {
        (
            ByteSpan::new(start, start + here.len()),
            format!("LEQL syntax error near `{here}`: {}", error.message),
        )
    };
    Finding {
        code: codes::LEQL_PARSE_ERROR,
        severity: Severity::Error,
        message,
        span,
        suggestion: None,
    }
}

/// Whether `source` parses without an error: the parse alone. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn parses(source: &str) -> bool {
    parser::parse(source).1.errors.is_empty()
}

/// Whether the grammar reports an error in `source`, and the `snake_case` names of the kinds of
/// its tree in preorder: what the corpus reads. Not part of the API.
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

/// The `snake_case` names of the node kinds the grammar declares. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_node_kinds() -> Vec<String> {
    syntax::node_kinds()
}

/// For each syntax error of `source`, the names of the nodes it was recorded in, root first.
/// Not part of the API.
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

/// The tree of `source` and how many syntax errors it has. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_syntax(source: &str) -> (SyntaxNode, usize) {
    let (root, parse) = parser::parse(source);
    (root, parse.errors.len())
}

/// The toolkit's kinds for the language. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_grammar() -> opentide_parse::Grammar {
    parser::GRAMMAR
}

/// The lexemes of `source`, each its kind and byte range. Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_lex(source: &str) -> Vec<(SyntaxKind, std::ops::Range<usize>)> {
    lexer::lex(source)
        .into_iter()
        .map(|l| (SyntaxKind::from_raw(l.kind), l.range.into()))
        .collect()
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

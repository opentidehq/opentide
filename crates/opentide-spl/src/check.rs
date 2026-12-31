//! The analysis on the pure-Rust tree: syntax errors, unknown commands, the
//! stage checks of `stages.rs` and `rejects.rs`, and highlighting. The text
//! checks (`perf`, `search_operators`, `parens`, `cim`, `declared`) read the
//! source and are shared with the tree-sitter path.
//!
//! On broken input it is never noisier than before: one diagnostic per error
//! region, at most [`MAX_PARSE_ERRORS`], and no hint after the first syntax
//! error (recovery leaves fragments a hint would misread).
//!
//! A check reads a node's children through the typed AST of `spl.ungram`
//! ([`crate::ast`]). What stays on the rowan tree is what the typed AST does
//! not model: the error regions, unclosed brackets and broken pipelines
//! (`ERROR` nodes are outside the grammar), the trailing `|` (the order of a
//! pipeline's `|` tokens and stages), and the highlight's reads of a token's
//! ancestors.

use crate::highlight::{capture, looks_like_macro};
use crate::parser::{folded, parse};
use crate::syntax::SyntaxKind as K;
use crate::syntax::{Lang, SyntaxNode, SyntaxToken};
use crate::{AnalyzeResult, Catalog, ast};
use opentide_core::{ByteSpan, Diagnostic, LineIndex, Range, codes};
use opentide_highlight::{HighlightSpec, tokens_in};
use opentide_parse::SyntaxError;
use opentide_parse::ast::AstNode;
use rowan::{NodeOrToken, TextRange, TextSize};

/// A badly broken query reports this many error regions, not one per token.
const MAX_PARSE_ERRORS: usize = 5;

/// Longest token text quoted in a message.
const MAX_QUOTED: usize = 32;

/// A command word followed by at most this many search terms is not
/// reported: a short search may really look for the word (`delete user`).
const MAX_TERMS_AFTER_A_WORD: usize = 1;

const LOOSE_OPERATORS: [K; 5] = [K::EQ2, K::LT_GT, K::EQ_GT, K::EQ_LT, K::BANG_TILDE];

fn span(range: TextRange) -> ByteSpan {
    ByteSpan::new(usize::from(range.start()), usize::from(range.end()))
}

/// A node's span, never empty so editors can show it.
pub(crate) fn shown(range: TextRange) -> ByteSpan {
    let start = usize::from(range.start());
    ByteSpan::new(start, usize::from(range.end()).max(start + 1))
}

/// Analyzes `source` on the pure-Rust tree.
#[expect(
    clippy::expect_used,
    reason = "loads the HighlightSpec compiled in (highlights/spec.toml): a bad spec fails the tests, never a user's document"
)]
// unproved(pending #5394)
pub fn analyze(source: &str) -> AnalyzeResult {
    let catalog = Catalog::cached();
    let spec = HighlightSpec::shared().expect("spec");
    let lines = LineIndex::new(source);
    // The pipelines, scanned once for the walks of the checks below.
    let _plan = crate::scan::plan_scope(source);
    let (root, parsed) = parse(source);
    let mut diagnostics = Vec::new();
    let index = TreeIndex::new(&root);
    parse_errors(&root, &index, &parsed.errors, &lines, &mut diagnostics);
    let broken = broken_regions(&root, &index, &parsed.errors);
    unknown_commands(&index, catalog, &lines, &mut diagnostics);
    crate::perf::collect(source, catalog, &lines, &mut diagnostics);
    crate::search_operators::collect(source, catalog, &lines, &mut diagnostics);
    crate::parens::refine(source, &lines, &mut diagnostics);
    stages(
        &root,
        &index,
        source,
        &parsed.errors,
        catalog,
        &lines,
        &mut diagnostics,
    );
    rejects(&index, parsed.errors.is_empty(), &lines, &mut diagnostics);
    crate::arguments::collect(&index.nodes, &broken, &lines, &mut diagnostics);
    let mut operands = crate::operands::Operands::new(source);
    crate::types::collect(&index.nodes, &lines, &mut operands, &mut diagnostics);
    operands.report(&lines, &mut diagnostics);
    crate::cim::collect(source, catalog, &lines, &mut diagnostics);
    crate::declared::collect(source, catalog, &lines, &mut diagnostics);
    // No hint in a broken stage at or after its syntax error, nor over it:
    // recovery leaves fragments there. Splunk splits stages at `|` whatever
    // the parentheses, so the stages after a broken one are read as written.
    let key = |p: opentide_core::Position| (p.line, p.character);
    // The regions, sorted and merged where they overlap, so that each
    // diagnostic is checked against one of them, not all.
    let mut regions: Vec<_> = broken
        .into_iter()
        .map(|(from, to)| (key(lines.position(from)), key(lines.position(to))))
        .collect();
    regions.sort_unstable();
    let mut merged: Vec<(_, _)> = Vec::with_capacity(regions.len());
    for (from, to) in regions {
        match merged.last_mut() {
            Some((_, last_to)) if from <= *last_to => *last_to = (*last_to).max(to),
            _ => merged.push((from, to)),
        }
    }
    diagnostics.retain(|d| {
        let (start, end) = (key(d.range.start), key(d.range.end));
        // The last region that starts before the diagnostic ends.
        let before = merged.partition_point(|&(from, _)| from < end);
        d.code == codes::SPL_PARSE_ERROR
            || before
                .checked_sub(1)
                .and_then(|i| merged.get(i))
                .is_none_or(|&(_, to)| start > to)
    });
    let tokens = highlight(&index, &lines, spec, catalog).unwrap_or_default();
    AnalyzeResult {
        diagnostics,
        tokens,
    }
}

// ---------------------------------------------------------------- errors

/// The significant tokens and the error nodes of a tree, in source order,
/// read once: each syntax error looks them up by offset, and a broken query
/// can have one error per stage, so a walk of the tree per error is
/// quadratic.
struct TreeIndex {
    tokens: Vec<SyntaxToken>,
    errors: Vec<SyntaxNode>,
    /// Every node, in preorder (the root first).
    nodes: Vec<SyntaxNode>,
    /// Every token, trivia included, in order.
    all_tokens: Vec<SyntaxToken>,
}

#[cfg(test)]
thread_local! {
    /// The elements the analysis's walks visited on this thread: [`visits`].
    static VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts one element a walk over the tree visited, in tests (ADR 0014 §7).
#[inline]
fn count_visit() {
    #[cfg(test)]
    VISITS.set(VISITS.get() + 1);
}

/// How many elements the analysis's walks over the tree visited on this thread.
#[cfg(test)]
pub(crate) fn visits() -> usize {
    VISITS.get()
}

#[cfg(test)]
thread_local! {
    /// The nodes and gaps the broken-pipeline question examined on this
    /// thread: [`probes`].
    static PROBES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts one node or gap examined to answer "has this query or subsearch an
/// error", in tests: the work of [`has_error`] and [`BrokenOwners`].
#[inline]
fn count_probe() {
    #[cfg(test)]
    PROBES.set(PROBES.get() + 1);
}

/// How many nodes and gaps the broken-pipeline question examined on this thread.
#[cfg(test)]
pub(crate) fn probes() -> usize {
    PROBES.get()
}

impl TreeIndex {
    /// One walk over every element of the tree (ADR 0014 §5a): the checks
    /// and the highlight below read its lists, in preorder, and walk no more.
    fn new(root: &SyntaxNode) -> Self {
        let mut index = Self {
            tokens: Vec::new(),
            errors: Vec::new(),
            nodes: Vec::new(),
            all_tokens: Vec::new(),
        };
        for element in root.descendants_with_tokens() {
            count_visit();
            match element {
                NodeOrToken::Node(node) => {
                    if node.kind() == K::ERROR {
                        index.errors.push(node.clone());
                    }
                    index.nodes.push(node);
                }
                NodeOrToken::Token(token) => {
                    if !trivia(token.kind()) {
                        index.tokens.push(token.clone());
                    }
                    index.all_tokens.push(token);
                }
            }
        }
        index
    }

    /// The first significant token at or after `offset`.
    fn token_at_or_after(&self, offset: usize) -> Option<SyntaxToken> {
        let at = self
            .tokens
            .partition_point(|t| usize::from(t.text_range().start()) < offset);
        self.tokens.get(at).cloned()
    }

    /// The last significant token that ends at or before `offset`.
    fn token_before(&self, offset: usize) -> Option<SyntaxToken> {
        let at = self
            .tokens
            .partition_point(|t| usize::from(t.text_range().end()) <= offset);
        at.checked_sub(1).and_then(|i| self.tokens.get(i)).cloned()
    }

    /// The outermost error node that starts at `offset`, if any (nodes come
    /// in preorder, so the first of those starting there).
    fn error_node_at(&self, offset: usize) -> Option<SyntaxNode> {
        let at = self
            .errors
            .partition_point(|n| usize::from(n.text_range().start()) < offset);
        self.errors
            .get(at)
            .filter(|n| usize::from(n.text_range().start()) == offset)
            .cloned()
    }
}

fn trivia(kind: K) -> bool {
    matches!(kind, K::WHITESPACE | K::COMMENT)
}

/// Where hints are not run: from each syntax error to the end of the stage
/// it is in (the end of the input when it is in none), and every error node.
fn broken_regions(
    root: &SyntaxNode,
    index: &TreeIndex,
    errors: &[SyntaxError],
) -> Vec<(usize, usize)> {
    let end = usize::from(root.text_range().end());
    errors
        .iter()
        .map(|error| {
            let from = usize::from(error.gap.start());
            // The stage of the last token before the error, else of the next.
            let stage = index
                .token_before(from)
                .or_else(|| index.token_at_or_after(from))
                .and_then(|t| t.parent())
                .and_then(|n| {
                    n.ancestors()
                        .find(|a| a.parent().is_some_and(|p| p.kind() == K::PIPELINE))
                });
            let to = stage
                .filter(|s| s.kind() != K::ERROR)
                .map_or(end, |s| usize::from(s.text_range().end()));
            (from, to.max(from))
        })
        // And every error node: the tokens recovery skipped.
        .chain(index.errors.iter().map(|n| {
            (
                usize::from(n.text_range().start()),
                usize::from(n.text_range().end()),
            )
        }))
        .collect()
}

/// `spl_parse_error`s: one per error region (the errors of one place and of
/// the error node recovery made there), at most [`MAX_PARSE_ERRORS`].
fn parse_errors(
    root: &SyntaxNode,
    index: &TreeIndex,
    errors: &[SyntaxError],
    lines: &LineIndex<'_>,
    out: &mut Vec<Diagnostic>,
) {
    let mut regions: Vec<(&SyntaxError, usize)> = Vec::new();
    for error in errors {
        let at = usize::from(error.gap.end());
        let end = index
            .error_node_at(at)
            .map_or(at, |n| usize::from(n.text_range().end()));
        if let Some((kept, last_end)) = regions.last_mut()
            && usize::from(error.gap.start()) <= *last_end
        {
            *last_end = (*last_end).max(end);
            // An unclosed bracket names the cause: it wins over what follows it.
            if error.message.starts_with("missing `") && !kept.message.starts_with("missing `") {
                *kept = error;
            }
            continue;
        }
        regions.push((error, end));
    }
    for (error, _) in regions.into_iter().take(MAX_PARSE_ERRORS) {
        let (where_, message) = describe(root, index, error);
        out.push(Diagnostic::error(
            codes::SPL_PARSE_ERROR,
            message,
            lines.range(where_),
        ));
    }
}

/// Where and what to report for one error region.
fn describe(root: &SyntaxNode, index: &TreeIndex, error: &SyntaxError) -> (ByteSpan, String) {
    let gap_start = usize::from(error.gap.start());
    for (closer, opener, open) in [("`)`", "(", K::L_PAREN), ("`]`", "[", K::L_BRACKET)] {
        if error.message == format!("missing {closer}")
            && let Some(at) = unclosed(root, index, gap_start, open)
        {
            return (
                shown(at),
                format!("SPL syntax error: '{opener}' is never closed"),
            );
        }
    }
    let skipped = error.message == "unexpected token"
        || index.error_node_at(usize::from(error.gap.end())).is_some();
    match index.token_at_or_after(usize::from(error.gap.end())) {
        // A token recovery had to skip: name it, as before.
        Some(token) if skipped => (
            shown(token.text_range()),
            format!("SPL syntax error: unexpected '{}'", quoted(token.text())),
        ),
        // Something is missing before the token: say what, and where.
        Some(token) => (
            shown(token.text_range()),
            format!(
                "SPL syntax error: {} before '{}'",
                error.message,
                quoted(token.text())
            ),
        ),
        None => (
            ByteSpan::new(gap_start, gap_start + 1),
            format!("SPL syntax error: {}", error.message),
        ),
    }
}

/// The `(` or `[` that the token ending at `offset` is inside of and that
/// no closer follows: the innermost node holding it. There is none when the
/// text closes it and every one around it, past what the parser could not
/// read: `(=)`. In `f(g(, 0)` one of the two is left open, and it is `g`'s.
fn unclosed(root: &SyntaxNode, index: &TreeIndex, offset: usize, open: K) -> Option<TextRange> {
    let close = if open == K::L_PAREN {
        K::R_PAREN
    } else {
        K::R_BRACKET
    };
    let token = root
        .descendants_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .filter(|t| usize::from(t.text_range().end()) <= offset && !trivia(t.kind()))
        .last()?;
    let of = |node: &SyntaxNode, kind: K| {
        node.children_with_tokens()
            .filter_map(NodeOrToken::into_token)
            .find(|t| t.kind() == kind)
    };
    // The parser gives `f(g(, 0)`'s one closer to `f`; the text gives it to `g`.
    let mut around = token
        .parent_ancestors()
        .skip_while(|node| of(node, open).is_none() || of(node, close).is_some())
        .filter_map(|node| of(&node, open));
    let innermost = around.next()?;
    // A subsearch takes everything up to its `]`, so only a `(` can have its closer further on.
    let left_open = |opener: &SyntaxToken| open == K::L_BRACKET || !closes_later(index, opener);
    (left_open(&innermost) || around.any(|opener| left_open(&opener)))
        .then(|| innermost.text_range())
}

/// Whether the text closes the `(` that is `opener`: Splunk ends a
/// stage at its `|`, and a subsearch at its `]`, whatever parentheses are open.
fn closes_later(index: &TreeIndex, opener: &SyntaxToken) -> bool {
    let from = opener.text_range().end();
    let first = index
        .tokens
        .partition_point(|token| token.text_range().end() <= from);
    let (mut parens, mut brackets) = (0_usize, 0_usize);
    for token in &index.tokens[first..] {
        match token.kind() {
            K::L_BRACKET => brackets += 1,
            K::R_BRACKET if brackets == 0 => return false,
            K::R_BRACKET => brackets -= 1,
            // What is inside a subsearch is its own.
            _ if brackets > 0 => {}
            K::PIPE => return false,
            K::L_PAREN => parens += 1,
            K::R_PAREN if parens == 0 => return true,
            K::R_PAREN => parens -= 1,
            _ => {}
        }
    }
    false
}

pub(crate) fn quoted(text: &str) -> String {
    let line = text.trim().lines().next().unwrap_or("");
    if line.chars().count() <= MAX_QUOTED {
        return line.to_string();
    }
    let cut: String = line.chars().take(MAX_QUOTED).collect();
    format!("{cut}…")
}

/// Whether a syntax error or an error node lies inside `range`.
fn has_error(node: &SyntaxNode, errors: &[SyntaxError]) -> bool {
    let range = node.text_range();
    node.descendants().any(|n| {
        count_probe();
        n.kind() == K::ERROR
    }) || errors.iter().any(|e| {
        count_probe();
        range.contains_inclusive(e.gap.start()) && range.contains_inclusive(e.gap.end())
    })
}

// ---------------------------------------------------------------- commands

/// A token's text, or `""`. It is borrowed from the token; a caller copies it
/// only to keep it (ADR 0014 §1: every command's name was copied to be
/// compared).
fn token_text(token: Option<&SyntaxToken>) -> &str {
    token.map_or("", SyntaxToken::text)
}

/// `spl_unknown_command`: a name in command position the catalog does not
/// know. An app on the search head can add commands, so it is a warning; one
/// edit from a known command it is almost certainly a typo, an error.
fn unknown_commands(
    index: &TreeIndex,
    catalog: &Catalog,
    lines: &LineIndex<'_>,
    out: &mut Vec<Diagnostic>,
) {
    // The finding of each name, made once: its typo check and "did you mean"
    // scan the whole catalog, and a query can repeat one unknown command.
    let mut made: std::collections::HashMap<String, Diagnostic> = std::collections::HashMap::new();
    for command in index
        .nodes
        .iter()
        .filter(|n| ast::UnknownCommand::can_cast(n.kind()))
        .filter_map(|n| ast::UnknownCommand::cast(n.clone()))
    {
        let node = command.syntax();
        let token = command.name().and_then(|n| n.syntax().first_token());
        let name = token_text(token.as_ref());
        if catalog.command(name).is_none() {
            let range = lines.range(shown(node.text_range()));
            let mut finding = made
                .entry(name.to_owned())
                .or_insert_with_key(|name| unknown_command(name, range, catalog))
                .clone();
            finding.range = range;
            out.push(finding);
        }
    }
}

#[cfg(debug_assertions)]
thread_local! {
    /// The unknown-command findings made on this thread: [`unknown_command_findings`].
    static UNKNOWN_COMMAND_FINDINGS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many unknown-command findings this thread has built, each with a scan
/// of the command catalog: one per distinct name in an analysis
/// (`tests/many_findings.rs`). Debug builds only; not API.
#[cfg(debug_assertions)]
#[doc(hidden)]
pub fn unknown_command_findings() -> usize {
    UNKNOWN_COMMAND_FINDINGS.get()
}

pub(crate) fn unknown_command(name: &str, range: Range, catalog: &Catalog) -> Diagnostic {
    #[cfg(debug_assertions)]
    UNKNOWN_COMMAND_FINDINGS.set(UNKNOWN_COMMAND_FINDINGS.get() + 1);
    // A near miss is an error, which `[queries.codes]` in lint.toml cannot
    // lower: it says to check the spelling. Any other name is a warning, which
    // it can (nothing declares an app's commands yet).
    let mut d = if catalog.is_command_typo(name) {
        let message = format!(
            "'{name}' is not a command opentide knows; it looks like a misspelt known command, so check the spelling"
        );
        Diagnostic::error(codes::SPL_UNKNOWN_COMMAND, message, range)
    } else {
        let message = format!(
            "'{name}' is not a command opentide knows; if an app on the search head provides it, set `spl_unknown_command = \"info\"` under `[queries.codes]` in lint.toml"
        );
        Diagnostic::warning(codes::SPL_UNKNOWN_COMMAND, message, range)
    };
    if let Some(suggestion) = catalog.suggest_command(name) {
        d = d.with_suggestion(suggestion);
    }
    d
}

// ---------------------------------------------------------------- stages

/// Runs `check` on `node` as the typed node `N`; `None` when it is not one.
pub(crate) fn with_ast<N: AstNode<Language = Lang>, T>(
    node: &SyntaxNode,
    check: impl FnOnce(N) -> T,
) -> Option<T> {
    N::cast(node.clone()).map(check)
}

/// What an argumentless command does, or `None` when it has arguments or
/// none are needed.
// unproved(pending #5394)
fn empty_command(node: &SyntaxNode) -> Option<(String, &'static str, bool)> {
    // The command's keyword, and whether it has no arguments.
    let (token, empty) = match node.kind() {
        K::WHERE_COMMAND => with_ast(node, |c: ast::WhereCommand| {
            (c.where_token(), c.predicate().is_none())
        }),
        K::SEARCH_COMMAND => with_ast(node, |c: ast::SearchCommand| {
            (c.search_token(), c.search_expression().is_none())
        }),
        K::FIELDS_COMMAND => with_ast(node, |c: ast::FieldsCommand| {
            (c.fields_token(), c.field_names().next().is_none())
        }),
        K::LOOKUP_COMMAND => with_ast(node, |c: ast::LookupCommand| {
            (c.lookup_token(), c.lookup_words().next().is_none())
        }),
        K::INPUTLOOKUP_COMMAND => with_ast(node, |c: ast::InputlookupCommand| {
            (c.inputlookup_token(), c.lookup_words().next().is_none())
        }),
        // `stats_token` is every `stats`-like keyword; `chart` and
        // `geostats` have tokens of their own and need no argument here.
        K::STATS_COMMAND => with_ast(node, |c: ast::StatsCommand| {
            let token = c.stats_token();
            let empty = c.stats_items().next().is_none()
                && c.by_clause().is_none()
                && matches!(
                    folded(token_text(token.as_ref())).as_ref(),
                    "stats" | "eventstats" | "streamstats" | "sistats"
                );
            (token, empty)
        }),
        _ => None,
    }?;
    if !empty {
        return None;
    }
    let name = token_text(token.as_ref());
    let (what, error) = match folded(name).as_ref() {
        "stats" => ("returns no results", true),
        "inputlookup" => ("fails at run time: Splunk needs a lookup table", true),
        "sistats" => ("computes nothing to summarize", false),
        _ => ("does nothing", false),
    };
    Some((name.to_owned(), what, error))
}

/// In a pipeline whose query or subsearch has a syntax error.
fn in_broken_pipeline(node: &SyntaxNode, broken: &mut BrokenOwners<'_>) -> bool {
    let mut at = node.parent();
    while let Some(parent) = at {
        if parent.kind() == K::ERROR {
            return true;
        }
        if parent.kind() == K::PIPELINE {
            let owner = parent.parent().unwrap_or(parent);
            return broken.has_error(&owner);
        }
        at = parent.parent();
    }
    false
}

/// [`has_error`] of the query or subsearch that owns each pipeline, asked
/// once per empty command: a walk of the owner's subtree per command made
/// `| where ` × 4,000 take 2.1 s and × 8,000 8.8 s. The error nodes are the
/// index's, in preorder, and the syntax errors' gaps are sorted once, so an
/// owner is two binary searches; the last owner's answer is kept for the
/// commands after it. The gaps are sorted on the first owner that has no error
/// node and so needs them: a query with no empty command, or whose owners all
/// hold an error node, allocates nothing here (the throughput budgets count
/// allocator calls).
struct BrokenOwners<'a> {
    error_nodes: &'a [SyntaxNode],
    errors: &'a [SyntaxError],
    gaps: Option<Vec<TextRange>>,
    last: Option<(SyntaxNode, bool)>,
}

impl<'a> BrokenOwners<'a> {
    fn new(index: &'a TreeIndex, errors: &'a [SyntaxError]) -> Self {
        Self {
            error_nodes: &index.errors,
            errors,
            gaps: None,
            last: None,
        }
    }

    /// `has_error(owner, errors)`, from the sorted lists.
    fn has_error(&mut self, owner: &SyntaxNode) -> bool {
        if let Some((last, known)) = &self.last
            && last == owner
        {
            return *known;
        }
        let range = owner.text_range();
        // An error node under `owner` (or `owner` itself) starts in its
        // range; in preorder they come sorted by start. One that starts
        // there but lies outside (an empty node at an edge) has an ancestor
        // outside the range, which stops the walk up.
        let from = self
            .error_nodes
            .partition_point(|n| n.text_range().start() < range.start());
        let error_node = self.error_nodes[from..]
            .iter()
            .take_while(|n| n.text_range().start() <= range.end())
            .any(|n| {
                count_probe();
                n.ancestors()
                    .take_while(|a| range.contains_range(a.text_range()))
                    .any(|a| a == *owner)
            });
        // A syntax error whose gap lies in the range, ends included.
        let error = error_node || {
            let errors = self.errors;
            let gaps = self.gaps.get_or_insert_with(|| {
                let mut gaps: Vec<TextRange> = errors.iter().map(|e| e.gap).collect();
                gaps.sort_unstable_by_key(|g| (g.start(), g.end()));
                gaps
            });
            let from = gaps.partition_point(|g| g.start() < range.start());
            gaps[from..]
                .iter()
                .take_while(|g| g.start() <= range.end())
                .any(|g| {
                    count_probe();
                    g.end() <= range.end()
                })
        };
        self.last = Some((owner.clone(), error));
        error
    }
}

fn stages(
    root: &SyntaxNode,
    index: &TreeIndex,
    source: &str,
    errors: &[SyntaxError],
    catalog: &Catalog,
    lines: &LineIndex<'_>,
    out: &mut Vec<Diagnostic>,
) {
    let Some(pipeline) = ast::SourceFile::cast(root.clone()).and_then(|f| f.pipeline()) else {
        return;
    };
    command_without_pipe(&pipeline, source, errors, catalog, lines, out);
    let pipeline = pipeline.syntax();
    // `has_error` of the root, from the index: its error nodes are all of the
    // tree's, and a walk of every node found none in a query without one.
    let root_range = root.text_range();
    let root_error = !index.errors.is_empty()
        || errors.iter().any(|e| {
            root_range.contains_inclusive(e.gap.start())
                && root_range.contains_inclusive(e.gap.end())
        });
    if !root_error {
        empty_stage(pipeline, lines, out);
    }
    let mut broken = BrokenOwners::new(index, errors);
    for node in &index.nodes {
        subsearch_without_command(node, &mut broken, lines, out);
        if let Some((name, what, error)) = empty_command(node)
            && !in_broken_pipeline(node, &mut broken)
        {
            let range = lines.range(shown(node.text_range()));
            let message = format!("`{name}` with no arguments {what}");
            out.push(if error {
                Diagnostic::error(codes::SPL_EMPTY_COMMAND, message, range)
            } else {
                Diagnostic::warning(codes::SPL_EMPTY_COMMAND, message, range)
            });
        }
    }
}

/// `... | stats count |`: the query's last token is a `|`.
fn empty_stage(pipeline: &SyntaxNode, lines: &LineIndex<'_>, out: &mut Vec<Diagnostic>) {
    let elements: Vec<_> = pipeline
        .children_with_tokens()
        .filter(|e| !trivia(e.kind()))
        .collect();
    let Some(NodeOrToken::Token(last)) = elements.last() else {
        return;
    };
    // A pipeline that is a `|` alone is "expected a command or a search", and this
    // runs on a query with no error: a last `|` follows a stage.
    if last.kind() != K::PIPE {
        return;
    }
    out.push(Diagnostic::warning(
        codes::SPL_EMPTY_STAGE,
        "empty pipeline stage: Splunk ignores a trailing `|`; remove it or add the command",
        lines.range(shown(last.text_range())),
    ));
}

/// `tstats count where index=a by sourcetype`: with no `|`, Splunk runs
/// `search tstats count ...` and returns nothing.
fn command_without_pipe(
    pipeline: &ast::Pipeline,
    source: &str,
    errors: &[SyntaxError],
    catalog: &Catalog,
    lines: &LineIndex<'_>,
    out: &mut Vec<Diagnostic>,
) {
    // The query opens with a bare search: its first stage, with no `|`
    // before it (`pipe_token` is the pipeline's first `|`).
    let Some(ast::Stage::BareSearch(search)) = pipeline.stages().next() else {
        return;
    };
    let start = search.syntax().text_range().start();
    if pipeline
        .pipe_token()
        .is_some_and(|pipe| pipe.text_range().start() < start)
        || has_error(search.syntax(), errors)
    {
        return;
    }
    // The first term must be a word: a leading `NOT` is no command.
    let Some(first) = search.search_items().next() else {
        return;
    };
    let terms = search
        .search_items()
        .filter(|n| !matches!(n, ast::SearchItem::SearchBoolean(_)))
        .skip(1);
    let ast::SearchItem::Identifier(first) = first else {
        return;
    };
    if first.ident_token().is_none() {
        return;
    }
    let first = first.syntax();
    let range = span(first.text_range());
    // A node's range is on the char boundaries of the text it was parsed from.
    let name = source.get(range.start..range.end);
    debug_assert!(name.is_some(), "{range:?}");
    let Some(name) = name else {
        return;
    };
    if name.eq_ignore_ascii_case("search") || catalog.command(name).is_none() {
        return;
    }
    if terms.count() <= MAX_TERMS_AFTER_A_WORD {
        return;
    }
    out.push(
        Diagnostic::error(
            codes::SPL_COMMAND_WITHOUT_PIPE,
            format!(
                "the search starts with the command name `{name}` but no `|`; Splunk searches for the word `{name}` instead of running the command"
            ),
            lines.range(shown(first.text_range())),
        )
        .with_suggestion(format!("| {name}")),
    );
}

/// `append [ index=main error ]`: Splunk adds the implied `search` to a query
/// only. The first word of a subsearch runs as a command, with a `|` before
/// it or not, so terms there fail the whole search (measured on Splunk 10:
/// `Unknown search command 'index'.`, and `Missing a search command before
/// '"'` for a quoted one). A macro or a `$token$` at the head may hold the
/// command.
fn subsearch_without_command(
    node: &SyntaxNode,
    broken: &mut BrokenOwners<'_>,
    lines: &LineIndex<'_>,
    out: &mut Vec<Diagnostic>,
) {
    let Some(search) = ast::Subsearch::cast(node.clone())
        .and_then(|subsearch| subsearch.pipeline()?.stages().next())
    else {
        return;
    };
    let ast::Stage::BareSearch(search) = search else {
        return;
    };
    let Some(first) = search.search_items().next() else {
        return;
    };
    if broken.has_error(node) {
        return;
    }
    let Some(token) = first
        .syntax()
        .descendants_with_tokens()
        .filter_map(NodeOrToken::into_token)
        .find(|token| !trivia(token.kind()))
    else {
        return;
    };
    if token.text().starts_with('$') {
        return;
    }
    // Splunk reads a command's name up to the first `-`: `my` of `my-cmd`.
    let name = token.text().split('-').next().filter(|s| !s.is_empty());
    let word = quoted(name.unwrap_or(token.text()));
    out.push(
        Diagnostic::error(
            codes::SPL_UNKNOWN_COMMAND,
            format!(
                "a subsearch must start with a command: Splunk takes `{word}` for one, and the search fails; write `search` before these terms"
            ),
            lines.range(shown(token.text_range())),
        )
        .with_suggestion(format!("search {}", token.text())),
    );
}

// ---------------------------------------------------------------- rejects

/// Whether a node compares a field.
fn is_compared(node: &SyntaxNode) -> bool {
    matches!(node.kind(), K::FIELD_VALUE | K::IN_CLAUSE)
}

/// The comma that glues another comparison to the value of `comparison`, `a=x,b=y`; none where a
/// string is after it, which starts a term of its own (`a=x,"b"=y`).
// unproved(pending #5394)
fn glued_comparison(comparison: &SyntaxNode) -> Option<SyntaxToken> {
    let comma = comparison
        .next_sibling_or_token()?
        .into_token()
        .filter(|t| t.kind() == K::COMMA)?;
    let mut next = comma.next_sibling_or_token();
    while next.as_ref().is_some_and(|n| n.kind() == K::COMMA) {
        next = next?.next_sibling_or_token();
    }
    let next = next?.into_node().filter(is_compared)?;
    (next.first_token()?.kind() != K::STRING_TOKEN).then_some(comma)
}

/// Whether `expression` is the `where` of a command, which has a comma for a blank unless the command
/// is in a subsearch.
fn is_clause(expression: &SyntaxNode) -> bool {
    expression.parent().is_some_and(|n| match n.kind() {
        K::TSTATS_COMMAND | K::INPUTLOOKUP_COMMAND => true,
        // `inputcsv t where a=b`: `metasearch` has terms, and no `where`.
        K::ARGUMENT_LIST => n
            .children_with_tokens()
            .any(|part| part.kind() == K::WHERE_KW),
        _ => false,
    })
}

/// `a='x',b='y'`: a single quote is a character like another to Splunk's search, so that the comma is
/// in the value, as in `a=x,b=y`.
// unproved(pending #5394)
fn quoted_list(
    value: &SyntaxNode,
    nested: &dyn Fn() -> bool,
    lines: &LineIndex<'_>,
    out: &mut Vec<Diagnostic>,
) {
    // Read off the green tree: a cursor allocates, and most strings have double quotes.
    let green = value.green();
    let quote = green.children().next().and_then(NodeOrToken::into_token);
    if !quote.is_some_and(|t| t.text().starts_with('\'')) {
        return;
    }
    let Some(comparison) = value
        .parent()
        .filter(|rhs| rhs.kind() == K::FIELD_VALUE_RHS)
        .and_then(|rhs| rhs.parent())
        .filter(is_compared)
    else {
        return;
    };
    let Some(comma) = glued_comparison(&comparison) else {
        return;
    };
    // A comma is a blank in a group, and in a `where` that is in no subsearch.
    let free = comparison.parent().is_some_and(|terms| {
        terms.parent().is_some_and(|n| n.kind() == K::SEARCH_GROUP)
            || is_clause(&terms) && !nested()
    });
    if !free {
        out.push(Diagnostic::error(
            codes::SPL_PARSE_ERROR,
            "SPL syntax error: a comma makes no list (write `field IN (a, b)`), and single quotes do not end a value: expected a space",
            lines.range(shown(comma.text_range())),
        ));
    }
}

/// `[| tstats count where a=x,b=y]`: in a subsearch a comma is in the value again, where the same
/// command outside takes it for a blank.
// unproved(pending #5394)
fn nested_clause(command: &SyntaxNode, lines: &LineIndex<'_>, out: &mut Vec<Diagnostic>) {
    let Some(terms) = command
        .children()
        .find(|n| n.kind() == K::SEARCH_EXPRESSION)
    else {
        return;
    };
    for term in terms.children().filter(|n| n.kind() == K::FIELD_VALUE) {
        let value = term
            .children()
            .find(|n| n.kind() == K::FIELD_VALUE_RHS)
            .and_then(|rhs| rhs.first_child());
        // These end by themselves; a string is `quoted_list`'s.
        let open = value.is_some_and(|v| {
            !matches!(
                v.kind(),
                K::STR | K::TERM_CLAUSE | K::CASE_CLAUSE | K::SUBSEARCH
            ) && !v.text().to_string().ends_with("()")
        });
        if open && let Some(comma) = glued_comparison(&term) {
            out.push(Diagnostic::error(
                codes::SPL_PARSE_ERROR,
                "SPL syntax error: in a subsearch a comma makes no list (write `field IN (a, b)`): expected a space",
                lines.range(shown(comma.text_range())),
            ));
        }
    }
}

/// `TERM([ search b IN (c) ])`: Splunk ends a directive at the first `)`, one of a nested search too,
/// and what is after it is unbalanced. One error a parenthesis: directives nest.
///
/// `nested` are the searches in directives. The closing tokens are listed once, so that a directive
/// costs a binary search, however deep.
// unproved(pending #5394)
fn closed_early(
    index: &TreeIndex,
    nested: &[TextRange],
    lines: &LineIndex<'_>,
    out: &mut Vec<Diagnostic>,
) {
    if nested.is_empty() {
        return;
    }
    let mut closing: Vec<(TextSize, TextSize)> = index
        .nodes
        .iter()
        .flat_map(SyntaxNode::children_with_tokens)
        .filter(|e| matches!(e.kind(), K::R_PAREN | K::CALL_WORD))
        .map(|e| (e.text_range().start(), e.text_range().end()))
        .collect();
    closing.sort_unstable();
    let mut told = std::collections::BTreeSet::new();
    for search in nested {
        // No closing token starts where a search does, which is at its `[`.
        let (Ok(first) | Err(first)) =
            closing.binary_search_by_key(&search.start(), |&(start, _)| start);
        if let Some(&(start, end)) = closing.get(first)
            && end <= search.end()
            && told.insert(start)
        {
            out.push(Diagnostic::error(
                codes::SPL_PARSE_ERROR,
                "SPL syntax error: unbalanced parentheses: the first `)` ends `TERM(...)` and `CASE(...)`, also inside a subsearch",
                lines.range(shown(TextRange::new(start, end))),
            ));
        }
    }
}

/// Forms the grammar shares with valid ones that Splunk's parser rejects:
/// a loose comparison in `tstats ... where`, and `geostats by` with no
/// aggregate.
// unproved(pending #5394)
fn rejects(index: &TreeIndex, sound: bool, lines: &LineIndex<'_>, out: &mut Vec<Diagnostic>) {
    // Where the subsearches seen so far end: the nodes come in source order, so that one which starts
    // before it is in a subsearch.
    let mut subsearch_end = TextSize::default();
    let mut in_directives = Vec::new();
    for node in &index.nodes {
        let kind = node.kind();
        let nested = || TextRange::up_to(subsearch_end).contains(node.text_range().start());
        match kind {
            K::TSTATS_COMMAND | K::INPUTLOOKUP_COMMAND => {
                if let Some(clause) =
                    with_ast(node, |c: ast::TstatsCommand| c.search_expression()).flatten()
                {
                    loose_operators(&clause, lines, out);
                }
                if sound && nested() {
                    nested_clause(node, lines, out);
                }
            }
            // The `where` of an `inputcsv`.
            K::SEARCH_EXPRESSION if sound && nested() && is_clause(node) => {
                if let Some(list) = node.parent().filter(|n| n.kind() == K::ARGUMENT_LIST) {
                    nested_clause(&list, lines, out);
                }
            }
            K::STR if sound => quoted_list(node, &nested, lines, out),
            K::SUBSEARCH if sound => {
                let range = node.text_range();
                subsearch_end = subsearch_end.max(range.end());
                let within = node.parent().map(|n| n.kind());
                if matches!(within, Some(K::TERM_CLAUSE | K::CASE_CLAUSE)) {
                    in_directives.push(range);
                }
            }
            K::STATS_COMMAND => geostats_by(node, lines, out),
            _ => {}
        }
    }
    closed_early(index, &in_directives, lines, out);
}

/// `geostats by x`, with no aggregate.
// unproved(pending #5394)
fn geostats_by(node: &SyntaxNode, lines: &LineIndex<'_>, out: &mut Vec<Diagnostic>) {
    let Some(first) = with_ast(node, |c: ast::StatsCommand| {
        c.geostats_token().and_then(|_| c.stats_items().next())
    })
    .flatten() else {
        return;
    };
    let first = first.syntax();
    if first.text().to_string().eq_ignore_ascii_case("by") {
        out.push(Diagnostic::error(
            codes::SPL_PARSE_ERROR,
            "SPL syntax error: `geostats ... by` needs an aggregate before `by` (`geostats count by x`)",
            lines.range(shown(first.text_range())),
        ));
    }
}

/// The loose comparisons of a `tstats ... where` clause: its terms and those
/// of its groups, at any depth, but not of a subsearch (a query of its own).
/// A worklist, not recursion: the groups nest as deep as the parser allows,
/// and a frame per group overflowed 1 MB (the browser's stack) below that.
fn loose_operators(
    clause: &ast::SearchExpression,
    lines: &LineIndex<'_>,
    out: &mut Vec<Diagnostic>,
) {
    let mut open = vec![clause.search_items()];
    while let Some(items) = open.last_mut() {
        let Some(item) = items.next() else {
            open.pop();
            continue;
        };
        match item {
            ast::SearchItem::FieldValue(value) => {
                if let Some(op) = value
                    .operator()
                    .filter(|t| LOOSE_OPERATORS.contains(&t.kind()))
                {
                    out.push(Diagnostic::error(
                        codes::SPL_PARSE_ERROR,
                        format!(
                            "SPL syntax error: `tstats ... where` does not take '{}'; Splunk rejects it (WHERE clause is not an exact query)",
                            op.text()
                        ),
                        lines.range(shown(op.text_range())),
                    ));
                }
            }
            ast::SearchItem::SearchGroup(group) => {
                if let Some(inner) = group.search_expression() {
                    open.push(inner.search_items());
                }
            }
            _ => {}
        }
    }
}

/// The highlight tokens: each token's capture, then the catalog's
/// refinements, as the tree-sitter path does them.
fn highlight(
    index: &TreeIndex,
    lines: &LineIndex<'_>,
    spec: &HighlightSpec,
    catalog: &Catalog,
) -> Result<Vec<opentide_highlight::HighlightToken>, opentide_highlight::HighlightError> {
    let mut spans: Vec<(ByteSpan, &str)> = Vec::new();
    for token in &index.all_tokens {
        if token.kind() == K::WHITESPACE || token.text().is_empty() {
            continue;
        }
        let Some(mut capture) = capture(token) else {
            continue;
        };
        let text = token.text();
        if catalog.function(text).is_some() && matches!(capture, "variable" | "function") {
            capture = "function.builtin";
        } else if (matches!(
            text,
            "by" | "AS"
                | "as"
                | "from"
                | "datamodel"
                | "summariesonly"
                | "where"
                | "prestats"
                | "allow_old_summaries"
                | "fillnull_value"
        ) && capture == "variable")
            || (catalog.command(text).is_some() && matches!(capture, "variable" | "error"))
        {
            capture = "keyword";
        } else if looks_like_macro(text) {
            capture = "macro";
        } else if catalog.datamodel(text).is_some() && capture == "variable" {
            capture = "type";
        } else if catalog.field(text).is_some() && capture == "variable" {
            capture = "property";
        }
        spans.push((span(token.text_range()), capture));
    }
    tokens_in(spec, lines, &spans)
}

#[cfg(test)]
mod tests {
    use super::analyze;
    use opentide_core::codes;

    #[test]
    fn long_tokens_are_shortened_in_the_message() {
        assert_eq!(super::quoted("abc"), "abc");
        let long = "x".repeat(super::MAX_QUOTED + 5);
        let q = super::quoted(&long);
        assert!(q.ends_with('…'), "{q}");
        assert_eq!(q.chars().count(), super::MAX_QUOTED + 1);
        assert_eq!(super::quoted("a\nb"), "a");
    }

    #[test]
    fn many_broken_stages_stay_linear() {
        // One syntax error per stage: a walk of the tree per error took
        // 16 s for 5,000 stages in a debug build; the old engine 0.1 s.
        let source = "| ( ".repeat(20_000);
        let started = std::time::Instant::now();
        let result = analyze(&source);
        assert!(!result.diagnostics.is_empty());
        assert!(
            started.elapsed() < std::time::Duration::from_secs(10),
            "{:?}",
            started.elapsed()
        );
    }

    #[test]
    fn one_diagnostic_per_error_region() {
        let errors: Vec<_> = analyze("a AND OR b")
            .diagnostics
            .into_iter()
            .filter(|d| d.code == codes::SPL_PARSE_ERROR)
            .collect();
        assert_eq!(errors.len(), 1, "{errors:?}");
    }

    #[test]
    fn an_unclosed_paren_is_reported_at_the_paren() {
        let errors: Vec<_> = analyze("index=a | where x=(1 | head 1")
            .diagnostics
            .into_iter()
            .filter(|d| d.code == codes::SPL_PARSE_ERROR)
            .collect();
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(
            errors[0].message.contains("'(' is never closed"),
            "{errors:?}"
        );
        assert_eq!(errors[0].range.start.character, 18, "{errors:?}");
    }

    /// The first syntax error of `source`: the column it is at, and its message.
    fn first_error(source: &str) -> (usize, String) {
        let error = analyze(source)
            .diagnostics
            .into_iter()
            .find(|d| d.code == codes::SPL_PARSE_ERROR)
            .expect("a syntax error");
        (error.range.start.character as usize, error.message)
    }

    /// A bracket is "never closed" only when the text does not close it: past what cannot be read
    /// inside it, its closer still stands.
    #[test]
    fn a_bracket_that_closes_past_an_error_is_not_unclosed() {
        for source in [
            "(=)",
            "(= (a))",
            "(= [search b] )",
            "(= [search b | head 1] )",
            "(= [search (b] )",
            "[=]",
            "[= | head 1]",
            "[= (a) [b] ]",
            "([=])",
            "[[=]]",
        ] {
            let (at, message) = first_error(source);
            assert_eq!(Some(at), source.find('='), "{source}: {message}");
            assert!(!message.contains("never closed"), "{source}: {message}");
        }
    }

    /// A `|` ends the stage and a `]` the subsearch, whatever parentheses are open.
    #[test]
    fn a_paren_its_stage_or_subsearch_does_not_close_is_never_closed() {
        for (source, column) in [
            ("(=", 0),
            ("(= (a)", 0),
            ("(= | head 1)", 0),
            ("(= [search b)", 0),
            ("(= [search b] | head 1)", 0),
            ("index=a [search (= ] )", 16),
            // One of the two is left open: the one the error is in.
            ("index=a | eval s=case(1, true(, 0)", 29),
        ] {
            let (at, message) = first_error(source);
            assert_eq!(at, column, "{source}: {message}");
            assert!(
                message.contains("'(' is never closed"),
                "{source}: {message}"
            );
        }
        for source in ["[search a", "[search [search a]"] {
            let (at, message) = first_error(source);
            assert_eq!(at, 0, "{source}: {message}");
            assert!(
                message.contains("'[' is never closed"),
                "{source}: {message}"
            );
        }
    }

    #[test]
    fn no_hint_in_a_broken_stage_after_its_error() {
        let all = analyze("index=* x ) *foo | notacommand y").diagnostics;
        assert!(
            !all.iter().any(|d| d.code == codes::SPL_WILDCARD),
            "a fragment after the error: {all:?}"
        );
        assert!(
            all.iter().any(|d| d.code == codes::SPL_UNKNOWN_COMMAND),
            "the next stage is read as written: {all:?}"
        );
        let clean = analyze("index=* *foo | notacommand y").diagnostics;
        assert!(
            clean.iter().any(|d| d.code == codes::SPL_WILDCARD),
            "{clean:?}"
        );
    }
}

#[cfg(test)]
mod walk_tests {
    use super::*;

    /// Searches like the corpus's, written here: an engine crate reads no file
    /// (`check-io-free.sh`).
    const SAMPLES: &[&str] = &[
        "index=main sourcetype=access_combined status>=500 | stats count by host | where count > 10 | sort - count",
        "index=web [search index=threat | fields src_ip | rename src_ip as clientip] | table _time clientip uri",
        "| tstats count from datamodel=Endpoint.Processes where Processes.process_name=cmd.exe by Processes.dest",
        "index=main | geostats by city | mispsearch field=user | stast count | eval",
        "index=main | eval a=\"unclosed [ | stats count | (",
        "search index=a `macro(arg)` | append [| makeresults | eval y=1] | lookup assets ip as src",
        "| where [| where ) | where ] [| where ( ] | where ]",
    ];

    fn texts() -> Vec<String> {
        let mut out: Vec<String> = SAMPLES.iter().map(|s| (*s).to_owned()).collect();
        let cut: Vec<String> = SAMPLES
            .iter()
            .flat_map(|t| {
                t.char_indices()
                    .map(|(i, _)| t.get(..i).unwrap().to_owned())
            })
            .collect();
        out.extend(cut);
        out
    }

    /// The index's lists are what the walks they replace read: every node in
    /// preorder, every token in order, the significant tokens and the error
    /// nodes (ADR 0014 §5a).
    #[test]
    fn the_index_holds_what_the_walks_read() {
        for source in texts() {
            let (root, _) = parse(&source);
            let index = TreeIndex::new(&root);
            let nodes: Vec<_> = root.descendants().collect();
            assert_eq!(index.nodes, nodes, "{source:?}");
            let tokens: Vec<_> = root
                .descendants_with_tokens()
                .filter_map(NodeOrToken::into_token)
                .collect();
            assert_eq!(index.all_tokens, tokens, "{source:?}");
            let significant: Vec<_> = tokens.into_iter().filter(|t| !trivia(t.kind())).collect();
            assert_eq!(index.tokens, significant, "{source:?}");
            let errors: Vec<_> = root
                .descendants()
                .filter(|n| n.kind() == K::ERROR)
                .collect();
            assert_eq!(index.errors, errors, "{source:?}");
        }
    }

    /// The owners' lookup answers what [`has_error`]'s walk does, for every
    /// node, broken trees and empty error nodes included.
    #[test]
    fn the_owner_lookup_is_the_walk() {
        for source in texts() {
            let (root, parsed) = parse(&source);
            let index = TreeIndex::new(&root);
            let mut broken = BrokenOwners::new(&index, &parsed.errors);
            for node in &index.nodes {
                assert_eq!(
                    broken.has_error(node),
                    has_error(node, &parsed.errors),
                    "{source:?} {node:?}"
                );
            }
        }
    }

    /// An analysis walks the tree once (ADR 0014 §7): the index, the unknown
    /// commands, the stages, the rejects and the highlight each walked it.
    /// The count is the index's walk; the checks and the highlight take the
    /// index, not the tree, so no other walk of the whole tree is left to
    /// count (`stages` reads the root's children for its pipeline).
    #[test]
    fn an_analysis_visits_each_element_once() {
        for source in [SAMPLES[1], SAMPLES[3]] {
            let (root, _) = parse(source);
            let elements = root.descendants_with_tokens().count();
            let before = visits();
            analyze(source);
            assert_eq!(visits() - before, elements, "{source:?}");
        }
    }

    /// Asking whether each empty command's pipeline is broken examines a
    /// number of nodes that grows with the commands, not with their square:
    /// a walk of the owner's subtree per command examined about n² / 2 of
    /// them (500 → 2,000 commands: 16×, where a linear count is 4×). A count
    /// of work, not a time, so a busy runner cannot fail it.
    #[test]
    fn empty_commands_ask_for_linear_work() {
        for (name, tail) in [("a clean query", ""), ("an error at the end", " ]")] {
            let work = |n: usize| {
                let source = format!("{}{tail}", "| where ".repeat(n));
                let before = probes();
                analyze(&source);
                probes() - before
            };
            let (small, large) = (work(500), work(2_000));
            assert!(
                large <= 6 * small.max(1),
                "{name}: {small} probes for 500 commands, {large} for 2,000"
            );
        }
    }
}

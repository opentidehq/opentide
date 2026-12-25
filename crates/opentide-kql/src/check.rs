//! The analysis on the new parser (#1230): every diagnostic of
//! `analyze_with_catalog` in its order (the syntax error, control commands,
//! unknown and `render` operators, functions, legacy scalar operators,
//! tables, the column pass, the performance checks), the HIR and the
//! highlight tokens, from one parse and one line index.

use crate::highlight::highlight_span;
use crate::parser::{parse, parse_once};
use crate::syntax::SyntaxElement;
use crate::syntax::{Lang, SyntaxKind as K, SyntaxNode, SyntaxToken, name_text};
use crate::syntax_util::{is_operator, legacy_kind, span, text, token_at};
use crate::{
    Catalog, CatalogRef, Hir, HirOp, TYPED_LITERAL_TYPES, ast, check_table_named, declares_exactly,
    overlay_catalog_captures, perf, schema,
};
use foldhash::{HashSet, HashSetExt};
use opentide_core::{ByteSpan, Diagnostic, LineIndex, Range, codes, suggest};
use opentide_highlight::{HighlightSpec, HighlightToken, tokens_in};
use opentide_parse::SyntaxError;
use opentide_parse::ast::AstNode;
use opentide_parse::walk::Walk;
#[cfg(verus_keep_ghost)]
use opentide_parse::walk::{
    axiom_rowan_shape, entry, lemma_node_depths_preorder, node_depths, path, preorder as wpreorder,
    shape,
};
use rowan::NodeOrToken;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use vstd::prelude::*;

mod options;

/// An analysis on the new parser.
pub(crate) struct Analysis {
    /// The diagnostics, in the old order.
    pub(crate) diagnostics: Vec<Diagnostic>,
    pub(crate) hir: Hir,
    pub(crate) tokens: Vec<HighlightToken>,
}

/// `analyze_with_catalog` on the new parser.
#[expect(
    clippy::expect_used,
    reason = "loads the HighlightSpec compiled in (highlights/spec.toml): a bad spec fails the tests, never a user's document"
)]
pub(crate) fn analyze(source: &str, catalog: &Catalog) -> Analysis {
    let parsed = parse_once(source);
    let root = SyntaxNode::new_root(parsed.green);
    let lines = LineIndex::new(source);
    // One walk of the tree (ADR 0014 §5a): the HIR, the node checks below,
    // the syntax error's position and the highlight read it, in preorder,
    // where each walked the tree again and rowan allocated a cursor for every
    // node of every walk. The tokens, most of the elements, are read as the
    // walk meets them and not kept, so their cursors are freed as they were;
    // only the nodes are kept, until the passes that read them are done. The
    // column pass (which follows each pipeline's structure with its scope,
    // not the tree's order) and the error path's lookups still step through
    // the tree themselves.
    let mut spans = Vec::new();
    let at = parsed.errors.first().map(|error| error.gap.end());
    let mut error_tokens = ErrorTokens::default();
    let mut scope_tokens = perf::ScopeTokens::default();
    // Each node's depth, beside it: the tables' scopes are rebuilt from it,
    // and `walk_nodes` proves the depths a `preorder`.
    let walked = walk_nodes(&root, &mut |element: &SyntaxElement, _depth| {
        #[cfg(test)]
        tests::VISITS.set(tests::VISITS.get() + 1);
        highlight_span(element, &mut spans);
        if let NodeOrToken::Token(token) = element {
            scope_tokens.see(token);
            if let Some(at) = at {
                error_tokens.see(token, at);
            }
        }
    });
    let nodes = walked.nodes();
    let mut diagnostics = Vec::new();
    if let Some(error) = parsed.errors.first() {
        diagnostics.push(syntax_error(&lines, &error_tokens, error));
    }
    let hir = lower_nodes(nodes, source);
    control_commands(nodes, &lines, &mut diagnostics);
    operators(nodes, &lines, catalog, &mut diagnostics);
    let lets = let_names(nodes);
    functions(nodes, &lines, catalog, &lets, &mut diagnostics);
    scalar_operators(nodes, &lines, catalog, &mut diagnostics);
    options::check(nodes, source, &lines, catalog, &mut diagnostics);
    mv_expand_types(nodes, &lines, &mut diagnostics);
    let _ = tables(&walked, &lines, catalog, &lets, &mut diagnostics);
    if parsed.errors.is_empty() {
        crate::unused::check(nodes, &lines, &mut diagnostics);
    }
    // What the later passes need of the nodes, taken now, so that the nodes
    // are freed before the column pass.
    let pipes = pipelines(nodes, parsed.errors.is_empty());
    let whole = if parsed.errors.is_empty() {
        Vec::new()
    } else {
        whole_unknown_operators(nodes, &lines)
    };
    drop(walked);
    let columns =
        schema::new_tree::analyze(&root, source, &lines, catalog, parsed.errors.is_empty());
    diagnostics.extend(columns.diagnostics.iter().cloned());
    perf::check(&pipes, &lines, &columns, &mut diagnostics);
    if let Some(error) = parsed.errors.first() {
        with_typed_literal_hint(&mut diagnostics);
        let boundary = lines.position(usize::from(quiet_from(&root, error)));
        quiet_after_the_error(&mut diagnostics, boundary, &whole);
    }
    // The scope checks scan tokens, not the tree's shape: the old engine gave
    // them on broken input too, and `union *` and `search *`, which both
    // engines reject, are the shapes they exist for. The tokens are the
    // walk's: the lexer's, read once (#2915).
    perf::check_scope(&scope_tokens, &lines, &mut diagnostics);
    let spec = HighlightSpec::shared().expect("highlight spec");
    overlay_catalog_captures(source, &mut spans, catalog);
    let tokens = tokens_in(spec, &lines, &spans).unwrap_or_default();
    Analysis {
        diagnostics,
        hir,
        tokens,
    }
}

/// Where findings stop on broken input: the start of the outermost operator,
/// `let` or source that holds the syntax error, or the error itself.
fn quiet_from(root: &SyntaxNode, error: &SyntaxError) -> rowan::TextSize {
    let at = error.gap.end();
    // The tokens on both sides of the error: the operator the error ends is
    // as much a fragment as the one it starts.
    let before = token_at(root, error.gap.start(), true);
    let after = token_at(root, at, false);
    [before, after]
        .into_iter()
        .flatten()
        .filter_map(|t| {
            t.parent()?
                .ancestors()
                .filter(|n| {
                    is_operator(n.kind())
                        || matches!(n.kind(), K::LET_STATEMENT | K::TABULAR_SOURCE)
                })
                .last()
        })
        .map(|n| crate::syntax_util::range(&n).start())
        .fold(at, rowan::TextSize::min)
}

/// The ranges of the unknown operators that parsed whole: no error node in
/// them and every bracket closed (`summarzie count()`, not `summarzie
/// count(`). The syntax error that follows one is what its mistyped name
/// caused, so its "did you mean" stays ([`quiet_after_the_error`]).
fn whole_unknown_operators(nodes: &[SyntaxNode], lines: &LineIndex) -> Vec<Range> {
    nodes
        .iter()
        .filter(|n| n.kind() == K::UNKNOWN_OPERATOR)
        .filter(|n| {
            let mut depth = 0_i64;
            let mut broken = false;
            for element in n.descendants_with_tokens() {
                match element.kind() {
                    K::ERROR => broken = true,
                    K::L_PAREN | K::L_BRACKET | K::L_BRACE => depth += 1,
                    K::R_PAREN | K::R_BRACKET | K::R_BRACE => depth -= 1,
                    _ => {}
                }
            }
            !broken && depth == 0
        })
        .map(|n| range_of(lines, n.text_range()))
        .collect()
}

/// Broken input must not get noisier: past the syntax error, and in the
/// operator that holds it, the parser's recovery has made nodes of fragments
/// (`| summ` is an unknown operator, a half-typed word a table), so only the
/// findings that end before `boundary` (and before the error) are kept with
/// the error (the first diagnostic), and the unknown operators in `whole`
/// that end before the error.
fn quiet_after_the_error(
    diagnostics: &mut Vec<Diagnostic>,
    boundary: opentide_core::Position,
    whole: &[Range],
) {
    let key = |p: opentide_core::Position| (p.line, p.character);
    let Some(error) = diagnostics.first().map(|d| d.range.start) else {
        return;
    };
    let boundary = if key(error) < key(boundary) {
        error
    } else {
        boundary
    };
    let mut first = true;
    diagnostics.retain(|d| {
        // A mistyped operator name (`| summarzie count() by a`) is why the
        // query does not parse: its "did you mean" stays, as on the old
        // engine, when the operator parsed whole before the error.
        let explains = d.code == codes::KQL_UNKNOWN_OPERATOR
            && key(d.range.end) <= key(error)
            && whole.contains(&d.range);
        let keep = first || explains || key(d.range.end) <= key(boundary);
        first = false;
        keep
    });
}

/// When a `datetime(` the typed-literal check explains (its value and `)`
/// not on one line) comes before the syntax error, the explanation joins the
/// error's message, once: it says more than the error, and the quieting would
/// drop it as a second finding in the broken operator (the old engine gave it
/// where its tree held the call, which this tree does more often).
fn with_typed_literal_hint(diagnostics: &mut Vec<Diagnostic>) {
    let key = |p: opentide_core::Position| (p.line, p.character);
    let Some(at) = diagnostics.first().map(|e| key(e.range.start)) else {
        return;
    };
    // The last hint that starts before the error: the unclosed `datetime(`
    // the error is in or comes after (`datetime(2024-01-01` and `)` on the
    // next line).
    let Some(index) = diagnostics
        .iter()
        .enumerate()
        .skip(1)
        .filter(|(_, d)| d.code == codes::KQL_PARSE_ERROR && key(d.range.start) <= at)
        .max_by_key(|(_, d)| key(d.range.start))
        .map(|(i, _)| i)
    else {
        return;
    };
    let hint = diagnostics.remove(index);
    diagnostics[0].message = format!("{}; {}", diagnostics[0].message, hint.message);
}

thread_local! {
    /// The column passes this thread ran: what the memo's test counts.
    static COLUMN_PASSES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// The last text [`columns`] ran on, the catalog it ran against, and the
    /// pass.
    static LAST_COLUMNS: std::cell::RefCell<Option<(String, CatalogRef, Rc<schema::Analysis>)>> =
        const { std::cell::RefCell::new(None) };
}

/// How many column passes this thread has run (not counting memo hits).
#[cfg(test)]
pub(crate) fn column_passes() -> u64 {
    COLUMN_PASSES.with(std::cell::Cell::get)
}

/// The column pass alone (`opentide_kql::columns`, a column's hover), on the
/// memoised parse, and itself memoised for the last text and catalog: hover
/// asks for it at each offset of the same text, and on a query of 30 nested
/// `join`s 25 hovers took 10 s in a debug build, one pass each (#1424). The
/// memo holds the catalog it ran against (a profile's bundled one, or a
/// workspace's with declared columns, which `Catalog::for_workspace` keeps
/// while the declarations stay the same) and compares it by identity: held,
/// its address cannot be reused by another catalog.
pub(crate) fn columns(source: &str, catalog: &CatalogRef) -> Rc<schema::Analysis> {
    if let Some(hit) = LAST_COLUMNS.with(|last| {
        last.borrow()
            .as_ref()
            .filter(|(text, held, _)| text == source && same_catalog(held, catalog))
            .map(|(_, _, analysis)| Rc::clone(analysis))
    }) {
        return hit;
    }
    let parsed = parse_once(source);
    let root = SyntaxNode::new_root(parsed.green);
    COLUMN_PASSES.with(|n| n.set(n.get() + 1));
    let analysis = Rc::new(schema::new_tree::analyze(
        &root,
        source,
        &LineIndex::new(source),
        catalog,
        parsed.errors.is_empty(),
    ));
    LAST_COLUMNS.with(|last| {
        *last.borrow_mut() = Some((source.to_owned(), catalog.clone(), Rc::clone(&analysis)));
    });
    analysis
}

/// The columns the rows hold after `input`, the query up to a `|`: what the
/// pipeline still open at its end returns. `None` where no pipeline reaches
/// the end. The parse is not memoised: `input` is a part of the editor's
/// text, whose own parse the memo keeps.
pub(crate) fn schema_after(input: &str, catalog: &Catalog) -> Option<schema::Schema> {
    let input = input.trim_end();
    let root = SyntaxNode::new_root(parse(input).green);
    let end = crate::lexer::lex_kql(input)
        .iter()
        .rev()
        .find(|l| !matches!(K::from_raw(l.kind), K::WHITESPACE | K::COMMENT))
        .map(|l| usize::from(l.range.end()))?;
    schema::new_tree::analyze(&root, input, &LineIndex::new(input), catalog, false)
        .pipelines
        .into_iter()
        .filter(|p| p.span.end >= end)
        // The innermost: `T | join (U | project A` continues the inner one.
        .max_by_key(|p| p.span.start)
        .map(|mut p| p.stages.pop().map_or(p.source, |stage| stage.output))
}

/// The same catalog: the same static, or the same `Arc`.
fn same_catalog(a: &CatalogRef, b: &CatalogRef) -> bool {
    match (a, b) {
        (CatalogRef::Bundled(a), CatalogRef::Bundled(b)) => std::ptr::eq(*a, *b),
        (CatalogRef::Declared(a), CatalogRef::Declared(b)) => std::sync::Arc::ptr_eq(a, b),
        _ => false,
    }
}

/// The tabular expressions of the query and the subqueries of its `fork`,
/// `partition`, `mv-apply` and `facet`, in source order, as the performance
/// checks read them; none in a query that does not parse
/// (`clean`), whose operators recovery may have made of fragments: broken
/// input gets no performance hint (the text-based scope checks still run).
fn pipelines(nodes: &[SyntaxNode], clean: bool) -> Vec<perf::Pipeline> {
    if !clean {
        return Vec::new();
    }
    // Where the rows' order is read. A `where` that asks for it can't move.
    let ordered: Vec<ByteSpan> = nodes
        .iter()
        .filter(|node| node.kind() == K::FUNCTION_CALL)
        .filter(|node| {
            with_ast(node, |call: ast::FunctionCall| call.name())
                .flatten()
                .is_some_and(|name| perf::reads_row_order(name_text(&name)))
        })
        .map(span)
        .collect();
    // The operators that read their pipeline's rows as its source gives them,
    // where they hold a subquery. A pipeline comes before its subqueries.
    let mut first: HashSet<rowan::TextRange> = HashSet::new();
    let mut out = Vec::new();
    for node in nodes {
        let (operators, place) = if let Some(expr) = ast::TabularExpression::cast(node.clone()) {
            (expr.tabular_operators(), perf::Place::Query)
        } else if let Some(subquery) = ast::Subquery::cast(node.clone()) {
            let of_source = node
                .ancestors()
                .skip(1)
                .find(|n| ast::TabularOperator::can_cast(n.kind()))
                .is_some_and(|operator| first.contains(&operator.text_range()));
            let place = perf::Place::Subquery { of_source };
            (subquery.tabular_operators(), place)
        } else {
            continue;
        };
        let mut ops = Vec::new();
        for op in operators {
            let kind = op.syntax().kind();
            if ops.is_empty()
                && place.of_source()
                && matches!(
                    kind,
                    K::FORK_OPERATOR
                        | K::PARTITION_OPERATOR
                        | K::MV_APPLY_OPERATOR
                        | K::FACET_OPERATOR
                )
            {
                first.insert(op.syntax().text_range());
            }
            let at = span(op.syntax());
            let next = ordered.partition_point(|call| call.start < at.start);
            ops.push(perf::Op {
                kind: legacy_kind(kind),
                span: at,
                ordered: ordered.get(next).is_some_and(|call| call.start < at.end),
            });
        }
        // Read only for a filter that is late: most queries have none.
        let late = ops
            .iter()
            .position(|op| perf::is_filter(op.kind))
            .filter(|at| *at > 0 && place.of_source())
            .and_then(|at| {
                let mut again =
                    opentide_parse::ast::support::children::<ast::TabularOperator>(node);
                Some(perf::Late {
                    passes: again
                        .by_ref()
                        .take(at)
                        .map(|op| perf::Passes::of(&op))
                        .collect(),
                    reads: perf::Reads::of(again.next()?.syntax()),
                })
            });
        out.push(perf::Pipeline {
            span: span(node),
            place,
            ops,
            late,
        });
    }
    out
}

/// Whether the query has a node of `kind`.
fn holds(nodes: &[SyntaxNode], kind: K) -> bool {
    nodes.iter().any(|node| node.kind() == kind)
}

/// Whether `name`, written at `node`, is the key of a `partition` around it:
/// `partition by Account { SigninLogs | where Identity == toscalar(Account) }`
/// reads the partition's value, not a table.
fn is_partition_key(node: &SyntaxNode, name: &str) -> bool {
    node.ancestors()
        .filter_map(ast::PartitionOperator::cast)
        .filter_map(|partition| partition.column())
        .any(|key| crate::schema::unquote_name(key.text()) == name)
}

/// The HIR (`opentide_kql::lower`): the `let`s, the first source, and every
/// operator with its text, in source order; a control command alone.
pub(crate) fn lower(root: &SyntaxNode, source: &str) -> Hir {
    // Walked lazily: a control command ends the walk at its node.
    lower_nodes(root.descendants(), source)
}

/// [`lower`] of a tree's nodes in preorder.
fn lower_nodes<N: std::borrow::Borrow<SyntaxNode>>(
    nodes: impl IntoIterator<Item = N>,
    source: &str,
) -> Hir {
    let mut lets = Vec::new();
    let mut source_name = String::new();
    let mut operators = Vec::new();
    for node in nodes {
        let node = node.borrow();
        match node.kind() {
            K::LET_STATEMENT => {
                let Some(statement) = ast::LetStatement::cast(node.clone()) else {
                    continue;
                };
                let name = statement
                    .name()
                    .map(|t| name_text(&t).to_owned())
                    .unwrap_or_default();
                // The value is the statement's one child node (`LetStatement` in
                // `kql.ungram`); recovery can put an error node there instead.
                let value = node
                    .first_child()
                    .map(|v| text(source, &v).to_owned())
                    .unwrap_or_default();
                lets.push((name, value));
            }
            K::CONTROL_COMMAND => {
                let name = with_ast(node, |c: ast::ControlCommand| c.name())
                    .flatten()
                    .map(|t| t.text().to_owned())
                    .unwrap_or_default();
                return Hir::ControlCommand { name };
            }
            K::TABULAR_SOURCE if source_name.is_empty() => {
                text(source, node).trim().clone_into(&mut source_name);
            }
            kind if is_operator(kind) => {
                let name = if kind == K::KEYWORD_OPERATOR {
                    // Its first token is its name (`KeywordOperator` in `kql.ungram`).
                    crate::syntax_util::tokens(node)
                        .next()
                        .map_or_else(|| "unknown".to_owned(), |t| t.text().to_owned())
                } else {
                    legacy_kind(kind)
                        .trim_end_matches("_operator")
                        .replace('_', "-")
                };
                operators.push(HirOp {
                    name,
                    args: text(source, node).to_owned(),
                });
            }
            _ => {}
        }
    }
    if source_name.is_empty() && operators.is_empty() && lets.is_empty() {
        Hir::Empty
    } else {
        Hir::Query {
            lets,
            source: source_name,
            operators,
        }
    }
}

/// The range of a node or token, at least one byte wide.
fn range_of(lines: &LineIndex, range: rowan::TextRange) -> Range {
    let start = usize::from(range.start());
    lines.range(ByteSpan::new(
        start,
        usize::from(range.end()).max(start + 1),
    ))
}

/// Runs `read` on `node` as the typed node `N`; `None` when it is not one.
fn with_ast<N: AstNode<Language = Lang>, T>(
    node: &SyntaxNode,
    read: impl FnOnce(N) -> T,
) -> Option<T> {
    N::cast(node.clone()).map(read)
}

/// `expected a, b, or c` of a set of kinds.
fn expected_phrase(error: &SyntaxError) -> Option<String> {
    let mut names: Vec<String> = Vec::new();
    for kind in error.expected.iter() {
        let name = K::from_raw(kind).describe();
        if !names.contains(&name) {
            names.push(name);
        }
    }
    let (last, rest) = names.split_last()?;
    Some(if rest.is_empty() {
        last.clone()
    } else {
        format!("{}, or {last}", rest.join(", "))
    })
}

/// The tokens a syntax error is placed on, met in document order: the first
/// significant one from the error's end on, and the last significant one.
#[derive(Default)]
struct ErrorTokens {
    next: Option<rowan::TextRange>,
    last: Option<rowan::TextRange>,
}

impl ErrorTokens {
    fn see(&mut self, token: &SyntaxToken, at: rowan::TextSize) {
        if matches!(token.kind(), K::WHITESPACE | K::COMMENT) {
            return;
        }
        let range = token.text_range();
        if self.next.is_none() && range.start() >= at {
            self.next = Some(range);
        }
        self.last = Some(range);
    }
}

/// The one syntax error the old engine reported, with what the parser
/// expected: at the token the error stands before.
fn syntax_error(lines: &LineIndex, tokens: &ErrorTokens, error: &SyntaxError) -> Diagnostic {
    let mut message = format!("KQL syntax error: {}", error.message);
    if !error.says_expected
        && let Some(expected) = expected_phrase(error)
    {
        message.push_str(&format!("; expected {expected}"));
    }
    let at = error.gap.end();
    // The first significant token from `at` on, from the walk: rowan's
    // `token_at_offset` and `next_token` recurse once per tree level. Past the
    // last token, the error is on that token (not `last_token`, which stops
    // at an empty last node): an empty range at the end of the text, often a
    // blank line, is not visible in an editor.
    let range = tokens
        .next
        .or(tokens.last)
        .unwrap_or_else(|| rowan::TextRange::empty(at));
    Diagnostic::error(codes::KQL_PARSE_ERROR, message, range_of(lines, range))
}

/// `.show tables`: reported once.
fn control_commands(nodes: &[SyntaxNode], lines: &LineIndex, out: &mut Vec<Diagnostic>) {
    if let Some(command) = nodes
        .iter()
        .find(|n| ast::ControlCommand::can_cast(n.kind()))
        .and_then(|n| ast::ControlCommand::cast(n.clone()))
    {
        let name = command
            .name()
            .map_or_else(|| ".".into(), |t| t.text().to_owned());
        out.push(Diagnostic::error(
            codes::KQL_CONTROL_COMMAND_UNSUPPORTED,
            format!("KQL control command '.{name}' is not valid in detections"),
            range_of(lines, command.syntax().text_range()),
        ));
    }
}

/// Unknown operators, and `render`.
fn operators(
    nodes: &[SyntaxNode],
    lines: &LineIndex,
    catalog: &Catalog,
    out: &mut Vec<Diagnostic>,
) {
    for node in nodes {
        match node.kind() {
            K::UNKNOWN_OPERATOR => {
                let name = with_ast(node, |o: ast::UnknownOperator| o.name())
                    .flatten()
                    .map(|t| t.text().to_owned())
                    .unwrap_or_default();
                if catalog.operator(&name).is_some() {
                    continue;
                }
                // The word a fix replaces: `Project-Away`, whose name the
                // lexer reads as `Project` (its hyphenated keywords are lower
                // case), is replaced whole, so it is the word looked up.
                let word = hyphenated_word(node, &name);
                let range = range_of(lines, node.text_range());
                let what = format!("unknown tabular operator '{word}'");
                if let Some(meant) = catalog.operator_in_other_case(&word) {
                    out.push(in_other_case(
                        codes::KQL_UNKNOWN_OPERATOR,
                        what,
                        meant,
                        range,
                    ));
                } else {
                    let mut d = Diagnostic::error(codes::KQL_UNKNOWN_OPERATOR, what, range);
                    if let Some(s) =
                        suggest::closest(&word, catalog.operators.iter().map(|o| o.name.as_str()))
                    {
                        d = d.with_suggestion(s);
                    }
                    out.push(d);
                }
            }
            K::RENDER_OPERATOR => out.push(Diagnostic::warning(
                codes::KQL_RENDER_NOT_VALID,
                "`render` is not valid in detection queries",
                range_of(lines, node.text_range()),
            )),
            _ => {}
        }
    }
}

/// The operator word an unknown operator `node` starts with: its `name`,
/// with the `-part`s written directly after it (`Project-Away`), as an
/// editor's fix replaces it.
fn hyphenated_word(node: &SyntaxNode, name: &str) -> String {
    let text = node.text().to_string();
    let Some(rest) = text.trim_start().strip_prefix(name) else {
        return name.to_owned();
    };
    let tail = rest
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '-'))
        .next()
        .unwrap_or_default();
    format!("{name}{}", tail.trim_end_matches('-'))
}

/// An error for a built-in name written in another case (`WHERE`,
/// `ToLower`): KQL's names are case-sensitive, so Kusto does not find it
/// (#3405). `meant` is the name's own spelling, offered as the fix.
fn in_other_case(code: &'static str, what: String, meant: &str, range: Range) -> Diagnostic {
    Diagnostic::error(
        code,
        format!("{what}; KQL names are case-sensitive: did you mean '{meant}'?"),
        range,
    )
    .with_suggestion(meant.to_string())
}

/// Names bound by `let` or `declare query_parameters` anywhere in the query.
fn let_names(nodes: &[SyntaxNode]) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    let mut add = |name: Option<SyntaxToken>| {
        if let Some(name) = name {
            names.insert(name_text(&name).to_owned());
        }
    };
    // One walk over the nodes: a second one, for the parameters alone, cost
    // every query (#1646).
    for node in nodes {
        match node.kind() {
            K::LET_STATEMENT => add(with_ast(node, |s: ast::LetStatement| s.name()).flatten()),
            K::QUERY_PARAMETERS_STATEMENT => {
                if let Some(statement) = ast::QueryParametersStatement::cast(node.clone()) {
                    statement.parameters().for_each(|p| add(p.name()));
                }
            }
            _ => {}
        }
    }
    names
}

/// Calls: typed literals written as calls, plugins, deprecated and
/// misspelled functions.
fn functions(
    nodes: &[SyntaxNode],
    lines: &LineIndex,
    catalog: &Catalog,
    lets: &BTreeSet<String>,
    out: &mut Vec<Diagnostic>,
) {
    for call in nodes
        .iter()
        .filter(|n| ast::FunctionCall::can_cast(n.kind()))
        .filter_map(|n| ast::FunctionCall::cast(n.clone()))
    {
        let node = call.syntax();
        let Some(name_token) = call.name() else {
            continue;
        };
        let name = name_text(&name_token).to_owned();
        let name_range = range_of(lines, name_token.text_range());
        if name == "typeof" && name_token.kind() == K::IDENT {
            for argument in node.children().filter(|a| a.kind() == K::NAME_REF) {
                if let Some(type_token) = argument.first_token() {
                    type_name(&type_token, lines, out);
                }
            }
        }
        let parent = node.parent();
        // `evaluate plugin(...)`: the call is the operator's `plugin`.
        let is_plugin = parent
            .as_ref()
            .is_some_and(|p| ast::EvaluateOperator::can_cast(p.kind()));
        let function = catalog.function(&name);
        if parent
            .as_ref()
            .is_some_and(|p| ast::QualifiedTable::can_cast(p.kind()))
        {
            // A scope of a table in another database (`cluster("c")`,
            // `database("d")`, `workspace("w")`, `app("a")`), not a function.
        } else if lets.contains(&name) {
            // A function the query declares with `let`.
        } else if !is_plugin
            && name_token.kind() == K::IDENT
            && TYPED_LITERAL_TYPES.contains(&name.as_str())
        {
            out.push(Diagnostic::error(
                codes::KQL_PARSE_ERROR,
                format!(
                    "'{name}(' starts a typed literal: write the value and ')' on the same line, directly after '{name}'"
                ),
                range_of(lines, node.text_range()),
            ));
        } else if is_plugin {
            if catalog.plugin(&name).is_some() {
            } else if let Some(meant) = catalog.plugin_in_other_case(&name) {
                out.push(in_other_case(
                    codes::KQL_UNKNOWN_FUNCTION,
                    format!("unknown evaluate plugin '{name}'"),
                    meant,
                    name_range,
                ));
            } else {
                let mut d = Diagnostic::error(
                    codes::KQL_UNKNOWN_FUNCTION,
                    format!("unknown evaluate plugin '{name}'"),
                    name_range,
                );
                if let Some(s) =
                    suggest::closest(&name, catalog.plugins.iter().map(|p| p.name.as_str()))
                {
                    d = d.with_suggestion(s);
                }
                out.push(d);
            }
        } else if let Some(replacement) = function.and_then(|f| f.deprecated.as_ref()) {
            out.push(
                Diagnostic::warning(
                    codes::KQL_DEPRECATED_FUNCTION,
                    format!("'{name}' is deprecated; use {replacement}()"),
                    name_range,
                )
                .with_suggestion(replacement.clone()),
            );
        } else if function.is_none() && catalog.unavailable_function(&name).is_some() {
            // A workspace can save a function of its own under the name, declared as a
            // log source like any workspace function: then the call is that one's.
            if !declares_exactly(catalog, &name) {
                out.push(Diagnostic::warning(
                    codes::KQL_FUNCTION_UNAVAILABLE,
                    format!(
                        "'{name}' is a Microsoft Defender advanced hunting function, which a \
                         Microsoft Sentinel workspace does not have"
                    ),
                    name_range,
                ));
            }
        } else if function.is_none()
            && catalog.operator(&name).is_none()
            && !declares_exactly(catalog, &name)
        {
            unknown_function(&name, name_range, catalog, out);
        }
    }
}

/// A call of `name`, which is neither a function the catalog has, an operator,
/// nor a function the workspace declares: an error when it is a built-in in
/// another case, or a likely typo of one.
fn unknown_function(name: &str, name_range: Range, catalog: &Catalog, out: &mut Vec<Diagnostic>) {
    // A built-in written in another case (`ToLower`, `TAKE_ANY`, `DATETIME(`):
    // KQL's names are case-sensitive (#3405).
    if let Some(meant) = catalog.function_in_other_case(name) {
        out.push(in_other_case(
            codes::KQL_UNKNOWN_FUNCTION,
            format!("unknown function '{name}'"),
            meant,
            name_range,
        ));
        return;
    }
    // Only a likely typo of a known function: within two edits. The distance
    // is at least the difference in length, and at least the characters one
    // has that the other lacks: a name too far by either is not measured.
    let length = name.chars().count();
    if let Some(suggestion) = suggest::best(
        name,
        catalog
            .functions
            .iter()
            .filter(|f| f.deprecated.is_none())
            .map(|f| f.name.as_str())
            .filter(|f| f.chars().count().abs_diff(length) <= 2)
            .filter(|f| suggest::bag_distance(f, name).is_none_or(|d| d <= 2))
            .filter(|f| (1..=2).contains(&strsim::levenshtein(f, name))),
    ) {
        out.push(
            Diagnostic::error(
                codes::KQL_UNKNOWN_FUNCTION,
                format!("unknown function '{name}'"),
                name_range,
            )
            .with_suggestion(suggestion),
        );
    }
}

/// The legacy spellings of scalar operators (`containscs`, `notcontains`).
fn scalar_operators(
    nodes: &[SyntaxNode],
    lines: &LineIndex,
    catalog: &Catalog,
    out: &mut Vec<Diagnostic>,
) {
    for node in nodes
        .iter()
        .filter(|n| matches!(n.kind(), K::COMPARISON_EXPR | K::IN_EXPR | K::BETWEEN_EXPR))
    {
        for token in node
            .children_with_tokens()
            .filter_map(NodeOrToken::into_token)
        {
            if matches!(token.kind(), K::WHITESPACE | K::COMMENT) {
                continue;
            }
            let text = token.text();
            if let Some(replacement) = catalog
                .scalar_operator(text)
                .and_then(|op| op.deprecated.as_ref())
            {
                out.push(
                    Diagnostic::warning(
                        codes::KQL_DEPRECATED_OPERATOR,
                        format!("'{text}' is a legacy spelling; use {replacement}"),
                        range_of(lines, token.text_range()),
                    )
                    .with_suggestion(replacement.clone()),
                );
            }
        }
    }
}

/// The type names `typeof(…)` takes, in a call (`typeof(long)`, read with
/// the other calls in [`functions`]) and after `mv-expand … to` (`to
/// typeof(string)`): Kusto's semantic check rejects any other (KS160), its
/// case included (`typeof(STRING)`, #3441). Its parser takes any name there,
/// so the parser does too. The parser checks a type a column or parameter
/// declares ([`crate::parser::reserved::is_type`]): a second finding there
/// would join its syntax error's message.
fn mv_expand_types(nodes: &[SyntaxNode], lines: &LineIndex, out: &mut Vec<Diagnostic>) {
    // The type nodes are in `nodes` already: reading their children from
    // every item would make them again (#3441's allocations).
    for name in nodes
        .iter()
        .filter(|n| n.kind() == K::TYPE)
        .filter(|n| n.parent().is_some_and(|p| p.kind() == K::MV_EXPAND_ITEM))
        .flat_map(SyntaxNode::children_with_tokens)
        .filter_map(NodeOrToken::into_token)
        .filter(|t| t.kind() == K::IDENT)
    {
        type_name(&name, lines, out);
    }
}

/// An error for `name` in `typeof(name)` unless it is one of Kusto's type
/// names, with the name suggested when only its case differs.
fn type_name(name: &SyntaxToken, lines: &LineIndex, out: &mut Vec<Diagnostic>) {
    let text = name.text();
    if text == "dynamic" || crate::parser::reserved::is_type(text, true) {
        return;
    }
    let lower = text.to_ascii_lowercase();
    let message = format!("`{text}` is not a type");
    let range = range_of(lines, name.text_range());
    out.push(
        if lower == "dynamic" || crate::parser::reserved::is_type(&lower, true) {
            in_other_case(codes::KQL_PARSE_ERROR, message, &lower, range)
        } else {
            Diagnostic::error(codes::KQL_PARSE_ERROR, message, range)
        },
    );
}

/// Parameters of a function definition that take a table, `(T:(x:string))`
/// or `(T:(*))`: inside the body their names are tables.
fn tabular_parameters(definition: &ast::FunctionDefinition) -> BTreeSet<String> {
    definition
        .parameters()
        .filter(|p| p.r#type().and_then(|t| t.table_type()).is_some())
        .filter_map(|p| p.name().map(|t| name_text(&t).to_owned()))
        .collect()
}

/// Every parameter of the function definitions a set was read in, by the
/// definition's index: read once for each, and only for a table in a set.
type SetParameters = std::cell::RefCell<BTreeMap<usize, BTreeSet<String>>>;

/// Whether `name`, read as a table at `index`, is a parameter of a function
/// around it that stands in a set. A scalar parameter names no table, but may
/// stand where a set takes one: `X in (names)` (#5200).
fn is_parameter_in_a_set(
    nodes: &[SyntaxNode],
    walk: &ScopeWalk,
    index: usize,
    name: &str,
    read: &SetParameters,
) -> bool {
    in_a_set(nodes, walk, index)
        && std::iter::successors(walk.parent(index), |&above| walk.parent(above))
            .filter_map(|above| Some((above, nodes.get(above)?)))
            .filter(|(_, node)| node.kind() == K::FUNCTION_DEFINITION)
            .any(|(above, node)| {
                let mut read = read.borrow_mut();
                let names = read.entry(above).or_insert_with(|| {
                    with_ast(node, |d: ast::FunctionDefinition| {
                        d.parameters()
                            .filter_map(|p| Some(name_text(&p.name()?).to_owned()))
                            .collect()
                    })
                    .unwrap_or_default()
                });
                names.contains(name)
            })
}

/// Whether the table at `index` is read inside a set, `in (…)`.
fn in_a_set(nodes: &[SyntaxNode], walk: &ScopeWalk, index: usize) -> bool {
    std::iter::successors(walk.parent(index), |&above| walk.parent(above))
        .filter_map(|above| nodes.get(above))
        .take_while(|above| above.kind() != K::FUNCTION_DEFINITION)
        .any(|above| above.kind() == K::EXPRESSION_LIST)
}

/// Whether a `union` has `isfuzzy=true`.
fn is_fuzzy_union(union: &ast::UnionOperator) -> bool {
    #[cfg(test)]
    tests::count_union_read();
    union.operator_options().any(|option| {
        let name = option.name().map(|t| t.text().to_ascii_lowercase());
        let value = option
            .value()
            .map(|v| v.syntax().text().to_string().to_ascii_lowercase());
        name.as_deref() == Some("isfuzzy") && value.as_deref() == Some("true")
    })
}

/// One walk of the tree under `root` (ADR 0014 §5a), on
/// [`opentide_parse::walk::Walk`]: each element and its depth to `visit`, in
/// preorder, and the nodes kept, each with its depth beside it.
///
/// Proved (#2671): the depths are a [`preorder`], the nodes' depths along
/// the walk of `root` (`lemma_node_depths_preorder`): [`Walked`]'s type
/// invariant, so [`walked_scopes`] on it is `Some`.
#[verus_spec(r =>
    requires
        forall|g: F, e: &rowan::SyntaxElement<L>, d: usize| call_requires(g, (e, d)),
)]
fn walk_nodes<L: rowan::Language, F: FnMut(&rowan::SyntaxElement<L>, usize)>(
    root: &rowan::SyntaxNode<L>,
    visit: &mut F,
) -> Walked<rowan::SyntaxNode<L>> {
    let mut nodes: Vec<rowan::SyntaxNode<L>> = Vec::new();
    let mut depths: Vec<usize> = Vec::new();
    let mut walk = Walk::new(root);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            walk.whole() == wpreorder(
                shape(NodeOrToken::Node(*root)),
                path(NodeOrToken::Node(*root)),
                0,
            ),
            nodes@.len() == depths@.len(),
            depths@.len() == node_depths(walk.visited()).len(),
            forall|i: int|
                0 <= i < depths@.len() ==> #[trigger] depths@[i] as nat == node_depths(
                    walk.visited(),
                )[i],
            forall|g: F, e: &rowan::SyntaxElement<L>, d: usize| call_requires(g, (e, d)),
        invariant_except_break
            walk.inv(),
        ensures
            walk.visited() == walk.whole(),
        decreases walk.whole().len() - walk.visited().len(),
    ))]
    loop {
        proof! {
            walk.lemma_visited_prefix();
        }
        proof_decl! { let ghost seen = walk.visited(); }
        match walk.next() {
            None => break,
            Some((element, depth)) => {
                proof_decl! { let ghost nd = node_depths(seen); }
                proof! {
                    axiom_rowan_shape(element);
                    assert(walk.visited().drop_last() =~= seen);
                    assert(walk.visited().last() == entry(element, depth));
                }
                visit(&element, depth);
                if let NodeOrToken::Node(node) = element {
                    nodes.push(node);
                    depths.push(depth);
                    proof! {
                        assert(node_depths(walk.visited()) =~= nd.push(depth as nat));
                    };
                } else {
                    proof! {
                        assert(node_depths(walk.visited()) =~= nd);
                    };
                }
            }
        }
    }
    proof! {
        let t = shape(NodeOrToken::Node(*root));
        axiom_rowan_shape(NodeOrToken::Node(*root));
        lemma_node_depths_preorder(t, path(NodeOrToken::Node(*root)));
        let nd = node_depths(wpreorder(t, path(NodeOrToken::Node(*root)), 0));
        assert forall|i: int| 0 <= i < depths@.len() implies #[trigger] depths@[i] as int <= if i
            == 0 {
            0
        } else {
            depths@[i - 1] + 1
        } by {
            if i > 0 {
                assert(depths@[i - 1] as nat == nd[i - 1]);
            }
        }
    }
    Walked { nodes, depths }
}

/// The nodes of `analyze`'s walk, in preorder, each with its depth. Built
/// by [`walk_nodes`] alone: its type invariant is that the depths are a
/// [`preorder`], one per node.
#[verus_verify(reject_recursive_types(N))]
pub(crate) struct Walked<N> {
    nodes: Vec<N>,
    depths: Vec<usize>,
}

#[verus_verify]
impl<N> Walked<N> {
    /// The nodes, in preorder.
    pub(crate) fn nodes(&self) -> &[N] {
        self.nodes.as_slice()
    }
}

/// The tables' scopes of a walk ([`scope_walk`]), and each node's layer:
/// `layer` of the node (a function definition's tabular parameters), or no
/// list at all when `any` is false (no node can open one).
///
/// Proved (#2671): `Some` for every walk, on its depths: they are a
/// preorder and `opens` is one per node or empty ([`Walked`]'s invariant),
/// so [`ScopeWalk`]'s parents, functions over each node and `union`s to read
/// hold for every tree.
#[verus_spec(r =>
    requires
        forall|g: F, n: &N| call_requires(g, (n,)),
    ensures
        r.0 is Some,
        r.0 matches Some(w) ==> w.depths() == walked.depths(),
        r.1@.len() == if any { walked.depths().len() } else { 0 },
        // Each node's layer is an answer of `layer` for that node, and a node opens a scope
        // exactly when it has one.
        forall|i: int|
            0 <= i < r.1@.len() ==> answers::<N, T, F>(walked.node_seq()[i], #[trigger] r.1@[i]),
        r.0 matches Some(w) ==> w.opens() == Seq::new(
            walked.depths().len(),
            |i: int| any && r.1@[i] is Some,
        ),
)]
pub(crate) fn walked_scopes<N, T, F: FnMut(&N) -> Option<T>>(
    walked: &Walked<N>,
    any: bool,
    layer: &mut F,
) -> (Option<ScopeWalk>, Vec<Option<T>>) {
    proof! {
        use_type_invariant(walked);
    }
    let len = walked.nodes.len();
    let mut params: Vec<Option<T>> = Vec::new();
    let mut opens: Vec<bool> = Vec::new();
    if any {
        params = Vec::with_capacity(len);
        opens = Vec::with_capacity(len);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= len,
                len == walked.nodes@.len(),
                params@.len() == i,
                opens@.len() == i,
                forall|g: F, n: &N| call_requires(g, (n,)),
                forall|k: int|
                    0 <= k < i ==> answers::<N, T, F>(walked.nodes@[k], #[trigger] params@[k]),
                forall|k: int| 0 <= k < i ==> opens@[k] == (#[trigger] params@[k] is Some),
            decreases len - i,
        ))]
        while i < len {
            proof_decl! { let ghost before = *layer; }
            let p = layer(&walked.nodes[i]);
            proof! {
                assert(call_ensures(before, (&walked.nodes@[i as int],), p));
                assert(answers::<N, T, F>(walked.nodes@[i as int], p));
            }
            opens.push(p.is_some());
            params.push(p);
            i += 1;
        }
    }
    let walk = scope_walk(walked.depths.as_slice(), opens.as_slice());
    proof! {
        assert(opens_of(opens@, len as nat) =~= Seq::new(len as nat, |i: int| any && params@[i] is Some));
    }
    (walk, params)
}

#[verus_verify]
impl ScopeWalk {
    /// Node `i`'s parent: `None` at the top, and past the last node.
    ///
    /// Proved (#2671): the true parent, the last node before `i` one level
    /// up (the old `debug_assert` that the depths are a preorder is
    /// [`scope_walk`]'s `None`).
    #[verus_spec(r =>
        ensures
            i < self.depths().len() ==> match r {
                Some(j) => is_ancestor(self.depths(), j as int, i as int) && self.depths()[j as int]
                    + 1 == self.depths()[i as int],
                None => self.depths()[i as int] == 0,
            },
    )]
    pub(crate) fn parent(&self, i: usize) -> Option<usize> {
        proof! {
            use_type_invariant(self);
        }
        if i < self.cells.len() {
            proof! {
                assert(firsts(self.cells@)[i as int] == self.cells@[i as int].0);
            }
            self.cells[i].0
        } else {
            None
        }
    }

    /// The function definitions over node `i` that add a layer, innermost
    /// first; none past the last node.
    ///
    /// Proved (#2671): exactly the ancestors of `i` that add a layer, so a
    /// name binds in `i`'s scope when it is a `let` or a tabular parameter of
    /// one of them, as the copy-per-scope version read it (#1424).
    #[verus_spec(r =>
        ensures
            i < self.depths().len() ==> forall|j: usize|
                #[trigger] r@.contains(j) <==> (j < self.depths().len() && self.opens()[j as int]
                    && is_ancestor(self.depths(), j as int, i as int)),
    )]
    pub(crate) fn functions_over(&self, i: usize) -> Vec<usize> {
        proof! {
            use_type_invariant(self);
        }
        let mut out: Vec<usize> = Vec::new();
        if i >= self.cells.len() {
            return out;
        }
        proof_decl! { let ghost start = seconds(self.cells@)[i as int] as int; }
        proof_decl! { let ghost below = firsts(self.layers@); }
        proof_decl! { let ghost node = seconds(self.layers@); }
        proof_decl! { let ghost mut seen: Seq<int> = Seq::empty(); }
        let mut at = self.cells[i].1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                below == firsts(self.layers@),
                node == seconds(self.layers@),
                below.len() == node.len(),
                forall|l: int| 1 <= l < below.len() ==> #[trigger] below[l] < l,
                at < below.len(),
                out@.len() == seen.len(),
                forall|k: int|
                    0 <= k < seen.len() ==> 1 <= #[trigger] seen[k] < below.len() && out@[k]
                        == node[seen[k]],
                forall|l: int|
                    1 <= l < below.len() ==> (#[trigger] in_chain(below, start, l) <==> (in_chain(
                        below,
                        at as int,
                        l,
                    ) || seen.contains(l))),
            decreases at,
        ))]
        while at != 0 {
            proof_decl! { let ghost was = seen; }
            proof! {
                seen = seen.push(at as int);
                assert(seen[was.len() as int] == at);
                assert forall|k: int| 0 <= k < was.len() implies #[trigger] seen[k] == was[k] by {}
                assert forall|l: int| 1 <= l < below.len() implies #[trigger] seen.contains(l) == (
                was.contains(l) || l == at) by {
                    if was.contains(l) {
                        let k = choose|k: int| 0 <= k < was.len() && was[k] == l;
                        assert(seen[k] == l);
                    }
                    if seen.contains(l) && l != at {
                        let k = choose|k: int| 0 <= k < seen.len() && seen[k] == l;
                        assert(k != was.len());
                        assert(was[k] == l);
                    }
                }
                assert forall|l: int| 1 <= l < below.len() && l != at implies #[trigger] in_chain(
                    below,
                    at as int,
                    l,
                ) == in_chain(below, below[at as int] as int, l) by {}
            }
            out.push(self.layers[at].1);
            at = self.layers[at].0;
        }
        proof! {
            let ds = self.depths@;
            let opens = self.opens@;
            assert forall|j: usize| #[trigger]
                out@.contains(j) <==> (j < ds.len() && opens[j as int] && is_ancestor(
                    ds,
                    j as int,
                    i as int,
                )) by {
                if out@.contains(j) {
                    let k = choose|k: int| 0 <= k < out@.len() && out@[k] == j;
                    let l = seen[k];
                    assert(seen.contains(l));
                    assert(in_chain(below, start, l));
                    assert(node[l] == j);
                    assert(below[l] < l);
                    assert(seconds(self.cells@)[i as int] as int == start);
                }
                if j < ds.len() && opens[j as int] && is_ancestor(ds, j as int, i as int) {
                    let l = choose|l: int| 1 <= l < below.len() && #[trigger] node[l] == j as int;
                    assert(seconds(self.cells@)[i as int] as int == start);
                    assert(in_chain(below, start, l));
                    assert(!in_chain(below, 0, l));
                    assert(seen.contains(l));
                    let k = choose|k: int| 0 <= k < seen.len() && seen[k] == l;
                    assert(out@[k] == node[seen[k]]);
                    assert(out@[k] == j);
                }
            }
        }
        out
    }

    /// The `union`s whose options the table references read, by index, each
    /// once and in order: the parents of the nodes `is_table` marks that
    /// `is_union` marks.
    ///
    /// Proved (#2671): strictly increasing, so each `union`'s options are
    /// read at most once (#2402), and exactly those parents.
    #[verus_spec(r =>
        ensures
            forall|a: int, b: int| 0 <= a < b < r@.len() ==> r@[a] < r@[b],
            forall|p: usize| #[trigger]
                r@.contains(p) <==> (p < is_union@.len() && is_union@[p as int] && exists|i: int|
                    0 <= i < self.depths().len() && i < is_table@.len() && #[trigger] is_table@[i]
                        && self.parents()[i] == Some(p)),
    )]
    pub(crate) fn unions_to_read(&self, is_union: &[bool], is_table: &[bool]) -> Vec<usize> {
        proof! {
            use_type_invariant(self);
        }
        let len = self.cells.len();
        let mut asked: Vec<bool> = Vec::with_capacity(len);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                len == firsts(self.cells@).len(),
                asked@.len() <= len,
                forall|p: int| 0 <= p < asked@.len() ==> !#[trigger] asked@[p],
            decreases len - asked@.len(),
        ))]
        while asked.len() < len {
            asked.push(false);
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                len == firsts(self.cells@).len(),
                len == self.depths@.len(),
                asked@.len() == len,
                0 <= i <= len,
                forall|k: int|
                    0 <= k < len ==> match #[trigger] firsts(self.cells@)[k] {
                        Some(j) => j < k,
                        None => true,
                    },
                forall|p: int|
                    0 <= p < len ==> (#[trigger] asked@[p] <==> (p < is_union@.len()
                        && is_union@[p] && exists|k: int|
                        0 <= k < i && k < is_table@.len() && #[trigger] is_table@[k]
                            && firsts(self.cells@)[k] == Some(p as usize))),
            decreases len - i,
        ))]
        while i < len {
            // `len` for no parent: no union's index.
            let p = match self.cells[i].0 {
                Some(p) => p,
                None => len,
            };
            if p < len && i < is_table.len() && is_table[i] && p < is_union.len() && is_union[p] {
                asked.set(p, true);
            }
            i += 1;
        }
        let mut out: Vec<usize> = Vec::new();
        let mut p = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                asked@.len() == len,
                0 <= p <= len,
                forall|a: int, b: int| 0 <= a < b < out@.len() ==> out@[a] < out@[b],
                forall|a: int| 0 <= a < out@.len() ==> #[trigger] out@[a] < p,
                forall|q: usize| #[trigger]
                    out@.contains(q) <==> (q < p && asked@[q as int]),
            decreases len - p,
        ))]
        while p < len {
            if asked[p] {
                proof_decl! { let ghost was = out@; }
                out.push(p);
                proof! {
                    assert forall|q: usize| #[trigger]
                        out@.contains(q) <==> (q < p + 1 && asked@[q as int]) by {
                        if q == p {
                            assert(out@[was.len() as int] == p);
                        }
                        if was.contains(q) {
                            let k = choose|k: int| 0 <= k < was.len() && was[k] == q;
                            assert(out@[k] == was[k]);
                        }
                        if out@.contains(q) && q != p {
                            let k = choose|k: int| 0 <= k < out@.len() && out@[k] == q;
                            assert(k < was.len());
                        }
                    }
                };
            }
            p += 1;
        }
        out
    }
}

/// The scopes of a walk's nodes: each node's parent, and the layers of the
/// functions over it. Built by [`scope_walk`] alone, which proves
/// [`scopes_hold`] of it.
#[verus_verify]
pub(crate) struct ScopeWalk {
    /// Each node's parent, by index (`None` at the top), and the innermost layer over it: 0 (no
    /// function's), or a layer. One list: the throughput budgets count each allocation.
    cells: Vec<(Option<usize>, usize)>,
    /// Each layer's layer below and its function definition, by index; layer 0, the query's
    /// own, is its own and has none (0).
    layers: Vec<(usize, usize)>,
    /// The depths the walk read.
    #[cfg(verus_keep_ghost_body)]
    depths: Ghost<Seq<usize>>,
    /// Which nodes add a layer.
    #[cfg(verus_keep_ghost_body)]
    opens: Ghost<Seq<bool>>,
}

/// The node at depth `depth - 1` on the path to the node before `index`: up the parents from
/// that node, one level a step, so the steps of a whole walk add up to its length.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::needless_else,
        reason = "ghost: the `else` arm holds a proof alone"
    )
)]
#[verus_spec(r =>
    with
        Tracked(path): Tracked<Ghost<Seq<usize>>>
    requires
        0 < index < depths@.len(),
        1 <= depth <= path@.len(),
        cells@.len() == index,
        path@.len() == depths@[index - 1] + 1,
        path@[path@.len() - 1] == index - 1,
        forall|d: int|
            0 <= d < path@.len() ==> (#[trigger] path@[d]) < index && depths@[path@[d] as int] == d,
        forall|k: int|
            0 < k < path@.len() ==> firsts(cells@)[#[trigger] path@[k] as int] == Some(
                path@[k - 1],
            ),
    ensures
        r == path@[depth - 1],
)]
fn parent_up(
    depths: &[usize],
    cells: &[(Option<usize>, usize)],
    index: usize,
    depth: usize,
) -> usize {
    proof_decl! { let ghost path = path@; }
    let mut j = index - 1;
    proof_decl! { let ghost mut m: int = path.len() - 1; }
    proof! {
        assert(path[m] < index);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < index < depths@.len(),
            1 <= depth <= path.len(),
            cells@.len() == index,
            depth - 1 <= m < path.len(),
            j == path[m],
            forall|d: int|
                0 <= d < path.len() ==> (#[trigger] path[d]) < index && depths@[path[d] as int]
                    == d,
            forall|k: int|
                0 < k < path.len() ==> firsts(cells@)[#[trigger] path[k] as int] == Some(
                    path[k - 1],
                ),
        decreases m,
    ))]
    while depths[j] >= depth {
        proof! {
            assert(depths@[path[m] as int] == m);
            assert(firsts(cells@)[path[m] as int] == Some(path[m - 1]));
            assert(firsts(cells@)[j as int] == cells@[j as int].0);
            assert(path[m - 1] < index);
        }
        if let Some(p) = cells[j].0 {
            j = p;
            proof! {
                m = m - 1;
            }
        } else {
            proof! {
                assert(false);
            }
        }
    }
    proof! {
        assert(depths@[path[m] as int] == m);
    }
    j
}

/// The scopes of the nodes whose depths are `depths` (a walk's, in
/// preorder) and of which `opens` add a layer (none when it is empty);
/// `None` when the depths are not a preorder (no walk gives one) or the two
/// lengths differ.
///
/// Proved (#2671): `Some` exactly for a preorder, and then [`scopes_hold`]:
/// each node's parent is its true parent (the replaced `debug_assert`), and
/// the chain of layers from its scope down to 0 holds exactly the layers of
/// the functions over it.
#[expect(
    clippy::too_many_lines,
    reason = "one loop and the proof steps between its lines"
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::needless_else,
        reason = "ghost: the `else` arm holds a proof alone"
    )
)]
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        r is Some <==> ((opens@.len() == 0 || depths@.len() == opens@.len()) && preorder(depths@)),
        r matches Some(w) ==> w.depths() == depths@ && w.opens() == opens_of(opens@, depths@.len()),
)]
pub(crate) fn scope_walk(depths: &[usize], opens: &[bool]) -> Option<ScopeWalk> {
    // The pairs' views stay folded: the loop reads the plain sequences. `hide` is a header,
    // so it comes first in the body, and `proof!` cannot hold it.
    verus_exec_expr! { {
        hide(firsts);
        hide(seconds);
    } };
    if !opens.is_empty() && depths.len() != opens.len() {
        return None;
    }
    proof_decl! { let ghost ds = depths@; }
    proof_decl! { let ghost os = opens_of(opens@, depths@.len()); }
    // Two lists, the first sized once: the throughput budgets count each call into the
    // allocator. The path to the node before this one is ghost: a node's parent is found up the
    // parents from the node before it.
    let mut cells: Vec<(Option<usize>, usize)> = Vec::with_capacity(depths.len());
    let mut layers: Vec<(usize, usize)> = Vec::new();
    layers.push((0, 0));
    let mut open: Vec<(usize, usize)> = Vec::new();
    proof_decl! { let ghost mut path: Seq<usize> = Seq::empty(); }
    let mut index = 0;
    proof! {
        reveal(layers_ok);
        reveal(parents_ok);
        reveal(scopes_ok);
        reveal(path_ok);
        reveal(open_ok);
        reveal(open_complete);
        assert(layers@[0] == (0usize, 0usize));
        lemma_push_pair(Seq::<(usize, usize)>::empty(), (0usize, 0usize));
        assert(Seq::<(usize, usize)>::empty().push((0usize, 0usize)) =~= layers@);
        assert(layers@.len() == 1);
        assert(firsts(layers@) =~= seq![0usize] && seconds(layers@) =~= seq![0usize] && firsts(
            cells@,
        ) =~= Seq::<Option<usize>>::empty() && seconds(cells@) =~= Seq::<usize>::empty()) by {
            reveal(firsts);
            reveal(seconds);
        }
    }
    // The lists' halves, as plain sequences the proof reads.
    proof_decl! { let ghost mut pv: Seq<Option<usize>> = firsts(cells@); }
    proof_decl! { let ghost mut sv: Seq<usize> = seconds(cells@); }
    proof_decl! { let ghost mut bv: Seq<usize> = firsts(layers@); }
    proof_decl! { let ghost mut nv: Seq<usize> = seconds(layers@); }
    proof! {
        assert(chain_ok(pv, path, 0)) by {
            reveal(chain_ok);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ds == depths@,
            pv == firsts(cells@),
            sv == seconds(cells@),
            bv == firsts(layers@),
            nv == seconds(layers@),
            cells@.len() == index,
            layers@.len() == bv.len(),
            os == opens_of(opens@, depths@.len()),
            opens@.len() == 0 || opens@.len() == ds.len(),
            frame(ds, os, index as int, pv, sv, bv, nv, path),
            open_ok(ds, index as int, bv, nv, open@),
            open_complete(ds, os, index as int, nv, open@, any_depth()),
            index > 0 ==> ds[0] == 0,
            chain_ok(pv, path, index as int),
            forall|i: int| 1 <= i < index ==> #[trigger] ds[i] <= ds[i - 1] + 1,
        decreases depths@.len() - index,
    ))]
    while index < depths.len() {
        let depth = depths[index];
        let deeper = if index == 0 {
            depth > 0
        } else {
            depth > depths[index - 1] && depth - depths[index - 1] > 1
        };
        if deeper {
            // A node two levels below the one before it: not a preorder.
            proof! {
                if index > 0 {
                    assert(!(ds[index as int] as int <= ds[index - 1] + 1));
                }
            }
            return None;
        }
        proof! {
            lemma_complete_under(ds, os, index as int, nv, open@, depth as int);
        }
        // The functions over the last node that are not over this one.
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ds == depths@,
                pv == firsts(cells@),
                sv == seconds(cells@),
                bv == firsts(layers@),
                nv == seconds(layers@),
                cells@.len() == index,
                layers@.len() == bv.len(),
                index < ds.len(),
                depth == ds[index as int],
                frame(ds, os, index as int, pv, sv, bv, nv, path),
                open_ok(ds, index as int, bv, nv, open@),
                open_complete(ds, os, index as int, nv, open@, depth as int),
                chain_ok(pv, path, index as int),
            decreases open@.len(),
        ))]
        while !open.is_empty() && open[open.len() - 1].0 >= depth {
            proof_decl! { let ghost before = open@; }
            open.pop();
            proof! {
                lemma_pop(ds, os, index as int, bv, nv, before, depth as int);
                assert(open@ =~= before.drop_last());
            }
        }
        proof_decl! { let ghost path0 = path; }
        proof_decl! { let ghost cells0 = cells@; }
        proof_decl! { let ghost parent0 = pv; }
        proof_decl! { let ghost scope0 = sv; }

        proof! {
            lemma_path_levels(ds, index as int, path);
            lemma_chain_open(pv, path, index as int);
        }
        let up = if depth == 0 {
            None
        } else {
            proof_with! { Tracked(Ghost(path)) }
            let parent = parent_up(depths, cells.as_slice(), index, depth);
            Some(parent)
        };
        let here = if open.is_empty() {
            0
        } else {
            open[open.len() - 1].1
        };
        cells.push((up, here));
        proof! {
            lemma_push_pair(cells0, (up, here));
            pv = parent0.push(up);
            sv = scope0.push(here);
            path = path0.take(depth as int).push(index);
            let i = index as int;
            if depth > 0 {
                assert(up == Some(path0[depth - 1]));
            }
            lemma_step_tree(ds, i, parent0, path0);
            lemma_step_open(ds, os, i, bv, nv, open@);
            lemma_step_scope(ds, i, scope0, bv, nv, here);
            reveal(open_ok);
            lemma_step_chain(parent0, path0, path, index, depth as int, up);
        }
        let opens_here = !opens.is_empty() && opens[index];
        proof! {
            assert(opens_here == os[index as int]);
        }
        if opens_here {
            proof_decl! { let ghost layers0 = layers@; }
            proof_decl! { let ghost below0 = bv; }
            proof_decl! { let ghost node0 = nv; }
            proof_decl! { let ghost open0 = open@; }
            layers.push((here, index));
            let layer = layers.len() - 1;
            open.push((depth, layer));
            proof! {
                lemma_push_pair(layers0, (here, index));
                bv = below0.push(here);
                nv = node0.push(index);
                lemma_add_layer(ds, os, index as int, sv, below0, node0, open0);
            }
        } else {
            proof! {
                lemma_no_layer(ds, os, index as int, bv, nv, open@);
            }
        }
        index += 1;
    }
    proof! {
        lemma_finish(ds, os, pv, sv, bv, nv, path);
        assert forall|i: int| 0 <= i < ds.len() implies #[trigger] ds[i] as int <= if i == 0 {
            0
        } else {
            ds[i - 1] + 1
        } by {
            if i > 0 {
                assert(ds[i] <= ds[i - 1] + 1);
            }
        }
    }
    proof_with! { depths: Ghost(depths@), opens: Ghost(os) }
    let walk = ScopeWalk { cells, layers };
    Some(walk)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

impl<N> Walked<N> {
    /// One depth per node, and the depths a preorder.
    #[verifier::type_invariant]
    spec fn holds(self) -> bool {
        self.nodes@.len() == self.depths@.len() && preorder(self.depths@)
    }

    /// The depths, one per node.
    pub(crate) closed spec fn depths(self) -> Seq<usize> {
        self.depths@
    }

    /// The nodes the walk holds, in preorder.
    pub(crate) closed spec fn node_seq(self) -> Seq<N> {
        self.nodes@
    }
}

/// Whether `answer` is one `layer` can give for `node`, in some state of the
/// closure: what it keeps between two calls is its own.
#[verifier::prophetic]
pub(crate) open spec fn answers<N, T, F: FnMut(&N) -> Option<T>>(
    node: N,
    answer: Option<T>,
) -> bool {
    exists|layer: F| call_ensures(layer, (&node,), answer)
}

/// Depths of a preorder: the first node at the top, each next one at most
/// one level below the one before it.
pub(crate) open spec fn preorder(ds: Seq<usize>) -> bool {
    forall|i: int|
        0 <= i < ds.len() ==> #[trigger] ds[i] as int <= if i == 0 {
            0
        } else {
            ds[i - 1] + 1
        }
}

/// Node `j` is `i` or above it: every node after `j`, up to `i`, is deeper.
pub(crate) open spec fn covers(ds: Seq<usize>, j: int, i: int) -> bool {
    0 <= j <= i < ds.len() && forall|k: int| j < k <= i ==> ds[j] < #[trigger] ds[k]
}

/// Node `j` is an ancestor of node `i`.
pub(crate) open spec fn is_ancestor(ds: Seq<usize>, j: int, i: int) -> bool {
    j < i && covers(ds, j, i)
}

/// Layer `l` is on the way down from layer `at` to layer 0.
pub(crate) open spec fn in_chain(below: Seq<usize>, at: int, l: int) -> bool
    decreases at,
{
    if at == l {
        true
    } else if at <= 0 || at >= below.len() || below[at] >= at {
        false
    } else {
        in_chain(below, below[at] as int, l)
    }
}

/// The first of each pair.
pub(crate) open spec fn firsts<A, B>(s: Seq<(A, B)>) -> Seq<A> {
    s.map_values(|p: (A, B)| p.0)
}

/// The second of each pair.
pub(crate) open spec fn seconds<A, B>(s: Seq<(A, B)>) -> Seq<B> {
    s.map_values(|p: (A, B)| p.1)
}

/// A pair pushed pushes each of its halves.
proof fn lemma_push_pair<A, B>(s: Seq<(A, B)>, x: (A, B))
    ensures
        firsts(s.push(x)) == firsts(s).push(x.0),
        seconds(s.push(x)) == seconds(s).push(x.1),
{
    assert(firsts(s.push(x)) =~= firsts(s).push(x.0));
    assert(seconds(s.push(x)) =~= seconds(s).push(x.1));
}

/// What a walk of the nodes whose depths are `ds` holds: each node's parent,
/// and the layers of names over it. A function definition with tabular
/// parameters (`opens`) adds a layer over the scope it is in, for the nodes
/// below it; each layer holds its own parameters only, and links to the
/// layer below (#1424).
pub(crate) open spec fn scopes_hold(
    ds: Seq<usize>,
    opens: Seq<bool>,
    parent: Seq<Option<usize>>,
    scope: Seq<usize>,
    below: Seq<usize>,
    node: Seq<usize>,
) -> bool {
    &&& opens.len() == ds.len() && parent.len() == ds.len() && scope.len() == ds.len()
    &&& below.len() == node.len() && below.len() >= 1 && below[0] == 0
    &&& forall|l: int|
        1 <= l < below.len() ==> (#[trigger] below[l]) < l && node[l] < ds.len()
            && opens[node[l] as int]
    &&& forall|j: int|
        0 <= j < ds.len() && #[trigger] opens[j] ==> exists|l: int|
            1 <= l < below.len() && #[trigger] node[l] == j
    &&& forall|i: int|
        0 <= i < ds.len() ==> match #[trigger] parent[i] {
            Some(j) => is_ancestor(ds, j as int, i) && ds[j as int] + 1 == ds[i],
            None => ds[i] == 0,
        }
    &&& forall|i: int| 0 <= i < ds.len() ==> (#[trigger] scope[i]) < below.len()
    &&& forall|i: int, l: int|
        0 <= i < ds.len() && 1 <= l < below.len() ==> (in_chain(
            below,
            #[trigger] scope[i] as int,
            l,
        ) <==> is_ancestor(ds, #[trigger] node[l] as int, i))
}

impl ScopeWalk {
    /// What the walk holds.
    #[verifier::type_invariant]
    spec fn holds(self) -> bool {
        scopes_hold(
            self.depths@,
            self.opens@,
            firsts(self.cells@),
            seconds(self.cells@),
            firsts(self.layers@),
            seconds(self.layers@),
        )
    }

    /// The depths the walk read.
    pub(crate) closed spec fn depths(self) -> Seq<usize> {
        self.depths@
    }

    /// Which nodes add a layer.
    pub(crate) closed spec fn opens(self) -> Seq<bool> {
        self.opens@
    }

    /// Each node's parent.
    pub(crate) closed spec fn parents(self) -> Seq<Option<usize>> {
        firsts(self.cells@)
    }
}

/// The chain from a layer with one more layer added is the chain it was.
proof fn lemma_chain_push(below: Seq<usize>, x: usize, at: int, l: int)
    requires
        0 <= at < below.len(),
    ensures
        in_chain(below.push(x), at, l) == in_chain(below, at, l),
    decreases at,
{
    if at != l && at > 0 && below[at] < at {
        lemma_chain_push(below, x, below[at] as int, l);
    }
}

/// A chain only goes down: every layer on it is at most where it starts.
proof fn lemma_chain_down(below: Seq<usize>, at: int, l: int)
    requires
        in_chain(below, at, l),
    ensures
        l <= at,
    decreases at,
{
    if at != l {
        lemma_chain_down(below, below[at] as int, l);
    }
}

/// The chain from the top of `open` holds exactly layer 0 and the layers on
/// `open`.
proof fn lemma_chain_of_open(below: Seq<usize>, open: Seq<(usize, usize)>, l: int)
    requires
        forall|t: int| 0 <= t < open.len() ==> 1 <= (#[trigger] open[t]).1 < below.len(),
        open.len() > 0 ==> below[open[0].1 as int] == 0,
        forall|t: int, u: int|
            0 <= t && u == t + 1 && u < open.len() ==> #[trigger] below[open[u].1 as int] == (
            #[trigger] open[t]).1,
        forall|t: int, u: int|
            0 <= t < u < open.len() ==> (#[trigger] open[t]).1 < (#[trigger] open[u]).1,
        0 <= l,
    ensures
        in_chain(
            below,
            if open.len() == 0 {
                0
            } else {
                open.last().1 as int
            },
            l,
        ) == (l == 0 || exists|t: int| 0 <= t < open.len() && (#[trigger] open[t]).1 == l),
    decreases open.len(),
{
    if open.len() > 0 {
        let init = open.drop_last();
        assert forall|t: int| 0 <= t < init.len() implies #[trigger] init[t] == open[t] by {}
        assert forall|t: int, u: int|
            0 <= t && u == t + 1 && u < init.len() implies #[trigger] below[init[u].1 as int] == (
        #[trigger] init[t]).1 by {
            assert(init[u] == open[u] && init[t] == open[t]);
        }
        if init.len() > 0 {
            assert(init[0] == open[0]);
        }
        assert forall|t: int, u: int| 0 <= t < u < init.len() implies (#[trigger] init[t]).1 < (
        #[trigger] init[u]).1 by {
            assert(init[t] == open[t] && init[u] == open[u]);
        }
        lemma_chain_of_open(below, init, l);
        let top = open.last().1 as int;
        if l != top {
            if open.len() == 1 {
                assert(below[top] == 0);
                assert(in_chain(below, 0, l) == (l == 0));
            } else {
                assert(open[open.len() - 2] == init.last());
                assert(below[open[open.len() - 1].1 as int] == open[open.len() - 2].1);
                assert(below[top] == init.last().1);
                assert(init.last().1 < top);
            }
            if exists|t: int| 0 <= t < open.len() && (#[trigger] open[t]).1 == l {
                let t = choose|t: int| 0 <= t < open.len() && (#[trigger] open[t]).1 == l;
                assert(init[t] == open[t]);
            }
            if exists|t: int| 0 <= t < init.len() && (#[trigger] init[t]).1 == l {
                let t = choose|t: int| 0 <= t < init.len() && (#[trigger] init[t]).1 == l;
                assert(open[t] == init[t]);
            }
        } else {
            assert(open[open.len() - 1].1 == l);
        }
    }
}

/// The layers after the nodes before `index`: each over a lower one, for a
/// function before it that opens one, in walk order; one for each.
#[verifier::opaque]
spec fn layers_ok(
    ds: Seq<usize>,
    opens: Seq<bool>,
    index: int,
    below: Seq<usize>,
    node: Seq<usize>,
) -> bool {
    &&& forall|l: int|
        1 <= l < below.len() ==> (#[trigger] below[l]) < l && 0 <= node[l] < index
            && opens[node[l] as int]
    &&& forall|l: int, m: int| 1 <= l < m < below.len() ==> #[trigger] node[l] < #[trigger] node[m]
    &&& forall|j: int|
        0 <= j < index && #[trigger] opens[j] ==> exists|l: int|
            1 <= l < below.len() && #[trigger] node[l] == j
}

/// The parents of the nodes before `index`.
#[verifier::opaque]
spec fn parents_ok(ds: Seq<usize>, index: int, parent: Seq<Option<usize>>) -> bool {
    forall|i: int|
        0 <= i < index ==> match #[trigger] parent[i] {
            Some(j) => is_ancestor(ds, j as int, i) && ds[j as int] + 1 == ds[i],
            None => ds[i] == 0,
        }
}

/// The scopes of the nodes before `index`: the chain from each holds the
/// layers of the functions over it.
#[verifier::opaque]
spec fn scopes_ok(
    ds: Seq<usize>,
    index: int,
    scope: Seq<usize>,
    below: Seq<usize>,
    node: Seq<usize>,
) -> bool {
    &&& forall|i: int| 0 <= i < index ==> (#[trigger] scope[i]) < below.len()
    &&& forall|i: int, l: int|
        0 <= i < index && 1 <= l < below.len() ==> (in_chain(below, #[trigger] scope[i] as int, l)
            <==> is_ancestor(ds, #[trigger] node[l] as int, i))
}

/// The path to the node before `index`: its ancestors at each depth, and
/// itself.
#[verifier::opaque]
spec fn path_ok(ds: Seq<usize>, index: int, path: Seq<usize>) -> bool {
    forall|d: int|
        0 <= d < path.len() ==> (#[trigger] path[d]) < index && ds[path[d] as int] == d && covers(
            ds,
            path[d] as int,
            index - 1,
        )
}

/// The open layers, outermost first: (the depth of the function, its layer),
/// each function over or at the node before `index`.
#[verifier::opaque]
spec fn open_ok(
    ds: Seq<usize>,
    index: int,
    below: Seq<usize>,
    node: Seq<usize>,
    open: Seq<(usize, usize)>,
) -> bool {
    &&& forall|t: int|
        0 <= t < open.len() ==> 1 <= (#[trigger] open[t]).1 < below.len() && open[t].0
            == ds[node[open[t].1 as int] as int] && covers(
            ds,
            node[open[t].1 as int] as int,
            index - 1,
        )
    &&& open.len() > 0 ==> below[open[0].1 as int] == 0
    &&& forall|t: int, u: int|
        0 <= t && u == t + 1 && u < open.len() ==> #[trigger] below[open[u].1 as int] == (
        #[trigger] open[t]).1
    &&& forall|t: int, u: int|
        0 <= t < u < open.len() ==> (#[trigger] open[t]).1 < (#[trigger] open[u]).1
}

/// Every function that opens a layer over or at the node before `index`, and
/// is less deep than `bound`, is on `open`.
#[verifier::opaque]
spec fn open_complete(
    ds: Seq<usize>,
    opens: Seq<bool>,
    index: int,
    node: Seq<usize>,
    open: Seq<(usize, usize)>,
    bound: int,
) -> bool {
    forall|j: int|
        0 <= j < index && #[trigger] opens[j] && covers(ds, j, index - 1) && ds[j] < bound
            ==> exists|t: int| 0 <= t < open.len() && node[(#[trigger] open[t]).1 as int] == j
}

/// What holds of the walk after the nodes before `index`, but the open
/// layers.
spec fn frame(
    ds: Seq<usize>,
    opens: Seq<bool>,
    index: int,
    parent: Seq<Option<usize>>,
    scope: Seq<usize>,
    below: Seq<usize>,
    node: Seq<usize>,
    path: Seq<usize>,
) -> bool {
    &&& 0 <= index <= ds.len() && opens.len() == ds.len()
    &&& parent.len() == index && scope.len() == index
    &&& below.len() == node.len() && below.len() >= 1 && below[0] == 0
    &&& path.len() == if index == 0 {
        0
    } else {
        ds[index - 1] + 1
    }
    &&& layers_ok(ds, opens, index, below, node)
    &&& parents_ok(ds, index, parent)
    &&& scopes_ok(ds, index, scope, below, node)
    &&& path_ok(ds, index, path)
}

/// No depth reaches this bound: `open_complete` with it holds every function.
spec fn any_depth() -> int {
    usize::MAX as int + 1
}

/// Popping a function no deeper than `depth` keeps the open layers and every
/// function less deep than `depth`.
proof fn lemma_pop(
    ds: Seq<usize>,
    opens: Seq<bool>,
    index: int,
    below: Seq<usize>,
    node: Seq<usize>,
    open: Seq<(usize, usize)>,
    depth: int,
)
    requires
        open.len() > 0,
        open.last().0 >= depth,
        open_ok(ds, index, below, node, open),
        open_complete(ds, opens, index, node, open, depth),
    ensures
        open_ok(ds, index, below, node, open.drop_last()),
        open_complete(ds, opens, index, node, open.drop_last(), depth),
{
    reveal(open_ok);
    reveal(open_complete);
    let init = open.drop_last();
    assert forall|t: int| 0 <= t < init.len() implies #[trigger] init[t] == open[t] by {}
    assert forall|t: int, u: int|
        0 <= t && u == t + 1 && u < init.len() implies #[trigger] below[init[u].1 as int] == (
    #[trigger] init[t]).1 by {
        assert(init[u] == open[u] && init[t] == open[t]);
    }
    assert forall|t: int, u: int| 0 <= t < u < init.len() implies (#[trigger] init[t]).1 < (
    #[trigger] init[u]).1 by {
        assert(init[u] == open[u] && init[t] == open[t]);
    }
    assert forall|j: int|
        0 <= j < index && #[trigger] opens[j] && covers(ds, j, index - 1) && ds[j]
            < depth implies exists|t: int|
        0 <= t < init.len() && node[(#[trigger] init[t]).1 as int] == j by {
        let t = choose|t: int| 0 <= t < open.len() && node[(#[trigger] open[t]).1 as int] == j;
        assert(t != open.len() - 1);
        assert(init[t] == open[t]);
    }
}

/// `open_complete` for a lower bound.
proof fn lemma_complete_under(
    ds: Seq<usize>,
    opens: Seq<bool>,
    index: int,
    node: Seq<usize>,
    open: Seq<(usize, usize)>,
    depth: int,
)
    requires
        open_complete(ds, opens, index, node, open, any_depth()),
        depth <= any_depth(),
    ensures
        open_complete(ds, opens, index, node, open, depth),
{
    reveal(open_complete);
}

/// One node's parent and path.
proof fn lemma_step_tree(ds: Seq<usize>, index: int, parent: Seq<Option<usize>>, path: Seq<usize>)
    requires
        0 <= index < ds.len(),
        index <= usize::MAX,
        parent.len() == index,
        path.len() == if index == 0 {
            0
        } else {
            ds[index - 1] + 1
        },
        ds[index] <= path.len(),
        parents_ok(ds, index, parent),
        path_ok(ds, index, path),
    ensures
        parents_ok(
            ds,
            index + 1,
            parent.push(
                if ds[index] == 0 {
                    None
                } else {
                    Some(path[ds[index] - 1])
                },
            ),
        ),
        path_ok(ds, index + 1, path.take(ds[index] as int).push(index as usize)),
{
    reveal(parents_ok);
    reveal(path_ok);
    let depth = ds[index] as int;
    let up = if depth == 0 {
        None
    } else {
        Some(path[depth - 1])
    };
    let p2 = parent.push(up);
    if depth > 0 {
        let j = path[depth - 1] as int;
        assert(covers(ds, j, index - 1));
        assert forall|k: int| j < k <= index implies ds[j] < #[trigger] ds[k] by {}
    }
    assert forall|i: int| 0 <= i < index + 1 implies match #[trigger] p2[i] {
        Some(j) => is_ancestor(ds, j as int, i) && ds[j as int] + 1 == ds[i],
        None => ds[i] == 0,
    } by {
        if i < index {
            assert(p2[i] == parent[i]);
        }
    }
    let q = path.take(depth).push(index as usize);
    assert forall|d: int| 0 <= d < q.len() implies (#[trigger] q[d]) < index + 1 && ds[q[d] as int]
        == d && covers(ds, q[d] as int, index) by {
        if d < depth {
            assert(q[d] == path[d]);
            let j = path[d] as int;
            assert(covers(ds, j, index - 1));
            assert forall|k: int| j < k <= index implies ds[j] < #[trigger] ds[k] by {}
        } else {
            assert(q[d] == index);
        }
    }
}

/// The open layers left after the pops are over this node, every function
/// over it is on them, and the chain from their top holds exactly the layers
/// of the functions over it.
proof fn lemma_step_open(
    ds: Seq<usize>,
    opens: Seq<bool>,
    index: int,
    below: Seq<usize>,
    node: Seq<usize>,
    open: Seq<(usize, usize)>,
)
    requires
        0 <= index < ds.len(),
        opens.len() == ds.len(),
        below.len() == node.len(),
        below.len() >= 1,
        layers_ok(ds, opens, index, below, node),
        open_ok(ds, index, below, node, open),
        open_complete(ds, opens, index, node, open, ds[index] as int),
        open.len() > 0 ==> open.last().0 < ds[index],
    ensures
        open_ok(ds, index + 1, below, node, open),
        forall|j: int|
            0 <= j < index && #[trigger] opens[j] && covers(ds, j, index) ==> exists|t: int|
                0 <= t < open.len() && node[(#[trigger] open[t]).1 as int] == j,
        ({
            let here = if open.len() == 0 {
                0
            } else {
                open.last().1 as int
            };
            &&& here < below.len()
            &&& forall|l: int|
                1 <= l < below.len() ==> (in_chain(below, here, l) <==> is_ancestor(
                    ds,
                    #[trigger] node[l] as int,
                    index,
                ))
        }),
{
    reveal(layers_ok);
    reveal(open_ok);
    reveal(open_complete);
    let depth = ds[index] as int;
    // Less deep than this node, all of them: the top is, and depths rise.
    assert forall|t: int| 0 <= t < open.len() implies (#[trigger] open[t]).0 < depth by {
        let last = open.len() - 1;
        if t < last {
            let a = node[open[t].1 as int] as int;
            let b = node[open[last].1 as int] as int;
            assert(open[t].1 < open[last].1);
            assert(a < b);
            assert(covers(ds, a, index - 1));
            assert(covers(ds, b, index - 1));
            assert(ds[a] < ds[b]);
        }
    }
    assert forall|t: int| 0 <= t < open.len() implies covers(
        ds,
        node[(#[trigger] open[t]).1 as int] as int,
        index,
    ) by {
        let j = node[open[t].1 as int] as int;
        assert(covers(ds, j, index - 1));
        assert forall|k: int| j < k <= index implies ds[j] < #[trigger] ds[k] by {}
    }
    assert forall|j: int|
        0 <= j < index && #[trigger] opens[j] && covers(ds, j, index) implies exists|t: int|
        0 <= t < open.len() && node[(#[trigger] open[t]).1 as int] == j by {
        assert(covers(ds, j, index - 1));
        assert(ds[j] < ds[index]);
    }
    let here = if open.len() == 0 {
        0
    } else {
        open.last().1 as int
    };
    if open.len() > 0 {
        assert(open[open.len() - 1].1 < below.len());
    }
    assert forall|l: int| 1 <= l < below.len() implies (in_chain(below, here, l) <==> is_ancestor(
        ds,
        #[trigger] node[l] as int,
        index,
    )) by {
        lemma_chain_of_open(below, open, l);
        assert(below[l] < l);
        if is_ancestor(ds, node[l] as int, index) {
            let j = node[l] as int;
            let t = choose|t: int| 0 <= t < open.len() && node[(#[trigger] open[t]).1 as int] == j;
            let m = open[t].1 as int;
            if m < l {
                assert(node[m] < node[l]);
            } else if l < m {
                assert(node[l] < node[m]);
            }
        }
        if exists|t: int| 0 <= t < open.len() && (#[trigger] open[t]).1 == l {
            let t = choose|t: int| 0 <= t < open.len() && (#[trigger] open[t]).1 == l;
            assert(covers(ds, node[l] as int, index));
        }
    }
}

/// This node's scope.
proof fn lemma_step_scope(
    ds: Seq<usize>,
    index: int,
    scope: Seq<usize>,
    below: Seq<usize>,
    node: Seq<usize>,
    here: usize,
)
    requires
        scope.len() == index,
        scopes_ok(ds, index, scope, below, node),
        here < below.len(),
        forall|l: int|
            1 <= l < below.len() ==> (in_chain(below, here as int, l) <==> is_ancestor(
                ds,
                #[trigger] node[l] as int,
                index,
            )),
    ensures
        scopes_ok(ds, index + 1, scope.push(here), below, node),
{
    reveal(scopes_ok);
    let s2 = scope.push(here);
    assert forall|i: int| 0 <= i < index implies #[trigger] s2[i] == scope[i] by {}
    assert(s2[index] == here);
}

/// A function definition that opens a layer: the layer, over this node's
/// scope, and on `open`.
proof fn lemma_add_layer(
    ds: Seq<usize>,
    opens: Seq<bool>,
    index: int,
    scope: Seq<usize>,
    below: Seq<usize>,
    node: Seq<usize>,
    open: Seq<(usize, usize)>,
)
    requires
        0 <= index < ds.len(),
        index <= usize::MAX,
        opens.len() == ds.len(),
        opens[index],
        below.len() == node.len(),
        1 <= below.len() < usize::MAX,
        scope.len() == index + 1,
        layers_ok(ds, opens, index, below, node),
        scopes_ok(ds, index + 1, scope, below, node),
        open_ok(ds, index + 1, below, node, open),
        forall|j: int|
            0 <= j < index && #[trigger] opens[j] && covers(ds, j, index) ==> exists|t: int|
                0 <= t < open.len() && node[(#[trigger] open[t]).1 as int] == j,
        open.len() > 0 ==> open.last().1 < below.len(),
    ensures
        ({
            let here = if open.len() == 0 {
                0usize
            } else {
                open.last().1
            };
            let layer = below.len() as usize;
            let below2 = below.push(here);
            let node2 = node.push(index as usize);
            let open2 = open.push((ds[index], layer));
            &&& layers_ok(ds, opens, index + 1, below2, node2)
            &&& scopes_ok(ds, index + 1, scope, below2, node2)
            &&& open_ok(ds, index + 1, below2, node2, open2)
            &&& open_complete(ds, opens, index + 1, node2, open2, any_depth())
        }),
{
    reveal(layers_ok);
    reveal(scopes_ok);
    reveal(open_ok);
    reveal(open_complete);
    let here = if open.len() == 0 {
        0usize
    } else {
        open.last().1
    };
    let big = below.len() as int;
    let layer = big as usize;
    let below2 = below.push(here);
    let node2 = node.push(index as usize);
    let open2 = open.push((ds[index], layer));
    assert(below2[big] == here && node2[big] == index);
    assert forall|l: int| 0 <= l < big implies #[trigger] below2[l] == below[l] by {}
    assert forall|l: int| 0 <= l < big implies #[trigger] node2[l] == node[l] by {}
    assert forall|t: int| 0 <= t < open.len() implies #[trigger] open2[t] == open[t] by {}
    assert(open2[open.len() as int] == (ds[index], layer));
    // Layers.
    assert forall|l: int, m: int| 1 <= l < m < below2.len() implies #[trigger] node2[l]
        < #[trigger] node2[m] by {
        if m == big {
            assert(below[l] < l);
        } else {
            assert(node[l] < node[m]);
        }
    }
    assert forall|j: int| 0 <= j < index + 1 && #[trigger] opens[j] implies exists|l: int|
        1 <= l < below2.len() && #[trigger] node2[l] == j by {
        if j < index {
            let l = choose|l: int| 1 <= l < below.len() && #[trigger] node[l] == j;
            assert(node2[l] == j);
        } else {
            assert(1 <= big < below2.len() && node2[big] == j);
        }
    }
    // The old chains are as they were, and none reaches the new layer.
    assert forall|i: int, l: int| 0 <= i < index + 1 && 1 <= l < below2.len() implies (in_chain(
        below2,
        #[trigger] scope[i] as int,
        l,
    ) <==> is_ancestor(ds, #[trigger] node2[l] as int, i)) by {
        lemma_chain_push(below, here, scope[i] as int, l);
        if l == big && in_chain(below, scope[i] as int, l) {
            lemma_chain_down(below, scope[i] as int, l);
        }
    }
    // The new layer is on `open`, over the old top.
    assert forall|t: int| 0 <= t < open2.len() implies 1 <= (#[trigger] open2[t]).1 < below2.len()
        && open2[t].0 == ds[node2[open2[t].1 as int] as int] && covers(
        ds,
        node2[open2[t].1 as int] as int,
        index,
    ) by {
        if t < open.len() {
            assert(open2[t] == open[t]);
        }
    }
    assert forall|t: int, u: int|
        0 <= t && u == t + 1 && u < open2.len() implies #[trigger] below2[open2[u].1 as int] == (
    #[trigger] open2[t]).1 by {
        assert(open2[t] == open[t]);
        if u < open.len() {
            assert(open2[u] == open[u]);
            assert(below[open[u].1 as int] == open[t].1);
        } else {
            assert(open[t] == open.last());
        }
    }
    if open.len() > 0 {
        assert(open2[0] == open[0]);
    }
    assert forall|t: int, u: int| 0 <= t < u < open2.len() implies (#[trigger] open2[t]).1 < (
    #[trigger] open2[u]).1 by {}
    assert forall|j: int|
        0 <= j < index + 1 && #[trigger] opens[j] && covers(ds, j, index) && ds[j]
            < any_depth() implies exists|t: int|
        0 <= t < open2.len() && node2[(#[trigger] open2[t]).1 as int] == j by {
        if j == index {
            assert(node2[open2[open.len() as int].1 as int] == j);
        } else {
            let t = choose|t: int| 0 <= t < open.len() && node[(#[trigger] open[t]).1 as int] == j;
            assert(open2[t] == open[t]);
        }
    }
}

/// A node that opens no layer.
proof fn lemma_no_layer(
    ds: Seq<usize>,
    opens: Seq<bool>,
    index: int,
    below: Seq<usize>,
    node: Seq<usize>,
    open: Seq<(usize, usize)>,
)
    requires
        0 <= index < ds.len(),
        opens.len() == ds.len(),
        !opens[index],
        layers_ok(ds, opens, index, below, node),
        forall|j: int|
            0 <= j < index && #[trigger] opens[j] && covers(ds, j, index) ==> exists|t: int|
                0 <= t < open.len() && node[(#[trigger] open[t]).1 as int] == j,
    ensures
        layers_ok(ds, opens, index + 1, below, node),
        open_complete(ds, opens, index + 1, node, open, any_depth()),
{
    reveal(layers_ok);
    reveal(open_complete);
}

/// The whole walk.
proof fn lemma_finish(
    ds: Seq<usize>,
    opens: Seq<bool>,
    parent: Seq<Option<usize>>,
    scope: Seq<usize>,
    below: Seq<usize>,
    node: Seq<usize>,
    path: Seq<usize>,
)
    requires
        frame(ds, opens, ds.len() as int, parent, scope, below, node, path),
    ensures
        scopes_hold(ds, opens, parent, scope, below, node),
{
    reveal(layers_ok);
    reveal(parents_ok);
    reveal(scopes_ok);
}

/// Which of `n` nodes add a layer: `opens`, or none when it is empty (a
/// query with no function definition allocates no list).
pub(crate) open spec fn opens_of(opens: Seq<bool>, n: nat) -> Seq<bool> {
    if opens.len() == 0 {
        Seq::new(n, |_i: int| false)
    } else {
        opens
    }
}

/// Each node on the path past the first has the one a level above it as its parent, and the
/// path ends at the node before `index`.
#[verifier::opaque]
spec fn chain_ok(pv: Seq<Option<usize>>, path: Seq<usize>, index: int) -> bool {
    &&& forall|k: int| 0 < k < path.len() ==> pv[#[trigger] path[k] as int] == Some(path[k - 1])
    &&& index > 0 ==> path.len() > 0 && path[path.len() - 1] == index - 1
}

/// What [`chain_ok`] says.
proof fn lemma_chain_open(pv: Seq<Option<usize>>, path: Seq<usize>, index: int)
    requires
        chain_ok(pv, path, index),
    ensures
        forall|k: int| 0 < k < path.len() ==> pv[#[trigger] path[k] as int] == Some(path[k - 1]),
        index > 0 ==> path.len() > 0 && path[path.len() - 1] == index - 1,
{
    reveal(chain_ok);
}

/// The path's nodes come before `index`, one a level.
proof fn lemma_path_levels(ds: Seq<usize>, index: int, path: Seq<usize>)
    requires
        path_ok(ds, index, path),
    ensures
        forall|d: int|
            0 <= d < path.len() ==> (#[trigger] path[d]) < index && ds[path[d] as int] == d,
{
    reveal(path_ok);
}

/// The parent links along the path hold one node on: the new node's parent is the path's node a
/// level above it.
proof fn lemma_step_chain(
    pv0: Seq<Option<usize>>,
    path0: Seq<usize>,
    path: Seq<usize>,
    index: usize,
    depth: int,
    up: Option<usize>,
)
    requires
        0 <= depth <= path0.len(),
        pv0.len() == index as int,
        path == path0.take(depth).push(index),
        forall|d: int| 0 <= d < path0.len() ==> (#[trigger] path0[d]) < index,
        depth > 0 ==> up == Some(path0[depth - 1]),
        forall|k: int|
            0 < k < path0.len() ==> pv0[#[trigger] path0[k] as int] == Some(path0[k - 1]),
    ensures
        chain_ok(pv0.push(up), path, index + 1),
{
    reveal(chain_ok);
    assert forall|k: int| 0 < k < path.len() implies pv0.push(up)[#[trigger] path[k] as int]
        == Some(path[k - 1]) by {
        if k < depth {
            assert(path[k] == path0[k] && path[k - 1] == path0[k - 1]);
            assert(path0[k] < index);
        } else {
            assert(k == depth);
            assert(path[k] == index);
            assert(path[k - 1] == path0[depth - 1]);
        }
    }
}

} // verus!

/// The tables a query reads: a source, a join or lookup side, a union leg.
/// Reads the walk's nodes, in preorder with their depths, through
/// [`scope_walk`]: a function definition with tabular parameters adds their
/// names to its body's `let` names, as a layer over the scope it is in, for
/// the nodes below it (deeper, until the depth comes back to its own). Each
/// layer holds its own parameters only: copying the scope's names for each
/// function made `n` functions with parameters quadratic (#1424).
/// Returns how many names the layers hold, the work count a test bounds.
fn tables(
    walked: &Walked<SyntaxNode>,
    lines: &LineIndex,
    catalog: &Catalog,
    lets: &BTreeSet<String>,
    out: &mut Vec<Diagnostic>,
) -> usize {
    if catalog.tables.is_empty() {
        return 0;
    }
    let nodes = walked.nodes();
    let count = nodes.len();
    // Each function definition's tabular parameters, when it has some: its
    // layer. A query with no function definition allocates neither list.
    let any = holds(nodes, K::FUNCTION_DEFINITION);
    let (walk, params) = walked_scopes(walked, any, &mut |node: &SyntaxNode| {
        if node.kind() != K::FUNCTION_DEFINITION {
            return None;
        }
        with_ast(node, |d| tabular_parameters(&d)).filter(|names| !names.is_empty())
    });
    // `Some` for every tree (proved, `walked_scopes`): the `None` path, which
    // checks no table, stays total.
    let Some(walk) = walk else {
        return 0;
    };
    // Whether each `union` a leg asks about is fuzzy, by its index, read once
    // (#2402: `operator_options` walks all of the union's children, so reading
    // it for each leg made `n` legs quadratic). A query with no `union`
    // allocates none of it.
    let mut fuzzy: Vec<bool> = Vec::new();
    if nodes
        .iter()
        .any(|node| ast::UnionOperator::can_cast(node.kind()))
    {
        let is_union: Vec<bool> = nodes
            .iter()
            .map(|node| ast::UnionOperator::can_cast(node.kind()))
            .collect();
        let is_table: Vec<bool> = nodes
            .iter()
            .map(|node| node.kind() == K::TABLE_REF)
            .collect();
        fuzzy = vec![false; count];
        for at in walk.unions_to_read(&is_union, &is_table) {
            if let (Some(slot), Some(union)) = (fuzzy.get_mut(at), nodes.get(at)) {
                *slot =
                    with_ast(union, |u: ast::UnionOperator| is_fuzzy_union(&u)).unwrap_or(false);
            }
        }
    }
    let partitioned = holds(nodes, K::PARTITION_OPERATOR);
    let set_parameters = SetParameters::default();
    for (index, node) in nodes.iter().enumerate() {
        if node.kind() != K::TABLE_REF {
            continue;
        }
        let parent_index = walk.parent(index);
        let parent = parent_index.and_then(|i| nodes.get(i));
        let fuzzy = parent_index.is_some_and(|i| fuzzy.get(i).copied().unwrap_or(false));
        // Another database's table (`database("d").T`) is not this
        // workspace's to check.
        let elsewhere = parent.is_some_and(|p| ast::QualifiedTable::can_cast(p.kind()));
        if !fuzzy
            && !elsewhere
            && let Some(name) = with_ast(node, |t: ast::TableRef| t.table()).flatten()
        {
            let over = walk.functions_over(index);
            let binds = |name: &str| {
                lets.contains(name)
                    || over.iter().any(|&j| {
                        params
                            .get(j)
                            .and_then(Option::as_ref)
                            .is_some_and(|names| names.contains(name))
                    })
                    || is_parameter_in_a_set(nodes, &walk, index, name, &set_parameters)
                    || (partitioned && is_partition_key(node, name))
            };
            // Only a binding in scope here: a `let` before this statement,
            // at its level or one that holds it, or a parameter of a
            // function around it (#3442).
            let at = node.text_range().start();
            let bound_in_other_case = |name: &str| {
                let same = |bound: &str| bound.eq_ignore_ascii_case(name);
                // The walk's parents: `parent()` makes a node each call.
                // A `let` with none is at the top, whose scope is the rest.
                nodes
                    .iter()
                    .enumerate()
                    .filter(|&(j, n)| {
                        n.kind() == K::LET_STATEMENT
                            && n.text_range().end() <= at
                            && walk
                                .parent(j)
                                .and_then(|p| nodes.get(p))
                                .is_none_or(|p| p.text_range().contains(at))
                    })
                    .find_map(|(_, n)| {
                        with_ast(n, |s: ast::LetStatement| s.name())
                            .flatten()
                            .filter(|t| same(name_text(t)))
                            .map(|t| name_text(&t).to_owned())
                    })
                    .or_else(|| {
                        over.iter().find_map(|&j| {
                            params.get(j)?.as_ref()?.iter().find(|p| same(p)).cloned()
                        })
                    })
            };
            check_table_named(
                crate::schema::unquote_name(name.text()),
                range_of(lines, node.text_range()),
                catalog,
                binds,
                bound_in_other_case,
                out,
            );
        }
    }
    params.iter().flatten().map(BTreeSet::len).sum()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Dialect;

    thread_local! {
        /// The times a `union`'s options were read on this thread (#2402).
        static UNION_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
        /// The elements `analyze`'s walk visited on this thread.
        pub(super) static VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    /// One walk serves the HIR, the node checks, the syntax error and the
    /// highlight (ADR 0014 §5a): `analyze`'s walk visits each element of the
    /// tree once, on broken input too. What it holds is that one walk, not
    /// the others: the column pass and the error path's lookups still step
    /// through the tree themselves and are not counted here; the node checks
    /// and the tables' scopes are held to the one walk by taking its nodes as
    /// a slice.
    #[test]
    fn an_analysis_visits_each_element_once() {
        for source in [
            "let n = 5;\nSecurityEvent\n| where EventID == 4624 and Account !has \"svc\"\n\
             | summarize count() by Account, bin(TimeGenerated, 1h)\n| top n by count_",
            "SigninLogs | where UserPrincipalName =~ \"a\" | summ",
            ".show tables",
        ] {
            let catalog = Catalog::for_workspace(Dialect::Sentinel, source);
            let elements = SyntaxNode::new_root(parse_once(source).green)
                .descendants_with_tokens()
                .count();
            let before = VISITS.get();
            let _ = analyze(source, &catalog);
            assert_eq!(VISITS.get() - before, elements, "{source:?}");
        }
    }

    /// `lower` stops at a control command, as it did before the walk merge:
    /// its lazy walk yields the nodes up to the command's, not the tree's.
    #[test]
    fn lower_stops_at_a_control_command() {
        let source = ".show tables | where x == 1 and y == 2 | project a, b, c";
        let root = SyntaxNode::new_root(parse_once(source).green);
        let all = root.descendants().count();
        let mut yielded = 0;
        let hir = lower_nodes(root.descendants().inspect(|_| yielded += 1), source);
        assert!(matches!(hir, Hir::ControlCommand { .. }), "{hir:?}");
        assert!(yielded < all, "{yielded} of {all} nodes");
        assert_eq!(format!("{:?}", lower(&root, source)), format!("{hir:?}"));
    }

    pub(super) fn count_union_read() {
        UNION_READS.set(UNION_READS.get() + 1);
    }

    /// A `union`'s options are read once, not once per leg (#2402): a work
    /// count, not a clock. The reads were one per leg, each walking all the
    /// union's children.
    #[test]
    fn a_union_reads_its_options_once() {
        let reads = |n: usize| {
            let source = format!("union {}", vec!["SecurityEvent"; n].join(", "));
            let catalog = Catalog::for_workspace(Dialect::Sentinel, &source);
            let before = UNION_READS.get();
            let _ = analyze(&source, &catalog);
            UNION_READS.get() - before
        };
        assert_eq!((reads(10), reads(400)), (1, 1));
        // Legs with unions between them: one read for each union.
        let alternating = |n: usize| {
            let legs = ["SecurityEvent", "(union SecurityEvent)"];
            let source = format!("union {}", legs.repeat(n).join(", "));
            let catalog = Catalog::for_workspace(Dialect::Sentinel, &source);
            let before = UNION_READS.get();
            let _ = analyze(&source, &catalog);
            UNION_READS.get() - before
        };
        assert_eq!((alternating(10), alternating(100)), (11, 101));
        // Two unions, one read each.
        let source = "union A1, A2, A3 | union isfuzzy=true B1, B2";
        let catalog = Catalog::for_workspace(Dialect::Sentinel, source);
        let before = UNION_READS.get();
        let _ = analyze(source, &catalog);
        assert_eq!(UNION_READS.get() - before, 2);
    }

    /// The scopes of `tables` hold each tabular parameter once, however many
    /// `let` names are in scope (#1424): copying them per function was
    /// quadratic, 4.7 s for 4,000 functions in a debug build.
    #[test]
    fn table_scopes_hold_each_parameter_once() {
        let n = 300;
        let mut source = String::new();
        for i in 0..n {
            source.push_str(&format!(
                "let f{i} = (x:long, T:(*)) {{ SigninLogs | extend c = x }};\n"
            ));
        }
        source.push_str("let g = (T:(*), U:(*)) { T | union U };\nNopeTable | take 1");
        let catalog = Catalog::for_workspace(Dialect::Sentinel, &source);
        let parsed = parse_once(&source);
        let root = SyntaxNode::new_root(parsed.green.clone());
        let walked = walk_nodes(&root, &mut |_: &SyntaxElement, _| {});
        let lets = let_names(walked.nodes());
        let mut out = Vec::new();
        let held = tables(&walked, &LineIndex::new(&source), &catalog, &lets, &mut out);
        assert_eq!(held, n + 2);
        // A parameter is not a table; an unknown name still is reported.
        assert!(out.iter().all(|d| !d.message.contains("'T'")), "{out:?}");
        assert!(
            out.iter().any(|d| d.message.contains("NopeTable")),
            "{out:?}"
        );
    }

    /// The tables `analyze` reports unknown in `source` (Sentinel).
    /// A tabular parameter names a table inside its function only: the
    /// scope a definition opens ends with its body, for its siblings and for
    /// what follows, and a nested definition's scope is over its parent's.
    #[test]
    fn a_parameter_scope_ends_with_its_function() {
        assert_eq!(
            unknown_tables("let f = (T:(*)) { T };\nlet g = (U:(*)) { T | union U };\nT | union U"),
            ["T", "T", "U"]
        );
        assert_eq!(
            unknown_tables(
                "let f = (T:(*)) { let g = (U:(*)) { T | union U }; g(T) | union U };\nT"
            ),
            ["U", "T"]
        );
    }

    fn unknown_tables(source: &str) -> Vec<String> {
        let catalog = Catalog::for_workspace(Dialect::Sentinel, source);
        analyze(source, &catalog)
            .diagnostics
            .into_iter()
            .filter(|d| d.code == codes::KQL_UNKNOWN_TABLE)
            .filter_map(|d| d.message.split('\'').nth(1).map(str::to_string))
            .collect()
    }

    /// A tabular parameter is bound in its function's body and in every
    /// function nested in it, through each layer out to the query's `let`
    /// names, and nowhere after its function ends (#1424's layers).
    #[test]
    fn tabular_parameters_bind_through_the_layers() {
        assert_eq!(
            unknown_tables(
                "let f = (T:(*)) { let g = (U:(*)) { T | union U }; g(T) };\nf(SigninLogs)"
            ),
            Vec::<String>::new()
        );
        assert_eq!(
            unknown_tables("let f = (T:(*)) { T };\nT | take 1"),
            vec!["T".to_string()]
        );
        assert_eq!(
            unknown_tables(
                "let L = SigninLogs;\n\
                 let f = (A:(*)) { let g = (B:(*)) { let h = (C:(*)) { A | union B, C, D, L }; h(B) }; g(A) };\n\
                 f(SigninLogs)"
            ),
            vec!["D".to_string()]
        );
    }

    /// A scalar parameter in an `in (…)`, where a table may stand too, is the
    /// parameter, though a table has its name in another case (#5200).
    #[test]
    fn a_dynamic_parameter_in_a_set_is_no_table() {
        let codes = |source: &str| {
            let catalog = Catalog::for_workspace(Dialect::Sentinel, source);
            analyze(source, &catalog)
                .diagnostics
                .into_iter()
                .map(|d| d.code)
                .collect::<Vec<_>>()
        };
        for source in [
            "let f = view (span:timespan, operation:dynamic) { AuditLogs \
             | where OperationName in~ (operation) and TimeGenerated > ago(span) };\n\
             f(1d, dynamic(['a']))",
            "let f = (operation:dynamic) { AuditLogs \
             | where OperationName in (operation | take 1) };\nf(dynamic(['a']))",
            "let f = (heartbeat:dynamic) { let g = () { AuditLogs \
             | where OperationName !in (heartbeat) }; g() };\nf(dynamic(['a']))",
        ] {
            assert_eq!(codes(source), Vec::<&str>::new(), "{source}");
        }
        assert_eq!(
            codes(
                "let f = (operation:dynamic) { print operation };\n\
                 AuditLogs | where OperationName in (operation)"
            ),
            [codes::KQL_TABLE_MISSPELT, codes::NAME_UNUSED]
        );
    }

    /// A `partition` binds its key, not every name of the query.
    #[test]
    fn a_partition_binds_its_key_alone() {
        assert_eq!(
            unknown_tables(
                "SigninLogs\n| partition by AppId (where AppId == toscalar(AppId))\n| union NopeTable"
            ),
            ["NopeTable"]
        );
    }

    /// The tables pass allocates its layers and reads partition keys only
    /// when the query has a node that needs them.
    #[test]
    fn holds_finds_a_kind_the_query_has() {
        let root = SyntaxNode::new_root(parse_once("T | take 1").green);
        let nodes: Vec<SyntaxNode> = root.descendants().collect();
        assert!(holds(&nodes, K::TABLE_REF));
        assert!(!holds(&nodes, K::PARTITION_OPERATOR));
    }

    /// Hover at many offsets of one text runs the column pass once (#1424),
    /// and a different text or profile runs it again.
    #[test]
    fn hover_runs_the_column_pass_once_per_text() {
        let mut q = String::from("SecurityEvent");
        for _ in 0..10 {
            q = format!("SecurityEvent | join ({q}) on Account");
        }
        let before = column_passes();
        for offset in (0..q.len()).step_by(7) {
            let _ = crate::hover(&q, offset, Dialect::Sentinel);
        }
        assert_eq!(column_passes() - before, 1);
        let _ = crate::columns(&q, Dialect::Sentinel);
        assert_eq!(column_passes() - before, 1);
        let _ = crate::columns(&q, Dialect::Defender);
        let _ = crate::columns("SigninLogs | project AppId", Dialect::Sentinel);
        assert_eq!(column_passes() - before, 3);
    }

    /// With a workspace that declares columns, hover still runs the column
    /// pass once per text: the memo holds the declared catalog `Arc` that
    /// `Catalog::for_workspace` keeps while the declarations stay the same.
    #[test]
    fn hover_memoises_against_a_declared_catalog() {
        let declared = opentide_core::datasets::DeclaredDatasets::from_visibility(
            "[[logsources]]\nname = \"Contoso_Audit_CL\"\ndescription = \"x\"\n\
             system = \"sentinel\"\n\n[logsources.columns]\nActor_s = { type = \"string\" }\n",
        )
        .expect("visibility.toml");
        let _scope = opentide_core::datasets::scope_thread(Some(declared));
        let q = "Contoso_Audit_CL | where Actor_s == 'a' | join (SecurityEvent) on Account";
        assert!(matches!(
            Catalog::for_workspace(Dialect::Sentinel, q),
            CatalogRef::Declared(_)
        ));
        let before = column_passes();
        for offset in 0..q.len() {
            let _ = crate::hover(q, offset, Dialect::Sentinel);
        }
        assert_eq!(column_passes() - before, 1);
    }

    fn parse_error(source: &str) -> Diagnostic {
        let catalog = Catalog::for_workspace(Dialect::Sentinel, source);
        analyze(source, &catalog)
            .diagnostics
            .into_iter()
            .find(|d| d.code == codes::KQL_PARSE_ERROR)
            .expect("a syntax error")
    }

    #[test]
    fn the_syntax_error_says_what_was_expected_on_the_next_token() {
        let d = parse_error("T | top 3 x");
        assert_eq!(d.message, "KQL syntax error: expected `by`");
        assert_eq!((d.range.start.character, d.range.end.character), (10, 11));
        let d = parse_error("T | where a == 1 )");
        assert!(
            d.message
                .starts_with("KQL syntax error: unexpected input after the query; expected"),
            "{}",
            d.message
        );
    }

    /// At the end of the input the error is on the last token, even when the
    /// tree ends in an empty node (`last_token` would find none).
    #[test]
    fn at_the_end_the_syntax_error_is_on_the_last_token() {
        let d = parse_error("SigninLogs\n| project-rename User = ");
        assert_eq!(
            (
                d.range.start.line,
                d.range.start.character,
                d.range.end.character
            ),
            (1, 22, 23)
        );
    }

    /// Broken input is not noisier, and the `datetime(` hint is not lost: it
    /// joins the syntax error it explains (#1230).
    #[test]
    fn the_typed_literal_hint_joins_the_syntax_error() {
        for source in ["print x = datetime(2024-01-01", "print a = datetime(2024-"] {
            let catalog = Catalog::for_workspace(Dialect::Sentinel, source);
            let diagnostics = analyze(source, &catalog).diagnostics;
            assert_eq!(diagnostics.len(), 1, "{source}: {diagnostics:?}");
            assert!(
                diagnostics[0]
                    .message
                    .contains("'datetime(' starts a typed literal"),
                "{source}: {diagnostics:?}"
            );
        }
    }

    /// The scope checks read tokens, not the tree: they stay on broken input,
    /// as on the old engine (`union *` is the shape they exist for; it parses,
    /// and the trailing pipe breaks the query).
    #[test]
    fn the_scope_checks_run_on_broken_input() {
        let source = "search \"a\" | union * |";
        let catalog = Catalog::for_workspace(Dialect::Sentinel, source);
        let codes: Vec<String> = analyze(source, &catalog)
            .diagnostics
            .into_iter()
            .map(|d| d.code)
            .collect();
        assert_eq!(
            codes,
            [
                codes::KQL_PARSE_ERROR,
                codes::KQL_UNSCOPED_SEARCH,
                codes::KQL_UNSCOPED_UNION
            ]
        );
    }

    /// A wildcard table (`Sign*`, `*Logs`, `*`) in a union or a search's `in`
    /// list is a pattern, as Kusto takes it: no syntax error, no table named
    /// by its first word (`'Sign' is not a table`), and only a bare `*` reads
    /// every table.
    #[test]
    fn wildcard_tables_are_patterns() {
        let cases: [(&str, &[&str]); 9] = [
            (
                "union isfuzzy=false Nope1, Sign*",
                &[codes::KQL_UNKNOWN_TABLE],
            ),
            ("union Sign*", &[]),
            ("union Signin*Logs, *Events", &[]),
            (
                "union withsource=T Sign*, Nope1",
                &[codes::KQL_UNKNOWN_TABLE],
            ),
            ("SigninLogs | union kind=outer Sec*", &[]),
            ("union *", &[codes::KQL_UNSCOPED_UNION]),
            ("union withsource=T *", &[codes::KQL_UNSCOPED_UNION]),
            ("search in (Sec*, SigninLogs) \"x\"", &[]),
            (
                "search in (SecurityEvent, *) \"x\"",
                &[codes::KQL_WILDCARD_TABLE],
            ),
        ];
        for (source, expected) in cases {
            assert_eq!(codes_of(source), expected, "{source}");
        }
        assert_eq!(
            unknown_tables("union isfuzzy=false Nope1, Sign*"),
            ["Nope1"]
        );
    }

    /// A table in another scope (`database("d").T`, `cluster("c").database("d").T`,
    /// `workspace("w").T`, `app("a").T`) or by quoted name (`['T']`) parses, in
    /// a query's source, a union leg and a join's side, as Kusto takes it.
    /// Another database's table is not this workspace's to check; a quoted
    /// name is checked as its name.
    #[test]
    fn qualified_and_quoted_tables_parse() {
        for source in [
            "database(\"d\").T | take 1",
            "cluster(\"c\").database(\"d\").T | take 1",
            "workspace(\"w\").SecurityEvent | take 1",
            "app(\"a\").requests | take 1",
            "union database(\"db\").T1, cluster(\"c\").database(\"db\").T2",
            "union workspace(\"w\").Sec*, SigninLogs",
            "cluster(\"c\").database(\"d\").['My Table'] | take 1",
            "database(\"d\").[ 'T' ]",
            "database(\"d\").[@'T']",
            "SecurityEvent | join (database(\"d\").T) on Key",
            "['SecurityEvent'] | take 1",
            "search in (['SecurityEvent'], Sec*) \"x\"",
        ] {
            assert!(
                codes_of(source).is_empty(),
                "{source}: {:?}",
                codes_of(source)
            );
        }
        assert_eq!(unknown_tables("['NopeTable'] | take 1"), ["NopeTable"]);
        assert_eq!(
            unknown_tables("union ['SecurityEvent'], ['Nope2']"),
            ["Nope2"]
        );
        // Not tables Kusto takes: a scope with no table, scopes out of order
        // or in another case, a pattern outside a union.
        for broken in [
            "cluster(\"c\").database(\"d\")",
            "cluster(\"c\").database(\"d\") | take 1",
            "cluster(\"c\").T",
            "cluster(\"c\").cluster(\"d\").T",
            "workspace(\"w\").database(\"d\").T",
            "DATABASE(\"d\").T",
            "database(\"d\").Sec* | take 1",
        ] {
            assert_eq!(codes_of(broken), [codes::KQL_PARSE_ERROR], "{broken}");
        }
        // A scope call with no dot after it is still a call.
        assert!(codes_of("print database(\"d\")").is_empty());
    }

    /// `where * has "x"`: a star on the left of a string operator or `==`
    /// searches every column, as Kusto takes it; on the left of anything else
    /// (`!=`, `<`, `in`, `has_any`) it is still an error, as in Kusto.
    /// `2 * 3`, `count(*)` and a bare `where *` are as before.
    #[test]
    fn a_star_searches_every_column() {
        for source in [
            "SecurityEvent | where * has \"x\"",
            "SecurityEvent | where * contains \"x\"",
            "SecurityEvent | where * !has \"x\"",
            "SecurityEvent | where * =~ \"x\"",
            "SecurityEvent | where * matches regex \"x\"",
            "SecurityEvent | where * == \"x\"",
            "SecurityEvent | where * : \"x\"",
            "search in (SecurityEvent) * : \"x\"",
            "SecurityEvent | where * startswith \"x\" and EventID == 1",
            "SecurityEvent | extend y = 2 * 3",
            "SecurityEvent | summarize count(*)",
        ] {
            assert!(
                codes_of(source).is_empty(),
                "{source}: {:?}",
                codes_of(source)
            );
        }
        for not_kusto in [
            "SecurityEvent | where *",
            "SecurityEvent | where * != \"x\"",
            "SecurityEvent | where * < 5",
            "SecurityEvent | where * in (\"a\")",
            "SecurityEvent | where * has_any (\"a\", \"b\")",
        ] {
            assert_eq!(codes_of(not_kusto), [codes::KQL_PARSE_ERROR], "{not_kusto}");
        }
    }

    fn codes_of(source: &str) -> Vec<String> {
        let catalog = Catalog::for_workspace(Dialect::Sentinel, source);
        analyze(source, &catalog)
            .diagnostics
            .into_iter()
            .map(|d| d.code)
            .collect()
    }

    /// Found by review (#1411): a mistyped operator keeps its "did you mean"
    /// when it parsed whole before the error, as on the old engine; not when
    /// the error is inside it, where the old engine gave the error alone.
    #[test]
    fn a_whole_unknown_operator_before_the_error_keeps_its_suggestion() {
        assert_eq!(
            codes_of("SecurityEvent | summarzie count() by Account"),
            [codes::KQL_PARSE_ERROR, codes::KQL_UNKNOWN_OPERATOR]
        );
        assert_eq!(
            codes_of("SecurityEvent | where Account == \"a\" | summarzie count( by Account"),
            [codes::KQL_PARSE_ERROR]
        );
    }

    /// Found by review (#1411): the hint joins the error when the error comes
    /// after the call, on the next line, and is not given twice.
    #[test]
    fn the_typed_literal_hint_joins_an_error_after_the_call() {
        let source = "print a = datetime(2024-01-01\n| where x";
        let catalog = Catalog::for_workspace(Dialect::Sentinel, source);
        let diagnostics = analyze(source, &catalog).diagnostics;
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        assert!(
            diagnostics[0]
                .message
                .contains("'datetime(' starts a typed literal"),
            "{diagnostics:?}"
        );
    }

    /// What a syntax error adds to its message is decided by the flag the
    /// grammar set, not by how the message is worded: a message that says what
    /// was expected, in any words, is left as it is, and one that does not
    /// gets the expected set.
    #[test]
    fn a_syntax_error_adds_the_expected_set_by_its_flag_not_its_wording() {
        use opentide_parse::ErrorKind;
        let lines = LineIndex::new("T | where");
        let error = |message: &str, says_expected: bool| SyntaxError {
            kind: ErrorKind::Syntax,
            message: message.to_owned(),
            expected: opentide_parse::token_set![K::IDENT.raw()],
            says_expected,
            gap: rowan::TextRange::new(9.into(), 9.into()),
            within: Vec::new(),
        };
        let said = |message, says_expected| {
            syntax_error(
                &lines,
                &ErrorTokens::default(),
                &error(message, says_expected),
            )
            .message
        };
        // Worded as an "expected" error, but not recorded as one.
        assert!(said("expected nothing in particular", false).ends_with("; expected a name"));
        // Recorded as one, in other words.
        assert_eq!(
            said("a name is wanted", true),
            "KQL syntax error: a name is wanted"
        );
    }

    #[test]
    fn the_hir_holds_each_let_with_its_value() {
        let Hir::Query { lets, source, .. } =
            crate::lower("let limit = 5; let t = dynamic([1]); T | take limit")
        else {
            panic!("a query");
        };
        let lets: Vec<_> = lets.iter().map(|(n, v)| (n.as_str(), v.as_str())).collect();
        assert_eq!(lets, [("limit", "5"), ("t", "dynamic([1])")]);
        assert_eq!(source, "T");
    }

    /// What a late filter is judged by is read for a filter that is not the
    /// first operator of a pipeline over its source, and for no other: most
    /// queries have none, and reading it is work on every analysis.
    #[test]
    fn only_a_late_filter_of_a_source_pipeline_is_read() {
        let read = |query: &str| {
            let parsed = parse_once(query);
            let root = SyntaxNode::new_root(parsed.green.clone());
            let walked = walk_nodes(&root, &mut |_: &SyntaxElement, _| {});
            pipelines(walked.nodes(), true)
                .iter()
                .map(|p| p.late.as_ref().map(|late| late.passes.len()))
                .collect::<Vec<_>>()
        };
        assert_eq!(read("T | where a == 1 | take 1"), [None]);
        assert_eq!(read("T | take 1 | where a == 1"), [Some(1)]);
        // A branch of a `fork` after another operator does not read its rows as
        // the source gives them; one of a first `fork` does.
        assert_eq!(
            read("T | take 1 | fork (take 1 | where a == 1) (count)"),
            [None, None, None]
        );
        assert_eq!(
            read("T | fork (take 1 | where a == 1) (count)"),
            [None, Some(1), None]
        );
    }
}

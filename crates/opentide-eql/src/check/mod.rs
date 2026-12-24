//! The one walk over an EQL tree (ADR 0014 §5a): each node's checks, the
//! builder's ([`crate::builder`]) and the Verifier's ([`semantics`]), and
//! each token's capture handed to the highlight ([`crate::highlight`]).

pub(crate) mod semantics;

use crate::catalog::Catalog;
use crate::highlight::{self, highlight_spans};
use crate::syntax::SyntaxKind as K;
use crate::{
    AnalyzeResult, KEYWORD_WORDS, Lang, SyntaxNode, ast, builder, count_visit, lexical, nav,
    parse_prepared, parsed, regex,
};
use opentide_core::{ByteSpan, Diagnostic, Range, codes, span_to_range};
use opentide_highlight::HighlightSpec;
use opentide_parse::ast::AstNode;

#[expect(
    clippy::expect_used,
    reason = "loads the HighlightSpec compiled in (highlights/spec.toml): a bad spec fails the tests, never a user's document"
)]
pub(crate) fn analyze_lines(source: &str) -> AnalyzeResult {
    let spec = HighlightSpec::shared().expect("highlight spec");
    let catalog = Catalog::cached();
    let Some((parsed, prepared)) = parse_prepared(source) else {
        return AnalyzeResult {
            diagnostics: vec![Diagnostic::error(
                codes::EQL_PARSE_ERROR,
                "failed to initialize the EQL parser",
                Range::point(0, 0),
            )],
            tokens: Vec::new(),
        };
    };
    let mut out = Vec::new();
    if let Some(problem) = parsed.problems.first() {
        out.push(Diagnostic::error(
            codes::EQL_PARSE_ERROR,
            parse_error_message(problem, source),
            range(source, problem.token),
        ));
    }
    check_comments(&prepared.comments, source, &mut out);
    // The depth pre-scan reads the walk's tokens; its warning goes here.
    let depth_at = out.len();
    let mut depth = highlight::DepthScan::new(source.as_bytes());
    let mut translated = semantics::Translated::default();
    let mut edges = nav::Edges::default();
    semantics::forget_types();
    // One walk over every element: the checks read the nodes, the highlight
    // the tokens (ADR 0014 §5a).
    let mut spans = Vec::new();
    for element in parsed.syntax.descendants_with_tokens() {
        count_visit();
        match element {
            rowan::NodeOrToken::Node(node) => {
                check_node(
                    &node,
                    &parsed,
                    &mut translated,
                    &mut edges,
                    source,
                    catalog,
                    &mut out,
                );
            }
            rowan::NodeOrToken::Token(token) => {
                if depth.reading() && highlight::is_visible(&token) {
                    let at = highlight::span_of(&token);
                    depth.feed(
                        source.as_bytes(),
                        highlight::depth_class(&token),
                        at.start,
                        at.end,
                    );
                }
                spans.extend(highlight::capture_of(&token));
            }
        }
    }
    // The walk's tokens are in order, non-empty and inside the source, and every opener or
    // prefix starts with its character: a token that fails the scan's checks is a lexer change
    // that would lose the warning, so it fails the tests rather than pass in silence.
    debug_assert!(
        !depth.is_stopped(),
        "the depth pre-scan refused a token of the walk"
    );
    if let Some((start, end)) = depth.finish(source.as_bytes()) {
        out.insert(
            depth_at,
            Diagnostic::warning(
                codes::EQL_EXPRESSION_DEPTH,
                format!(
                    "expression nesting exceeds {} levels (parentheses plus chained `not`/`-`/`+`): Elasticsearch 8.19.17+, 9.3.5+, 9.4.3+, and 9.5 reject this query; earlier patches and 9.0 to 9.2 accept it",
                    lexical::MAX_EXPRESSION_DEPTH
                ),
                range(source, ByteSpan::new(start, end)),
            ),
        );
    }
    semantics::forget_types();
    if let Some(root) = ast::SourceFile::cast(parsed.syntax.clone()) {
        builder::check_pipes(&root, source, catalog, &mut out);
    }
    let tokens = highlight_spans(spec, source, spans);
    AnalyzeResult {
        diagnostics: out,
        tokens,
    }
}

fn check_comments(found: &[lexical::CommentFinding], source: &str, out: &mut Vec<Diagnostic>) {
    for finding in found {
        out.push(match finding {
            lexical::CommentFinding::Nested(span) => Diagnostic::warning(
                codes::EQL_NESTED_COMMENT,
                "Elasticsearch nests block comments, so this comment runs past its first `*/`; other EQL tools end it there. Avoid `/*` inside a comment",
                range(source, *span),
            ),
            lexical::CommentFinding::NotAComment(span) => Diagnostic::error(
                codes::EQL_PARSE_ERROR,
                "Elasticsearch nests block comments and finds no `*/` closing this one, so it reads `/` and `*` as operators",
                range(source, *span),
            ),
        });
    }
}

/// The parser's first error, worded for a reader: the token it stopped at and what it
/// expected there.
fn parse_error_message(problem: &parsed::Problem, source: &str) -> String {
    if problem.too_deep {
        return format!("EQL syntax error: {}", problem.message);
    }
    let near = source
        .get(problem.token.start..problem.token.end)
        .unwrap_or("");
    if let Some(space) = opentide_core::text::foreign_space(near) {
        return format!("EQL syntax error near {space}");
    }
    let near = near.trim();
    if near.starts_with('=') && !near.starts_with("==") {
        return "EQL syntax error: use `==` for equality; `=` is not a comparison".into();
    }
    // The lexer cuts an unclosed `/*` as `/` and `*`: name the comment, not the operator.
    if problem.token.end > problem.token.start
        && source
            .get(problem.token.start..)
            .is_some_and(|rest| rest.starts_with("/*"))
    {
        return "EQL syntax error: this `/*` comment is never closed".into();
    }
    // A quote the lexer could not close is a token of its own.
    match near {
        "\"" | "'" => return format!("EQL syntax error: this {near} string is never closed"),
        "`" => return "EQL syntax error: this ` quoted name is never closed".into(),
        _ => {}
    }
    let expected = problem
        .expected
        .as_deref()
        .map(|e| format!("; expected {e}"))
        .unwrap_or_default();
    if near.is_empty() {
        return format!("EQL syntax error: the query ends too early{expected}");
    }
    let lower = near.to_ascii_lowercase();
    if KEYWORD_WORDS.contains(&lower.as_str()) && near != lower {
        format!("EQL syntax error near `{near}`: keywords are lower case (`{lower}`)")
    } else {
        format!("EQL syntax error near `{near}`{expected}")
    }
}

/// Runs `check` on `node` as the typed node `N`.
fn with_ast<N: AstNode<Language = Lang>>(node: &SyntaxNode, check: impl FnOnce(N)) {
    if let Some(n) = N::cast(node.clone()) {
        check(n);
    }
}

fn check_node(
    node: &SyntaxNode,
    parsed: &parsed::Parsed,
    translated: &mut semantics::Translated,
    edges: &mut nav::Edges,
    source: &str,
    catalog: &Catalog,
    out: &mut Vec<Diagnostic>,
) {
    let kind = node.kind();
    let expression = matches!(
        kind,
        K::COMPARISON
            | K::PREDICATE_EXPRESSION
            | K::UNARY_EXPRESSION
            | K::NOT_EXPRESSION
            | K::FUNCTION_CALL
    );
    // An expression the parser could not finish (`startsWith(a, `) is not checked further: its
    // arity and types are those of a fragment, and the syntax error already says what is wrong.
    // (A span is a walk down the node's edges: worth it only when the parser found a problem.)
    if expression && parsed.has_problems() && parsed.broken(edges.span(node)) {
        return;
    }
    match kind {
        K::STRING => with_ast(node, |n| builder::check_string(&n, source, out)),
        K::INDEX | K::JOIN | K::RELATIONSHIP => builder::check_shape(node, source, out),
        K::FIELD => with_ast(node, |n| builder::check_field_case(&n, source, out)),
        K::EVENT_CATEGORY => with_ast(node, |n| builder::check_category_case(&n, source, out)),
        K::COMPARISON => with_ast(node, |n: ast::Comparison| {
            builder::check_comparison_wildcard(&n, source, out);
            semantics::check_comparison_fields(&n, translated, source, out);
        }),
        K::PREDICATE_EXPRESSION => with_ast(node, |n: ast::PredicateExpression| {
            builder::check_predicate_wildcard(&n, source, out);
            regex::check_regex(&n, source, out);
            semantics::check_predicate_types(&n, source, out);
            semantics::check_predicate_fields(&n, translated, source, out);
        }),
        // A run is checked at each level Elasticsearch's builder nests it in, the outermost
        // first; a level that holds a syntax error is not.
        K::BINARY_EXPRESSION | K::AND_EXPRESSION | K::OR_EXPRESSION => {
            let run = semantics::Run::of(node);
            for level in (0..run.len()).rev() {
                if parsed.broken(run.span(level)) {
                    continue;
                }
                if kind == K::BINARY_EXPRESSION {
                    semantics::check_level_types(&run, level, source, out);
                } else {
                    semantics::check_level_conditions(&run, level, source, out);
                }
            }
        }
        K::UNARY_EXPRESSION => with_ast(node, |n| semantics::check_unary_types(&n, source, out)),
        K::NOT_EXPRESSION => with_ast(node, |n: ast::NotExpression| {
            semantics::check_condition(n.operand(), source, out);
        }),
        K::EVENT_QUERY => with_ast(node, |n: ast::EventQuery| {
            semantics::check_condition(n.condition(), source, out);
        }),
        K::FUNCTION_CALL => with_ast(node, |n| {
            if builder::check_function(&n, source, catalog, out) {
                semantics::check_call_types(&n, source, out);
            }
        }),
        K::SEQUENCE => with_ast(node, |n| builder::check_sequence(&n, source, out)),
        K::SAMPLE => with_ast(node, |n| builder::check_sample(&n, source, out)),
        K::SUBQUERY => {
            with_ast(node, |n: ast::Subquery| {
                semantics::check_condition(n.condition(), source, out);
            });
            builder::check_shape(node, source, out);
        }
        _ => {}
    }
}

pub(crate) fn range(source: &str, span: ByteSpan) -> Range {
    span_to_range(source, span)
}

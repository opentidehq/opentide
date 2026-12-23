//! The checks of the spec's rule profile and the highlight, in one walk over the tree (ADR 0014
//! §5a): [`walk`] visits each element once, in preorder, runs the checks of a node when it enters
//! it and those of a token when it meets it, and hands each token's capture to the highlight.
//!
//! Every check reads the element it is at, its direct children (through the typed AST of
//! `s1ql.ungram`, [`crate::ast`]) or its ancestors' frames (kept on one stack), never the whole
//! tree again, so the walk is linear in the tree. The checks that need the whole query (a
//! contradiction is only one if no `or` stands anywhere) collect while the walk goes and decide
//! when it ends.
//!
//! A field path gets at most one hint: `s1ql_field_near_miss` (a near miss of a field of
//! SentinelOne's catalogue) or `s1ql_ocsf_field` (a near miss of an OCSF attribute path, read on
//! `opentide-ocsf`, for a path that is not under one of the catalogue's roots), both from
//! `Walker::field`. A literal compared with an OCSF enum attribute (`severity_id = 7`) gets the hint
//! `s1ql_ocsf_value` from `Walker::ocsf_value`, a check of the comparison.
//!
//! A hunt (profile `search`) has the checks of a rule body where they hold, and those of its
//! pipelines ([`pipeline`]), in the same walk: [`Walker::hunt`] is set and says where the walk is.
//!
//! Verus: out of scope (rule 5): the spec's rule profile mirrors what SentinelOne accepts

mod pipeline;

use crate::Context;
use crate::ast;
use crate::catalog::Catalog;
use crate::highlight::capture;
use crate::syntax::{Lang, SyntaxKind as K, SyntaxNode, SyntaxToken};
use opentide_core::{ByteSpan, Severity, codes};
use opentide_highlight::Capture;
use opentide_ocsf::ValueKind;
use opentide_parse::ast::AstNode;
use opentide_parse::{Ancestors, walk_once};
use rowan::{NodeOrToken, TextRange};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::OnceLock;

/// A correlation sub-query's longest text, in characters (`sub_query exceeds maximum length of
/// 8192 characters`).
pub(crate) const SUBQUERY_MAX_CHARS: usize = 8192;

/// The longest pattern of `matches`, in bytes.
pub(crate) const REGEX_MAX_BYTES: usize = 1000;

/// One finding of a check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    /// Its `s1ql_*` code.
    pub code: &'static str,
    /// Its severity.
    pub severity: Severity,
    /// What it says.
    pub message: String,
    /// Where it is, in bytes.
    pub span: ByteSpan,
    /// The text to write in place of the span, for a finding that names one
    /// (`s1ql_field_near_miss`, `s1ql_ocsf_field`, `s1ql_ocsf_value`).
    pub suggestion: Option<String>,
}

/// What the walk keeps of a node above the element it is at.
#[derive(Debug, Clone, Copy)]
struct Frame {
    kind: K,
    /// The node or one above it is a group: a parenthesis, an argument list, a list, a field
    /// set. A string standing where a field does is only refused outside one.
    grouped: bool,
    /// For a `matches` comparison, where its operator ends: a literal after it is a pattern.
    pattern_from: Option<usize>,
    /// What the node stands as, in a hunt.
    place: Place,
}

/// What stands at a node of a hunt.
#[derive(Debug, Clone, Copy, Default)]
struct Place {
    /// A term of a filter: a filter's expression, or an operand of its `and`, `or`, negation or
    /// groups, or the left side of its comparisons.
    term: bool,
    /// A value `let` or `columns` computes, or an argument of an aggregate.
    computed: bool,
    /// A column of `group` or `top`: the arguments below it are an aggregate's.
    aggregates: bool,
}

/// A `field = literal` comparison: the field, the literal, where it stands.
type Equality = (String, Key, ByteSpan);

/// A literal a field is compared to with `=` or `==` in the top-level AND chain.
#[derive(Debug, Clone, PartialEq)]
enum Key {
    Text(String),
    Number(f64),
}

/// The pipe, if the query has one before the first character the lexer refuses: the one place
/// `s1ql_pipe_in_rule` is read off the tree.
pub(crate) fn first_pipe(root: &SyntaxNode) -> Option<ByteSpan> {
    for token in root
        .descendants_with_tokens()
        .filter_map(NodeOrToken::into_token)
    {
        match token.kind() {
            K::PIPE => return Some(span(token.text_range())),
            K::ERROR_TOKEN => return None,
            _ => {}
        }
    }
    None
}

/// Walks `root` once: the findings of the checks, and each token's highlight capture handed to
/// `highlight` in document order.
pub(crate) fn walk(
    root: &SyntaxNode,
    source: &str,
    ctx: Context,
    mut highlight: impl FnMut(ByteSpan, Capture),
) -> Vec<Finding> {
    let mut w = Walker {
        source,
        ctx,
        findings: Vec::new(),
        equalities: Vec::new(),
        saw_or: false,
        hunt: ctx.search.then(pipeline::Hunt::default),
    };
    let mut ancestors: Ancestors<Frame> = Ancestors::default();
    walk_once(root, |element, depth| {
        count_visit();
        let above = ancestors.at(depth);
        if ctx.search {
            w.leave(depth);
        }
        match element {
            NodeOrToken::Node(node) => {
                if ctx.search {
                    w.enter(&node, depth, above);
                }
                w.node(&node, above);
                let kind = node.kind();
                let grouped = (above.last().is_some_and(|f| f.grouped)
                    && !matches!(kind, K::SUBQUERY | K::BRANCH))
                    || matches!(
                        kind,
                        K::PAREN_EXPR | K::ARG_LIST | K::LIST | K::FIELD_SET | K::ACCESSOR
                    );
                // Only a hunt's checks read it.
                let place = if ctx.search {
                    place(&node, above)
                } else {
                    Place::default()
                };
                let pattern_from = (kind == K::COMPARISON)
                    .then(|| pattern_start(&node))
                    .flatten();
                ancestors.push(Frame {
                    kind,
                    grouped,
                    pattern_from,
                    place,
                });
            }
            NodeOrToken::Token(token) => {
                let parent = above.last().map_or(K::QUERY, |f| f.kind);
                w.token(&token);
                if ctx.search && token.kind() == K::IDENT {
                    w.note_name(&token, parent);
                }
                if let Some(capture) = capture(&token, parent, ctx.search) {
                    let range = token.text_range();
                    if !range.is_empty() {
                        highlight(span(range), capture);
                    }
                }
            }
        }
    });
    w.contradictions();
    w.finish_hunt();
    let mut findings = w.findings;
    findings.sort_by_key(|f| f.span.start);
    findings
}

/// The [`Place`] of `node`, below the nodes `above`.
fn place(node: &SyntaxNode, above: &[Frame]) -> Place {
    let parent = above.last();
    let kind = node.kind();
    let under = |kinds: &[K]| parent.is_some_and(|f| kinds.contains(&f.kind));
    let outer = Place {
        term: false,
        ..parent.map(|f| f.place).unwrap_or_default()
    };
    match kind {
        K::QUERY | K::SUBQUERY | K::BRANCH | K::FILTER_STAGE => Place {
            term: true,
            ..Place::default()
        },
        K::OR_EXPR | K::AND_EXPR | K::PAREN_EXPR | K::PREFIX_EXPR | K::COMPARISON => Place {
            // The right side of a comparison is a value.
            term: parent.is_some_and(|f| f.place.term)
                && !(under(&[K::COMPARISON]) && node.prev_sibling().is_some()),
            ..outer
        },
        K::ASSIGNMENT => Place {
            term: false,
            computed: under(&[K::LET_STAGE, K::COLUMNS_STAGE]),
            aggregates: under(&[K::GROUP_STAGE, K::TOP_STAGE]),
        },
        K::ARG_LIST => Place {
            computed: outer.computed || outer.aggregates,
            ..outer
        },
        // The `where` after an aggregate's argument: no form of it is known to be refused.
        K::WHERE_CLAUSE => Place::default(),
        _ => outer,
    }
}

/// Where the pattern of a `matches` comparison starts: the end of its operator.
fn pattern_start(node: &SyntaxNode) -> Option<usize> {
    let comparison = ast::Comparison::cast(node.clone())?;
    let operator = comparison.operator()?;
    (operator.kind() == K::MATCHES_KW).then(|| usize::from(operator.text_range().end()))
}

struct Walker<'s> {
    source: &'s str,
    ctx: Context,
    findings: Vec<Finding>,
    /// The `field = literal` comparisons of the top-level AND chain, in order (a rule body's; each
    /// pipeline of a hunt has its own).
    equalities: Vec<Equality>,
    /// An `or` or `||` stands somewhere in the query.
    saw_or: bool,
    /// Where the walk is in a hunt; `None` in a rule body.
    hunt: Option<pipeline::Hunt<'s>>,
}

impl Walker<'_> {
    fn push(&mut self, code: &'static str, severity: Severity, message: String, span: ByteSpan) {
        self.findings.push(Finding {
            code,
            severity,
            message,
            span,
            suggestion: None,
        });
    }

    fn error(&mut self, code: &'static str, message: String, span: ByteSpan) {
        self.push(code, Severity::Error, message, span);
    }

    fn warning(&mut self, code: &'static str, message: String, span: ByteSpan) {
        self.push(code, Severity::Warning, message, span);
    }

    /// The checks of a node, as the walk enters it. `above` is the stack of its ancestors.
    fn node(&mut self, node: &SyntaxNode, above: &[Frame]) {
        match node.kind() {
            K::QUERY if self.hunt.is_none() => {
                with_ast(node, |n: ast::Query| self.query(&n));
            }
            // Every `or` and `||` of a query that parses is the operator of one. One of a query
            // that does not parse can sit in an ERROR node instead, but the walk's findings of
            // such a query are dropped (`lib.rs`: a syntax error is the only finding).
            K::OR_EXPR => match &mut self.hunt {
                Some(hunt) => hunt.saw_or(),
                None => self.saw_or = true,
            },
            K::COMPARISON => with_ast(node, |n: ast::Comparison| {
                // In a hunt a comparison is a filter's where a term is.
                let term = self.hunt.is_none() || place(node, above).term;
                self.comparison(&n, term);
            }),
            K::PREFIX_EXPR => with_ast(node, |n: ast::PrefixExpr| {
                let term = self.hunt.is_none() || place(node, above).term;
                self.prefix(&n, term);
            }),
            K::SHORTCUT_FIELD => self.shortcut_field(node),
            K::FIELD_SET => with_ast(node, |n: ast::FieldSet| self.field_set(&n)),
            K::FIELD => with_ast(node, |n: ast::Field| self.field(&n)),
            K::CALL => with_ast(node, |n: ast::Call| self.call(n.name())),
            K::METHOD_CALL => with_ast(node, |n: ast::MethodCall| {
                self.call(n.name().filter(|_| n.arg_list().is_some()));
            }),
            K::LITERAL => with_ast(node, |n: ast::Literal| self.literal(&n, above)),
            K::REGEX_SHORTHAND => with_ast(node, |n: ast::RegexShorthand| self.shorthand(&n)),
            _ => {}
        }
    }

    /// `s1ql_shortcut_field`: anywhere in a rule body, after a `|` in a hunt.
    fn shortcut_field(&mut self, node: &SyntaxNode) {
        let refused = match &self.hunt {
            None => "in a rule body and disables the rule",
            Some(hunt) if hunt.stage().is_some() => "after a `|`",
            Some(_) => return,
        };
        self.error(
            codes::S1QL_SHORTCUT_FIELD,
            format!(
                "`{}` is a shortcut field: SentinelOne refuses it {refused} (`Don't understand \
                 [#]`); name the field",
                self.text(node.text_range())
            ),
            span(node.text_range()),
        );
    }

    /// The checks of a token, as the walk meets it.
    fn token(&mut self, token: &SyntaxToken) {
        match token.kind() {
            K::BACKTICK_NAME => self.backtick(token),
            K::DIRECTION => self.error(
                codes::S1QL_SORT_DIRECTION,
                format!(
                    "`{}` after a sort key is refused by SentinelOne (HTTP 400): `-` before the key \
                     sorts it downwards, and upwards is the default",
                    token.text()
                ),
                span(token.text_range()),
            ),
            K::LEGACY_OPERATOR => self.error(
                codes::S1QL_LEGACY_OPERATOR,
                format!(
                    "`{}` is an S1QL 1.0 operator: a 2.0 body accepts it and it never matches",
                    token.text()
                ),
                span(token.text_range()),
            ),
            _ => {}
        }
    }

    /// `s1ql_backtick`: the name to write bare, when the backticks hold one.
    fn backtick(&mut self, token: &SyntaxToken) {
        let name = token.text().trim_matches('`');
        let advice = if name.is_empty() || name.contains(char::is_whitespace) {
            "name the field without backticks".to_owned()
        } else {
            format!("write {name} bare")
        };
        let closed = token.text().len() > 1 && token.text().ends_with('`');
        self.error(
            codes::S1QL_BACKTICK,
            format!(
                "a backtick-quoted name is refused by SentinelOne (`Don't understand [`]`): \
                 {advice}{}",
                if closed {
                    ""
                } else {
                    " (the closing backtick is missing)"
                }
            ),
            span(token.text_range()),
        );
    }

    fn text(&self, range: TextRange) -> &str {
        self.source
            .get(usize::from(range.start())..usize::from(range.end()))
            .unwrap_or("")
    }

    /// The checks of the whole query: a bare `*`, and the two of a correlation sub-query.
    fn query(&mut self, query: &ast::Query) {
        let first = first_significant(query.syntax());
        if let Some(first) = &first {
            self.bare_star(first);
        }
        if let Some(expr) = query.expr() {
            self.equalities = self.equalities_of(&expr);
        }
        if self.ctx.sub_query {
            self.sub_query(first.as_ref());
        }
    }

    /// `s1ql_bare_star`, for the first token of a filter expression.
    fn bare_star(&mut self, first: &SyntaxToken) {
        if first.kind() == K::STAR
            && !matches!(
                next_significant(first).as_ref().map(SyntaxToken::kind),
                Some(K::CONTAINS_KW | K::MATCHES_KW)
            )
        {
            self.error(
                codes::S1QL_BARE_STAR,
                "a `*` that is not the left side of `contains` or `matches` is refused by \
                 SentinelOne (`Don't understand [*]`); presence is `field = *`"
                    .to_owned(),
                span(first.text_range()),
            );
        }
    }

    /// The equalities of the top-level AND chain `expr` is, if it is one.
    fn equalities_of(&self, expr: &ast::Expr) -> Vec<Equality> {
        let ast::Expr::AndExpr(and) = expr else {
            return Vec::new();
        };
        and.exprs()
            .filter_map(|term| match term {
                ast::Expr::Comparison(c) => self.equality(&c),
                _ => None,
            })
            .collect()
    }

    /// The two checks that apply only where Tide injects the text at a correlation sub-query.
    fn sub_query(&mut self, first: Option<&SyntaxToken>) {
        if let Some((at, _)) = self.source.char_indices().nth(SUBQUERY_MAX_CHARS) {
            self.error(
                codes::S1QL_SUBQUERY_TOO_LONG,
                format!(
                    "a correlation sub-query holds at most {SUBQUERY_MAX_CHARS} characters \
                     (SentinelOne: `sub_query exceeds maximum length of {SUBQUERY_MAX_CHARS} \
                     characters`); this one holds {}",
                    self.source.chars().count()
                ),
                ByteSpan::new(at, self.source.len()),
            );
        }
        if let Some(bang) = first.filter(|t| t.kind() == K::BANG) {
            self.warning(
                codes::S1QL_SUBQUERY_LEADING_NOT,
                "a correlation sub-query should not start with `!`: the API accepts it and the \
                 rule misbehaves; put the negation after a positive term"
                    .to_owned(),
                span(bang.text_range()),
            );
        }
    }

    /// `field = literal` in the top-level AND chain, kept for the contradiction check.
    fn equality(&self, c: &ast::Comparison) -> Option<Equality> {
        let op = c.operator()?;
        if !matches!(op.kind(), K::EQ | K::EQ_EQ) {
            return None;
        }
        let (Some(ast::Expr::Field(field)), Some(ast::Operand::Expr(rhs))) = (c.lhs(), c.rhs())
        else {
            return None;
        };
        // `resources[*].name = 'a' AND resources[*].name = 'b'`: `[*]` is any element, and two
        // elements can carry one value each.
        if field.accessors().next().is_some() {
            return None;
        }
        let key = match rhs {
            ast::Expr::Literal(lit) => literal_key(&lit, false),
            // A negative number is a prefix `-` and a number outside a list.
            ast::Expr::PrefixExpr(minus)
                if minus.operator().is_some_and(|o| o.kind() == K::MINUS) =>
            {
                match minus.operand() {
                    Some(ast::Expr::Literal(lit)) => literal_key(&lit, true),
                    _ => None,
                }
            }
            _ => None,
        };
        Some((
            self.text(field.syntax().text_range()).to_owned(),
            key?,
            span(c.syntax().text_range()),
        ))
    }

    /// `s1ql_contradiction` of a rule body: decided when the walk has seen the whole query.
    fn contradictions(&mut self) {
        if self.saw_or {
            return;
        }
        let equalities = std::mem::take(&mut self.equalities);
        for (path, at) in contradicted(&equalities) {
            self.contradiction(&path, at, "rule");
        }
    }

    fn contradiction(&mut self, path: &str, at: ByteSpan, what: &str) {
        self.error(
            codes::S1QL_CONTRADICTION,
            format!(
                "`{path}` is compared with `=` to two different values in an AND: no event \
                 carries both, so the {what} matches nothing; write `{path} in (…)` for either"
            ),
            at,
        );
    }

    /// The checks of a comparison; `term` is whether it is a filter's (always, in a rule body).
    fn comparison(&mut self, c: &ast::Comparison, term: bool) {
        let Some(op) = c.operator() else { return };
        let op_span = span(op.text_range());
        let lhs = c.lhs();
        let rhs = c.rhs();
        match op.kind() {
            K::EQ_ANYCASE if term => self.error(
                codes::S1QL_ANYCASE_EQ,
                format!(
                    "`{}` matches nothing on a populated field; write `in:anycase ('value')`",
                    op.text()
                ),
                op_span,
            ),
            K::BANG_EQ if matches!(rhs, Some(ast::Operand::Expr(ast::Expr::AllFields(_)))) => {
                self.error(
                    codes::S1QL_NOT_STAR,
                    "`field != *` is refused by SentinelOne (HTTP 400); absence is \
                     `!(field = *)`"
                        .to_owned(),
                    span(c.syntax().text_range()),
                );
            }
            K::EQ | K::EQ_EQ => {
                if let Some(ast::Operand::Expr(ast::Expr::Literal(lit))) = &rhs
                    && lit.value().is_some_and(|v| v.kind() == K::NULL_KW)
                    && self.refuses_null(lhs.as_ref(), term)
                {
                    self.error(
                        codes::S1QL_NULL_COMPARISON,
                        format!(
                            "`{} null` is refused in a {} (HTTP 500 `Illegal value [null]`); \
                             presence is `field = *`, absence `!(field = *)`",
                            op.text(),
                            if self.hunt.is_some() {
                                "filter before the first `limit`, `group` or `lookup`"
                            } else {
                                "rule body"
                            }
                        ),
                        span(c.syntax().text_range()),
                    );
                }
            }
            K::IN_KW if op.text() == "In" && matches!(rhs, Some(ast::Operand::List(_))) => {
                self.warning(
                    codes::S1QL_LEGACY_OPERATOR,
                    "`In (` is the 1.0 spelling: the 2.0 operator is `in`".to_owned(),
                    op_span,
                );
            }
            _ => {}
        }
        if let Some(not) = c.not_token() {
            self.error(
                codes::S1QL_UNPARENTHESISED_NEGATION,
                format!(
                    "`not {}` is not a negated comparison in S1QL and matches nothing: negate \
                     the comparison, `!(a {} …)`",
                    op.text(),
                    op.text()
                ),
                span(TextRange::new(
                    not.text_range().start(),
                    op.text_range().end(),
                )),
            );
        }
        if self.hunt.is_none()
            && matches!(op.kind(), K::CONTAINS_KW | K::MATCHES_KW)
            && let Some(ast::Expr::AllFields(star)) = &lhs
        {
            self.warning(
                codes::S1QL_ALL_FIELD_SEARCH,
                "`* contains` and `* matches` search every indexed field: valid, but slow in a \
                 rule body, and not valid in PowerQuery Alerts"
                    .to_owned(),
                span(star.syntax().text_range()),
            );
        }
        self.compared_values(&op, lhs.as_ref(), rhs.as_ref());
    }

    /// Whether SentinelOne refuses the comparison of `lhs` with `null`: anywhere in a rule body; in
    /// a hunt, of a field in a filter of the events.
    fn refuses_null(&self, lhs: Option<&ast::Expr>, term: bool) -> bool {
        self.hunt.as_ref().is_none_or(|hunt| {
            term && hunt.refuses_null() && matches!(lhs, Some(ast::Expr::Field(_)))
        })
    }

    /// The checks of the values a plain field path is compared with for equality. The path is read
    /// once for both, for every comparison of a query comes here.
    fn compared_values(
        &mut self,
        op: &SyntaxToken,
        lhs: Option<&ast::Expr>,
        rhs: Option<&ast::Operand>,
    ) {
        if !matches!(op.kind(), K::EQ | K::EQ_EQ | K::BANG_EQ | K::IN_KW) {
            return;
        }
        let (Some(ast::Expr::Field(field)), Some(rhs)) = (lhs, rhs) else {
            return;
        };
        let Some(name) = field.name().filter(|t| t.kind() == K::IDENT) else {
            return;
        };
        if field.accessors().next().is_some() {
            return;
        }
        let path = name.text();
        // After a stage that makes columns of its own, a name is a column's and not the event's.
        if self
            .hunt
            .as_ref()
            .is_some_and(|hunt| !hunt.is_event_field(path))
        {
            return;
        }
        if path == "event.type" || path == "event.category" {
            self.event_type_case(op, path, rhs);
        } else {
            self.ocsf_value(path, rhs);
        }
    }

    /// `s1ql_ocsf_value`: each literal the OCSF enum attribute `path` ([`ocsf_enum`]) is compared
    /// with that OCSF does not give it.
    fn ocsf_value(&mut self, path: &str, rhs: &ast::Operand) {
        // The gate comes first: most comparisons end at its first test, before a literal is decoded.
        let Some(attribute) = ocsf_enum(path) else {
            return;
        };
        let literals: Vec<(Held, TextRange)> = match rhs {
            ast::Operand::Expr(rhs) => held_operand(rhs).into_iter().collect(),
            ast::Operand::List(list) => list
                .literals()
                .filter_map(|lit| Some((held(&lit, false)?, lit.syntax().text_range())))
                .collect(),
        };
        let values = attribute.enum_values();
        let version = opentide_ocsf::catalog().version();
        for (literal, range) in literals {
            let (what, suggestion) = match literal {
                Held::Number(number) => {
                    if number.is_some_and(|n| {
                        values.iter().any(|v| v.number() == Some(n))
                            || opentide_ocsf::is_unheld_extension_uid(attribute.name(), n)
                    }) {
                        continue;
                    }
                    let what = format!(
                        "`{}` is not a value of `{path}` in OCSF {version}",
                        self.text(range)
                    );
                    (what, None)
                }
                Held::Text(text) => captioned(&attribute, path, version, &text),
            };
            let meant = suggestion
                .as_ref()
                .map(|s| format!("; did you mean `{s}`?"))
                .unwrap_or_default();
            self.findings.push(Finding {
                code: codes::S1QL_OCSF_VALUE,
                severity: Severity::Hint,
                message: format!(
                    "{what} (it takes {}), so an OCSF-normalised event never carries it{meant} \
                     (other sources may have a field of this name, so this is a hint)",
                    opentide_ocsf::listed(&values)
                ),
                span: span(range),
                suggestion,
            });
        }
    }

    /// `s1ql_event_type_case`: a string that is a documented value of `path` (`event.type` or
    /// `event.category`) only without regard to case.
    fn event_type_case(&mut self, op: &SyntaxToken, path: &str, rhs: &ast::Operand) {
        if op.kind() == K::IN_KW && op.text().to_ascii_lowercase().ends_with(":anycase") {
            return;
        }
        let literals: Vec<ast::Literal> = match rhs {
            ast::Operand::Expr(ast::Expr::Literal(l)) => vec![l.clone()],
            ast::Operand::Expr(_) => return,
            ast::Operand::List(list) => list.literals().collect(),
        };
        let catalog = Catalog::cached();
        for lit in literals {
            let Some(value) = lit.value() else { continue };
            let Some(text) = string_value(&value) else {
                continue;
            };
            if let Some(known) = catalog.folded_value(path, &text) {
                self.warning(
                    codes::S1QL_EVENT_TYPE_CASE,
                    format!(
                        "`{path}` is matched exactly: `{text}` matches nothing, the value is \
                         `{}`",
                        known.value
                    ),
                    span(lit.syntax().text_range()),
                );
            }
        }
    }

    /// `s1ql_unparenthesised_negation` for a prefix `!` or `not` before a field path. `!field` is a
    /// value in a hunt where it is no `term` of a filter; `not field = …` is wrong everywhere.
    fn prefix(&mut self, n: &ast::PrefixExpr, term: bool) {
        let (Some(op), Some(ast::Expr::Field(field))) = (n.operator(), n.operand()) else {
            return;
        };
        let flagged = match op.kind() {
            K::BANG => term,
            K::NOT_KW => n
                .syntax()
                .last_token()
                .and_then(|last| next_significant(&last))
                .is_some_and(|t| {
                    matches!(
                        t.kind(),
                        K::EQ
                            | K::EQ_EQ
                            | K::BANG_EQ
                            | K::IN_KW
                            | K::CONTAINS_KW
                            | K::MATCHES_KW
                            | K::STARTS_WITH_KW
                            | K::ENDS_WITH_KW
                    )
                }),
            _ => false,
        };
        if flagged {
            let name = self.text(field.syntax().text_range()).to_owned();
            self.error(
                codes::S1QL_UNPARENTHESISED_NEGATION,
                format!(
                    "`{} {name}` negates the field, not the comparison: SentinelOne matches \
                     nothing or every event; write `{}(…)` around the whole comparison",
                    op.text(),
                    if op.kind() == K::BANG { "!" } else { "not " }
                ),
                span(n.syntax().text_range()),
            );
        }
    }

    /// `s1ql_any_quoted_field`: a string in the field list of `any()` or `all()`.
    fn field_set(&mut self, n: &ast::FieldSet) {
        for arg in n.field_args() {
            if let ast::FieldArg::Literal(lit) = arg {
                self.quoted_field(&lit);
            }
        }
    }

    fn quoted_field(&mut self, lit: &ast::Literal) {
        self.error(
            codes::S1QL_ANY_QUOTED_FIELD,
            "a quoted name in `any()` or `all()` is refused by SentinelOne (HTTP 400 `Expected \
             \")\"`); write the name bare, escaping a space as `\\ `"
                .to_owned(),
            span(lit.syntax().text_range()),
        );
    }

    /// The checks of a field path: an indexed array, a bracketed key, a hyphenated name.
    fn field(&mut self, n: &ast::Field) {
        let mut accessed = false;
        for accessor in n.accessors() {
            accessed = true;
            let Some(key) = accessor.key() else { continue };
            match key.kind() {
                K::NUMBER => self.error(
                    codes::S1QL_INDEXED_ARRAY,
                    format!(
                        "`[{}]` indexes an array, which SentinelOne refuses (HTTP 400); use the \
                         `[*]` wildcard accessor",
                        key.text()
                    ),
                    span(accessor.syntax().text_range()),
                ),
                K::STRING | K::RAW_STRING | K::TRIPLE_STRING => self.error(
                    codes::S1QL_BRACKET_KEY,
                    "a bracketed key is refused by SentinelOne (HTTP 400); write the key as a \
                     path segment"
                        .to_owned(),
                    span(accessor.syntax().text_range()),
                ),
                _ => {}
            }
        }
        let Some(name) = n.name().filter(|t| t.kind() == K::IDENT) else {
            return;
        };
        if let Some(hunt) = &self.hunt
            && let Some(part) = hunt.ambiguous(name.text())
        {
            let spaced = name.text().replacen('-', " - ", 1);
            let message = format!(
                "`{}` is ambiguous: `{part}` is a name this query uses, so the `-` could be a minus \
                 (SentinelOne: HTTP 400 `Identifier is ambiguous`); write `{spaced}` to subtract",
                name.text()
            );
            self.findings.push(Finding {
                code: codes::S1QL_AMBIGUOUS_HYPHEN,
                severity: Severity::Error,
                message,
                span: span(name.text_range()),
                suggestion: Some(spaced),
            });
            return;
        }
        // `$name` is a field SentinelOne's schema does not document.
        if self.hunt.is_some() && n.dollar_token().is_some() {
            return;
        }
        let joined = hyphenated(name.text());
        if joined && Catalog::cached().field(name.text()).is_none() {
            self.warning(
                codes::S1QL_HYPHEN_FIELD,
                format!(
                    "`{}` is read as one field name, null unless such a field exists; to \
                     subtract, put spaces around the `-`",
                    name.text()
                ),
                span(name.text_range()),
            );
        }
        if self
            .hunt
            .as_ref()
            .is_some_and(|hunt| !is_event_field(hunt, n))
        {
            return;
        }
        if let Some(near) = near_miss_field(n, name.text(), accessed || joined) {
            self.findings.push(Finding {
                code: codes::S1QL_FIELD_NEAR_MISS,
                severity: Severity::Hint,
                message: format!(
                    "`{}` is not a field of SentinelOne's documented schema; did you mean `{near}`? \
                     (third-party sources carry fields of their own, so this is a hint)",
                    name.text()
                ),
                span: span(name.text_range()),
                suggestion: Some(near.to_owned()),
            });
        } else if !(accessed || joined)
            && let Some(fixed) = ocsf_near_miss(name.text())
        {
            self.findings.push(Finding {
                code: codes::S1QL_OCSF_FIELD,
                severity: Severity::Hint,
                message: format!(
                    "`{}` is not an OCSF attribute path; did you mean `{fixed}`? (OCSF fixes its \
                     attribute names, so a misspelling never matches an OCSF-normalised event; \
                     other sources carry fields of their own, so this is a hint)",
                    name.text()
                ),
                span: span(name.text_range()),
                suggestion: Some(fixed),
            });
        }
    }

    /// `s1ql_unknown_function`: a call the functions catalogue does not list.
    fn call(&mut self, name: Option<SyntaxToken>) {
        let Some(name) = name else { return };
        let last = name.text().rsplit('.').next().unwrap_or(name.text());
        // In a hunt `any(…)` and `all(…)` are calls where a stage computes values.
        if self.hunt.is_some()
            && (last.eq_ignore_ascii_case("any") || last.eq_ignore_ascii_case("all"))
        {
            return;
        }
        if !Catalog::cached().has_function(last, self.hunt.is_some()) {
            self.error(
                codes::S1QL_UNKNOWN_FUNCTION,
                format!("`{last}` is not a function of S1QL 2.0: SentinelOne answers HTTP 400 `Unknown function`"),
                span(name.text_range()),
            );
        }
    }

    /// The checks of a literal: a pattern's backslashes, dots and length, a plain string's
    /// backslashes, a string that stands as a field.
    fn literal(&mut self, lit: &ast::Literal, above: &[Frame]) {
        let Some(value) = lit.value() else { return };
        let at = span(lit.syntax().text_range());
        let start = at.start;
        let (parent, grand) = match above {
            [.., g, p] => (Some(p), Some(g)),
            [p] => (Some(p), None),
            [] => (None, None),
        };
        let in_pattern = |f: &Frame| f.pattern_from.is_some_and(|from| start >= from);
        let pattern = parent
            .is_some_and(|p| in_pattern(p) || (p.kind == K::LIST && grand.is_some_and(in_pattern)));
        match value.kind() {
            K::STRING | K::RAW_STRING | K::TRIPLE_STRING => {}
            _ => return,
        }
        let Some(inner) = string_inner(&value) else {
            return;
        };
        if pattern {
            self.pattern(&value, inner, at);
        } else {
            if value.kind() == K::STRING && has_literal_backslash(inner) {
                self.warning(
                    codes::S1QL_LITERAL_BACKSLASH,
                    "a single backslash in a string is read as an escape and dropped, so \
                     the value is not the text written: double it, or use a raw string `r'…'`"
                        .to_owned(),
                    at,
                );
            }
            // A string where a field stands: a whole term of the top level, or the left side of
            // a comparison outside any group.
            let top = parent.is_some_and(|p| {
                (matches!(p.kind, K::QUERY | K::AND_EXPR | K::OR_EXPR)
                    || (p.kind == K::COMPARISON && is_left_side(lit))
                    || matches!(
                        p.kind,
                        K::SUBQUERY | K::BRANCH | K::FILTER_STAGE | K::SORT_KEY
                    )
                    // `columns "a[0]" = x` names a column.
                    || (p.kind == K::ASSIGNMENT && lit.syntax().prev_sibling_or_token().is_none()))
                    && !p.grouped
            });
            if top && indexed_name(inner) {
                self.error(
                    codes::S1QL_INDEXED_ARRAY,
                    "a quoted indexed array name is refused by SentinelOne (HTTP 400); use the \
                     `[*]` wildcard accessor"
                        .to_owned(),
                    at,
                );
            }
        }
    }

    /// The checks of a `$"…"` shorthand, a pattern whose backslashes are single-escaped: its
    /// length and its dots, on the text as written. No backslash check: nothing drops one.
    fn shorthand(&mut self, n: &ast::RegexShorthand) {
        let Some(token) = n.regex_string_token() else {
            return;
        };
        let Some(inner) = string_inner(&token) else {
            return;
        };
        self.pattern(&token, inner, span(token.text_range()));
    }

    /// The checks of the pattern of a `matches`.
    fn pattern(&mut self, token: &SyntaxToken, inner: &str, at: ByteSpan) {
        let plain = token.kind() == K::STRING;
        let decoded = if plain {
            decode(inner)
        } else {
            inner.to_owned()
        };
        if decoded.len() > REGEX_MAX_BYTES {
            self.error(
                codes::S1QL_REGEX_TOO_LONG,
                format!(
                    "a `matches` pattern holds at most {REGEX_MAX_BYTES} bytes; this one holds {}",
                    decoded.len()
                ),
                at,
            );
        }
        let mut backslash = false;
        if plain && let Some((severity, what)) = dropped_backslash(inner) {
            backslash = true;
            self.push(
                codes::S1QL_REGEX_BACKSLASH,
                severity,
                format!(
                    "in a `matches` pattern a single backslash is dropped by the string \
                     before the regex sees it (`\\{what}` reaches the regex as `{what}`): \
                     double it, `\\\\{what}`, or use a raw string"
                ),
                at,
            );
        }
        if !backslash && has_regex_dot(&decoded) {
            self.warning(
                codes::S1QL_REGEX_DOT,
                "an unescaped `.` between two word characters matches any character; escape \
                 it as `\\\\.`"
                    .to_owned(),
                at,
            );
        }
    }
}

/// The fields compared to two different literals in `equalities`, each where the second one stands.
fn contradicted(equalities: &[Equality]) -> Vec<(String, ByteSpan)> {
    let mut first: HashMap<&str, &Key> = HashMap::new();
    let mut reported: HashSet<&str> = HashSet::new();
    let mut found = Vec::new();
    for (path, key, at) in equalities {
        match first.get(path.as_str()) {
            None => {
                first.insert(path, key);
            }
            Some(seen) if *seen != key && reported.insert(path.as_str()) => {
                found.push((path.clone(), *at));
            }
            Some(_) => {}
        }
    }
    found
}

/// Whether `lit` is the left side of its comparison.
fn is_left_side(lit: &ast::Literal) -> bool {
    lit.syntax()
        .parent()
        .and_then(ast::Comparison::cast)
        .and_then(|c| c.lhs())
        .is_some_and(|lhs| lhs.syntax() == lit.syntax())
}

/// The typed node `N` of `node`, if it is one, handed to `check`.
fn with_ast<N: AstNode<Language = Lang>>(node: &SyntaxNode, check: impl FnOnce(N)) {
    if let Some(n) = N::cast(node.clone()) {
        check(n);
    }
}

/// The first token of `node` that is not trivia.
fn first_significant(node: &SyntaxNode) -> Option<SyntaxToken> {
    let mut token = node.first_token();
    while let Some(t) = token {
        if !t.kind().is_trivia() {
            return Some(t);
        }
        token = t.next_token();
    }
    None
}

/// The token after `token` that is not trivia.
fn next_significant(token: &SyntaxToken) -> Option<SyntaxToken> {
    let mut next = token.next_token();
    while let Some(t) = next {
        if !t.kind().is_trivia() {
            return Some(t);
        }
        next = t.next_token();
    }
    None
}

/// The text of the string `token` holds (a quoted or raw or triple-quoted string), decoded.
pub(crate) fn string_value(token: &SyntaxToken) -> Option<String> {
    let inner = string_inner(token)?;
    Some(if token.kind() == K::STRING {
        decode(inner)
    } else {
        inner.to_owned()
    })
}

/// The text between the quotes of a string token.
fn string_inner(token: &SyntaxToken) -> Option<&str> {
    let text = token.text();
    let (open, close) = match token.kind() {
        K::STRING => (1, 1),
        K::RAW_STRING => (2, 1),
        K::TRIPLE_STRING => (3, 3),
        K::REGEX_STRING => (2, 1),
        _ => return None,
    };
    text.get(open..text.len().checked_sub(close)?)
}

/// A string's value: `\\`, `\'` and `\"` are the character, and a backslash before anything
/// else is dropped.
pub(crate) fn decode(inner: &str) -> String {
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            if let Some(next) = chars.next() {
                out.push(next);
            }
        } else {
            out.push(c);
        }
    }
    out
}

/// Whether a plain string holds a single backslash: one not followed by `\`, `'` or `"`.
fn has_literal_backslash(inner: &str) -> bool {
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c == '\\' && !matches!(chars.next(), Some('\\' | '\'' | '"')) {
            return true;
        }
    }
    false
}

/// The first backslash of a pattern's source the string drops, with its severity and the
/// character it stood before: error before a letter, a digit, a regex operator, a `-` inside
/// `[…]` or the end; warning before other punctuation, but `/`, `:` and a `-` outside `[…]`,
/// whose regex is the same.
fn dropped_backslash(inner: &str) -> Option<(Severity, String)> {
    let mut found: Option<(Severity, String)> = None;
    let mut in_class = false;
    // The regex reads the next character as escaped: a `\\` the string keeps is a backslash
    // for it, and `\\[` is a bracket, not the start of a class.
    let mut escaped = false;
    let mut chars = inner.chars().peekable();
    while let Some(c) = chars.next() {
        let was_escaped = std::mem::take(&mut escaped);
        match c {
            '\\' => match chars.next() {
                // The string keeps these: they are the character, not an escape for the regex.
                Some('\\') => escaped = !was_escaped,
                Some('\'' | '"') => {}
                None => return Some((Severity::Error, "end of the pattern".to_owned())),
                Some(next) => {
                    let severity = if next.is_alphanumeric()
                        || "+*?()[]{}|^$".contains(next)
                        || (next == '-' && in_class)
                    {
                        Some(Severity::Error)
                    } else if next.is_ascii_punctuation() && !matches!(next, '/' | ':' | '-') {
                        Some(Severity::Warning)
                    } else {
                        None
                    };
                    if let Some(severity) = severity {
                        if severity == Severity::Error {
                            return Some((severity, next.to_string()));
                        }
                        found.get_or_insert((severity, next.to_string()));
                    }
                }
            },
            '[' if !was_escaped => in_class = true,
            ']' if !was_escaped => in_class = false,
            _ => {}
        }
    }
    found
}

/// Whether a decoded pattern holds an unescaped `.` between two word characters, outside a
/// character class.
fn has_regex_dot(pattern: &str) -> bool {
    let chars: Vec<char> = pattern.chars().collect();
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut in_class = false;
    let mut i = 0;
    while i < chars.len() {
        match chars[i] {
            '\\' => i += 1,
            '[' => in_class = true,
            ']' => in_class = false,
            '.' if !in_class
                && i > 0
                && chars.get(i - 1).is_some_and(|&c| word(c))
                && chars.get(i + 1).is_some_and(|&c| word(c)) =>
            {
                return true;
            }
            _ => {}
        }
        i += 1;
    }
    false
}

/// The most edits a field path of `len` characters may be from a catalogued field and still be a
/// near miss: one, two from 16 characters (the bound `opentide-ecs` uses for ECS fields).
const fn near_miss_edits(len: usize) -> usize {
    if len >= 16 { 2 } else { 1 }
}

/// The catalogued field `name` is a near miss of: `name` is a whole path (no accessor, no escape,
/// no hyphen join), not itself catalogued, and within [`near_miss_edits`] edits of a catalogued
/// field (the optimal string alignment distance over its characters, a swapped pair one edit,
/// case significant); among those within the bound, [`opentide_core::suggest::best`] chooses.
///
/// When the name's first segment (the text before its first `.`) is the first segment of a
/// catalogued field, only the fields under that segment are candidates: `osSrc.process.pid` is a
/// field of the OS-source process, two edits from `src.process.pid` and not a typo of it.
///
/// A one-segment name (no `.`, no `:`) is a field only where a comparison or `any()`/`all()`
/// makes it one: elsewhere a bare word is a text search (`message` is catalogued, `messages` a
/// word), so it is not a near miss of anything.
///
/// `excluded` is whether the caller has found that the field has an accessor or a hyphen join
/// ([`hyphenated`]), which leave it no near miss.
fn near_miss_field(field: &ast::Field, name: &str, excluded: bool) -> Option<&'static str> {
    if excluded || name.contains('\\') {
        return None;
    }
    let catalog = Catalog::cached();
    if catalog.field(name).is_some() {
        return None;
    }
    if !name.contains(['.', ':']) && !is_field_position(field) {
        return None;
    }
    // A guard: a path OCSF resolves is an OCSF-normalised event's field, never a typo of an EDR
    // one. No pair of the current catalogues triggers it (the sweep of
    // `a_field_has_one_finding_and_a_real_ocsf_path_is_no_sentinelone_near_miss` finds none), so
    // it holds only if the catalogues change and that sweep fails. Read after the cheap
    // rejections above: a lookup with no allocation.
    opentide_ocsf::first_miss(name)?;
    nearest(name)
}

/// `s1ql_ocsf_field`: the OCSF attribute path `name` is a near miss of, when it is one.
///
/// SentinelOne AI SIEM keeps the OCSF attributes of a normalised event at the event root with no
/// prefix, beside its own EDR fields and the producer's `unmapped.*`, so the root is not a closed
/// namespace and only a near miss is a finding: `name` is a whole path (the caller has excluded an
/// accessor and a hyphen join; no escape, no `:`), has a `.` (a one-segment name is a bare word
/// or a comparison's left side, never reported here), does not start with the first segment of a
/// catalogued field (those are [`near_miss_field`]'s), and the one segment OCSF's catalogue lacks
/// ([`opentide_ocsf::first_miss`]) has a near miss under its parent whose replacement makes the
/// whole path resolve. A scalar parent (`severity_id.foo`) and a miss that stays a miss further
/// on have no finding.
///
/// The common names stop at the first three tests or at `first_miss`, none of which allocates;
/// the near miss is computed after a miss only.
///
/// Verus: out of scope (rule 1): a near-miss check over OCSF's catalogue: no exact spec ("a good
/// suggestion"), held by unit tests.
fn ocsf_near_miss(name: &str) -> Option<String> {
    if !name.contains('.') || name.contains([':', '\\']) || under_catalogued_root(name) {
        return None;
    }
    let missed = opentide_ocsf::first_miss(name)?;
    if missed == 0 && !root_in_reach(first_segment(name)) {
        return None;
    }
    // The path with the missed segment replaced by its near miss (`None` under a scalar parent:
    // `severity_id.foo` is no typo of anything), which must resolve whole.
    let error = opentide_ocsf::resolve(name).err()?;
    let fixed = error.suggestion?;
    // `opentide_ocsf::near_miss` folds the case; the specification (1.2) counts the edits as
    // written, like `s1ql_field_near_miss`: a segment in other case than the attribute's is as
    // many edits as it has letters that differ.
    let suggested = fixed.split('.').nth(error.segment_index)?;
    let chars = if error.segment.is_ascii() {
        error.segment.len()
    } else {
        error.segment.chars().count()
    };
    if !within(&error.segment, suggested, near_miss_edits(chars)) {
        return None;
    }
    opentide_ocsf::resolve(&fixed).ok()?;
    Some(fixed)
}

/// The OCSF attribute `path` names when its numbers are a fixed list (`severity_id`, `class_uid`,
/// `actor.user.type_id`), for `s1ql_ocsf_value` and the hover of such a number: a path that is not
/// under one of SentinelOne's own roots, that OCSF resolves, not in a free-form value, to an
/// integer with an enum. An escape, a `:` or a hyphen is in no OCSF name, so a path that holds one
/// does not resolve.
///
/// Unlike `s1ql_ocsf_field`, a one-segment name counts: it is the left side of a comparison, so it
/// is a field, and the ids of an event are at its root.
///
/// The name attributes (`class_name`, `severity`) are left out: they are text any source writes at
/// the shared root, where an id's name is OCSF's own.
pub(crate) fn ocsf_enum(path: &str) -> Option<opentide_ocsf::Resolved> {
    // `first_miss` allocates nothing and searches no near miss, as `resolve` does for a miss.
    if under_catalogued_root(path) || opentide_ocsf::first_miss(path).is_some() {
        return None;
    }
    let resolved = opentide_ocsf::resolve(path).ok()?;
    let numeric = matches!(resolved.kind, ValueKind::Integer | ValueKind::Long);
    // A path in a free-form value has no enum.
    (numeric && !resolved.enum_values().is_empty()).then_some(resolved)
}

/// What a literal compared with a numeric field is.
enum Held {
    /// A number, or a string S1QL reads as one; `None` when it is no integer (`4.5`, or one too
    /// large for any enum).
    Number(Option<i64>),
    /// Any other string.
    Text(String),
}

/// The literal the right side of a comparison is, with the range that holds its sign: `7`, `'7'`,
/// `-1`. A negative number is a prefix `-` and a number outside a list.
fn held_operand(rhs: &ast::Expr) -> Option<(Held, TextRange)> {
    let (literal, negated) = match rhs {
        ast::Expr::Literal(lit) => (lit.clone(), false),
        ast::Expr::PrefixExpr(minus) if minus.operator()?.kind() == K::MINUS => {
            match minus.operand()? {
                ast::Expr::Literal(lit) => (lit, true),
                _ => return None,
            }
        }
        _ => return None,
    };
    Some((held(&literal, negated)?, rhs.syntax().text_range()))
}

/// `lit` as a numeric field is compared with it; `None` for a boolean, `null` and the negation of
/// a string, which are no value of the field's to check.
fn held(lit: &ast::Literal, negated: bool) -> Option<Held> {
    let value = lit.value()?;
    let negative = negated || lit.sign().is_some();
    match value.kind() {
        K::NUMBER => Some(Held::Number(
            integer(&value.text().replace('_', "")).map(|n| if negative { -n } else { n }),
        )),
        K::STRING | K::RAW_STRING | K::TRIPLE_STRING if !negative => {
            let text = string_value(&value)?;
            Some(if numeric(&text).is_some() {
                Held::Number(integer(&text))
            } else {
                Held::Text(text)
            })
        }
        _ => None,
    }
}

/// The integer a number equals: `4`, `4.0`; `None` for `4.5`.
pub(crate) fn integer(text: &str) -> Option<i64> {
    let (whole, fraction) = text.split_once('.').unwrap_or((text, ""));
    if fraction.bytes().any(|digit| digit != b'0') {
        return None;
    }
    whole.parse().ok()
}

/// What is wrong with the string `text` where `attribute` holds a number, and the number to write
/// when the string is the caption of exactly one: `'High'` is 4 of `severity_id`, and `'Create'`
/// is 1 or 6 of `activity_id`, by the event's class.
fn captioned(
    attribute: &opentide_ocsf::Resolved,
    path: &str,
    version: &str,
    text: &str,
) -> (String, Option<String>) {
    let captions = attribute.captions();
    let mut same: Vec<_> = captions
        .iter()
        .filter(|v| v.caption.eq_ignore_ascii_case(text))
        .collect();
    // In order of number: one number captioned twice, in two cases, is one.
    same.dedup_by_key(|v| v.number());
    let holds = format!("`{path}` holds a number in OCSF {version}");
    let Some(first) = same.first() else {
        return (format!("this string is no number, and {holds}"), None);
    };
    let numbers: Vec<&str> = same.iter().map(|v| v.value.as_str()).collect();
    let by_class = if numbers.len() > 1 {
        ", by the event's class"
    } else {
        ""
    };
    let what = format!(
        "`{}` is the caption of {}{by_class}, and {holds}",
        first.caption,
        numbers.join(" or ")
    );
    (what, (numbers.len() == 1).then(|| first.value.clone()))
}

/// A pure rejection gate for a miss at the first segment: false only when no attribute of the
/// event root is within `opentide_ocsf::near_miss`'s threshold of `segment`, so `near_miss` (and
/// the `resolve` that calls it) would find nothing. No allocation.
///
/// `near_miss` measures the optimal string alignment distance of the lower-cased texts, one edit
/// allowed, two from 16 bytes. The root attributes are ASCII and lower case, so for a segment
/// that is ASCII with no upper-case letter the gate is exactly that (the same bound, the bytes'
/// length as the screen, [`within`] over the same characters). A segment with an upper-case or
/// non-ASCII character would need a lower-cased copy: it is never rejected, a superset (the
/// caller then holds the edits as written, case-sensitively, so such a segment rarely survives).
pub(crate) fn root_in_reach(segment: &str) -> bool {
    static ROOTS: OnceLock<Vec<&'static str>> = OnceLock::new();
    if !segment.is_ascii() || segment.bytes().any(|b| b.is_ascii_uppercase()) {
        return true;
    }
    // The root attributes, shortest first.
    let roots = ROOTS.get_or_init(|| {
        let mut roots: Vec<&'static str> = opentide_ocsf::catalog()
            .root_attributes()
            .iter()
            .map(String::as_str)
            .collect();
        roots.sort_by_key(|r| (r.len(), *r));
        roots
    });
    let limit = near_miss_edits(segment.len());
    let from = roots.partition_point(|r| r.len() < segment.len().saturating_sub(limit));
    let to = roots.partition_point(|r| r.len() <= segment.len() + limit);
    roots[from..to].iter().any(|r| within(r, segment, limit))
}

/// Whether the first segment of `path` is the first segment of a catalogued field (`src`, `osSrc`,
/// `event`): a path SentinelOne's own schema owns, which OCSF's catalogue does not read.
pub(crate) fn under_catalogued_root(path: &str) -> bool {
    FieldIndex::cached().roots.contains_key(first_segment(path))
}

/// The catalogued field closest to `name` within [`near_miss_edits`] edits, by the rules of
/// [`near_miss_field`] for a name that passed its checks.
pub(crate) fn nearest(name: &str) -> Option<&'static str> {
    let len = if name.is_ascii() {
        name.len()
    } else {
        name.chars().count()
    };
    let limit = near_miss_edits(len);
    let mut near = FieldIndex::cached()
        .candidates(first_segment(name), len, limit)
        .iter()
        .filter(|entry| within(entry.name, name, limit))
        .map(|entry| entry.name);
    // `best` of one candidate is that candidate: it is only called to choose between two.
    let first = near.next()?;
    match near.next() {
        None => Some(first),
        Some(second) => opentide_core::suggest::best(name, [first, second].into_iter().chain(near)),
    }
}

/// One catalogued field, measured once.
#[derive(Clone, Copy)]
struct Entry {
    name: &'static str,
    /// The name's length in characters.
    chars: usize,
}

/// The catalogued fields grouped by first segment, each group (and the whole) in order of length,
/// built once: a lookup reads only the fields of the name's root, and of the lengths a near miss
/// can have, where it used to measure every field of the catalogue.
struct FieldIndex {
    /// Every field, shortest first.
    all: Vec<Entry>,
    /// The fields under each first segment, shortest first, in order of segment.
    roots: BTreeMap<&'static str, Vec<Entry>>,
}

impl FieldIndex {
    fn cached() -> &'static Self {
        static INDEX: OnceLock<FieldIndex> = OnceLock::new();
        INDEX.get_or_init(|| {
            let mut all: Vec<Entry> = Catalog::cached()
                .fields
                .iter()
                .map(|f| Entry {
                    name: f.name.as_str(),
                    chars: f.name.chars().count(),
                })
                .collect();
            all.sort_by_key(|e| (e.chars, e.name));
            let mut roots: BTreeMap<&'static str, Vec<Entry>> = BTreeMap::new();
            for entry in &all {
                roots
                    .entry(first_segment(entry.name))
                    .or_default()
                    .push(*entry);
            }
            FieldIndex { all, roots }
        })
    }

    /// The fields a name under `root` of `len` characters can be a near miss of, within `limit`
    /// edits: the fields under `root` when there are any, else every field, of a length within
    /// `limit` of `len`.
    fn candidates(&self, root: &str, len: usize, limit: usize) -> &[Entry] {
        let group = self
            .roots
            .get(root)
            .map_or(self.all.as_slice(), Vec::as_slice);
        let from = group.partition_point(|e| e.chars < len.saturating_sub(limit));
        let to = group.partition_point(|e| e.chars <= len + limit);
        &group[from..to]
    }
}

/// Whether `a` and `b` are within `limit` edits of each other, the optimal string alignment
/// distance over characters (`strsim::osa_distance(a, b) <= limit`).
///
/// For ASCII text the text the two share at both ends is set aside first (it changes no distance).
/// With one edit allowed what remains decides it by its shape, with no distance computed: one edit
/// changes at most two characters of each side, and all of them lie between the shared ends. With
/// two edits the edits may lie far apart, so the remainders are measured.
pub(crate) fn within(one: &str, other: &str, limit: usize) -> bool {
    if !(one.is_ascii() && other.is_ascii()) {
        return strsim::osa_distance(one, other) <= limit;
    }
    let (left, right) = (one.as_bytes(), other.as_bytes());
    let head = left.iter().zip(right).take_while(|(l, r)| l == r).count();
    let tail = left[head..]
        .iter()
        .rev()
        .zip(right[head..].iter().rev())
        .take_while(|(l, r)| l == r)
        .count();
    let left = &left[head..left.len() - tail];
    let right = &right[head..right.len() - tail];
    if limit == 1 {
        // Neither remainder starts, or ends, with the other's character: an insertion, a deletion
        // or a substitution is one character against none or one, and a swapped pair is two
        // against two that read each other's way round.
        return match (left, right) {
            ([] | [_], [] | [_]) => true,
            ([first, second], [third, fourth]) => first == fourth && second == third,
            _ => false,
        };
    }
    if left.len().max(right.len()) > BOUNDED_MAX {
        return strsim::osa_distance(one, other) <= limit;
    }
    bounded_osa(left, right, limit)
}

/// The longest remainder [`bounded_osa`] measures on the stack.
const BOUNDED_MAX: usize = 48;

/// `strsim::osa_distance(left, right) <= limit` for ASCII text of at most [`BOUNDED_MAX`] bytes
/// each, without an allocation: only the cells of the table within `limit` of its diagonal can be
/// within the limit, values past it are all "over", and the walk stops once two rows in a row are
/// over (a swapped pair reaches back two rows).
fn bounded_osa(left: &[u8], right: &[u8], limit: usize) -> bool {
    let (rows, cols) = (left.len(), right.len());
    if rows.abs_diff(cols) > limit {
        return false;
    }
    // Values are kept at `over`, one past the limit: all that matters is whether one is within it.
    let over = u8::try_from(limit + 1).unwrap_or(u8::MAX);
    let step = |value: u8| value.saturating_add(1).min(over);
    let at = |count: usize| u8::try_from(count).unwrap_or(u8::MAX).min(over);
    let mut two_back = [over; BOUNDED_MAX + 1];
    let mut one_back = [over; BOUNDED_MAX + 1];
    let mut current = [over; BOUNDED_MAX + 1];
    for (col, cell) in one_back.iter_mut().enumerate().take(cols + 1) {
        *cell = at(col);
    }
    let mut previous_over = false;
    for row in 1..=rows {
        current[..=cols].fill(over);
        current[0] = at(row);
        let mut least = current[0];
        for col in row.saturating_sub(limit).max(1)..=(row + limit).min(cols) {
            let mut value = step(one_back[col]).min(step(current[col - 1]));
            value = value.min(one_back[col - 1] + u8::from(left[row - 1] != right[col - 1]));
            if row > 1
                && col > 1
                && left[row - 1] == right[col - 2]
                && left[row - 2] == right[col - 1]
            {
                value = value.min(step(two_back[col - 2]));
            }
            current[col] = value.min(over);
            least = least.min(current[col]);
        }
        let row_over = usize::from(least) > limit;
        if row_over && previous_over {
            return false;
        }
        previous_over = row_over;
        two_back = one_back;
        one_back = current;
    }
    usize::from(one_back[cols]) <= limit
}

/// The text of a field path before its first `.`: the whole path when it has none.
fn first_segment(path: &str) -> &str {
    path.split_once('.').map_or(path, |(first, _)| first)
}

/// Whether `field` is one of the events a hunt reads, not a name one of its stages made.
fn is_event_field(hunt: &pipeline::Hunt<'_>, field: &ast::Field) -> bool {
    field
        .name()
        .is_some_and(|name| hunt.is_event_field(name.text()))
}

/// Whether the field is where a name can only be a field: the left side of a comparison, or an
/// argument of `any()` or `all()`.
fn is_field_position(field: &ast::Field) -> bool {
    let Some(parent) = field.syntax().parent() else {
        return false;
    };
    match parent.kind() {
        K::FIELD_SET => true,
        K::COMPARISON => ast::Comparison::cast(parent).is_some_and(
            |c| matches!(c.lhs(), Some(ast::Expr::Field(f)) if f.syntax() == field.syntax()),
        ),
        _ => false,
    }
}

/// Whether a path is a hyphen that joins two parts that each hold a dot (`a.b-c.d`).
fn hyphenated(path: &str) -> bool {
    let dotted =
        |s: &str| s.contains('.') && s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_');
    let bytes = path.as_bytes();
    let mut start = 0;
    let mut before = false;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 1,
            b'-' => {
                let part = dotted(path.get(start..i).unwrap_or(""));
                if before && part {
                    return true;
                }
                before = part;
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    before && dotted(path.get(start..).unwrap_or(""))
}

/// Whether a string is, as a whole, an indexed array field name: `name[digits]` in a dotted
/// path, `[A-Za-z_][\w.]*\[\d+\][\w.]*` (the full match SentinelOne's linter requires). Text that only holds one
/// (`failed for user list[1] now`) is not.
fn indexed_name(text: &str) -> bool {
    let path = |s: &str| {
        s.chars()
            .all(|c| c.is_alphanumeric() || c == '_' || c == '.')
    };
    let Some((head, tail)) = text.split_once('[') else {
        return false;
    };
    let mut head = head.chars();
    let Some(first) = head.next() else {
        return false;
    };
    let Some((digits, after)) = tail.split_once(']') else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && path(head.as_str())
        && !digits.is_empty()
        && digits.chars().all(|c| c.is_ascii_digit())
        && path(after)
}

/// The key a literal compares by: a string by its text, a number by its value; a string that
/// reads as a number is one.
fn literal_key(lit: &ast::Literal, negated: bool) -> Option<Key> {
    let value = lit.value()?;
    let negative = negated || lit.sign().is_some();
    match value.kind() {
        K::NUMBER => {
            let n: f64 = value.text().replace('_', "").parse().ok()?;
            Some(Key::Number(if negative { -n } else { n }))
        }
        K::STRING | K::RAW_STRING | K::TRIPLE_STRING => {
            let text = string_value(&value)?;
            Some(numeric(&text).map_or(Key::Text(text), Key::Number))
        }
        K::TRUE_KW => Some(Key::Text("true".to_owned())),
        K::FALSE_KW => Some(Key::Text("false".to_owned())),
        _ => None,
    }
}

/// The number a string of digits (with a fraction and a sign) reads as.
pub(crate) fn numeric(text: &str) -> Option<f64> {
    let body = text.strip_prefix('-').unwrap_or(text);
    let digits = !body.is_empty()
        && body.chars().all(|c| c.is_ascii_digit() || c == '.')
        && body.chars().next().is_some_and(|c| c.is_ascii_digit());
    if digits { text.parse().ok() } else { None }
}

pub(crate) fn span(range: TextRange) -> ByteSpan {
    ByteSpan::new(usize::from(range.start()), usize::from(range.end()))
}

#[cfg(test)]
thread_local! {
    /// The elements the walk visited on this thread: [`visits`].
    static VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts one element visit, in tests (ADR 0014 §7).
#[inline]
fn count_visit() {
    #[cfg(test)]
    VISITS.set(VISITS.get() + 1);
}

/// How many elements the walk visited on this thread.
#[cfg(test)]
pub(crate) fn visits() -> usize {
    VISITS.get()
}

#[cfg(test)]
mod regex_dot_tests {
    use super::has_regex_dot;

    /// An escaped character is read as itself: `\[` opens no class, `\.` is no dot.
    #[test]
    fn an_escaped_character_is_no_class_and_no_dot() {
        assert!(has_regex_dot("\\[a.b"));
        assert!(!has_regex_dot("[a.b]"));
        assert!(!has_regex_dot("a\\.b"));
        assert!(has_regex_dot("[x]a.b"));
    }
}

#[cfg(test)]
mod numeric_tests {
    use super::numeric;

    /// A string compares as a number only when it is digits with a dot (and a leading `-`): what `f64`
    /// reads beyond that (`1e5`, `.5`, `inf`, `+1`) stays text.
    #[test]
    fn a_string_is_a_number_only_when_it_is_digits_and_a_dot() {
        assert_eq!(numeric("42").map(f64::to_bits), Some(42f64.to_bits()));
        assert_eq!(numeric("-1.5").map(f64::to_bits), Some((-1.5f64).to_bits()));
        for text in ["1e5", ".5", "-.5", "inf", "NaN", "+1", "", "-"] {
            assert_eq!(numeric(text), None, "{text:?}");
        }
    }
}

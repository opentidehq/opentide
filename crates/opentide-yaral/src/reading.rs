//! What a query's tree says, for the lowering to the detection MIR
//! (`opentide-lower`): its sections, and the expressions in them, as plain values
//! that a proof can follow.
//!
//! Parentheses are gone, a chain of `and` or of `or` is one list, and each name,
//! number and text is read. What the reader does not know is said and not guessed:
//! a text whose escape no page has is both of what it may be.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use opentide_core::ByteSpan;
use opentide_core::duration::decimal_u64;
#[cfg(verus_keep_ghost)]
use opentide_core::duration::{dec, is_digits, parse_u64_spec};
use opentide_parse::ast::AstNode;
use vstd::prelude::*;

use crate::ast::{self, Expr};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::parser::is as same_word;
use crate::{SyntaxKind as K, SyntaxNode, SyntaxToken};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

/// How many expressions may be in each other, a chain of `and` or `or` being one.
/// What is deeper is [`Kind::Deep`], so that a reader of the parts may call itself
/// for each one.
pub const DEEPEST: usize = 32;

/// A text: the queries it has.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct File {
    /// The rules, in their order.
    pub rules: Vec<Query>,
    /// The search, where the text has one that is not empty.
    pub search: Option<Search>,
}

/// A search and the stages before it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Search {
    /// `stage name { … }`: the name, and its query. One without a name is left out.
    pub stages: Vec<(String, Query)>,
    /// The search itself.
    pub query: Query,
}

/// A rule, a search or a stage: its sections, those of one kind together. A place
/// beside a section is the whole section's.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Query {
    /// The whole of it.
    pub at: ByteSpan,
    /// `events`, or the lines a search begins with.
    pub events: Vec<Line>,
    /// `match`.
    pub matched: Vec<Matched>,
    /// `outcome`.
    pub outcome: Vec<Line>,
    /// `condition`.
    pub condition: Vec<Line>,
    /// `options`: each setting.
    pub options: Vec<Setting>,
    /// `export`: its lines.
    pub export: Vec<Line>,
    /// `dedup`.
    pub dedup: Vec<Listed>,
    /// `order`: each value, and whether it is `desc`.
    pub order: Vec<Sorted>,
    /// `limit`: how many, where it says a number. One past 32 bits is the most.
    pub limit: Vec<Limited>,
    /// Whether a `limit` stands here without a number: it cuts nothing, and the
    /// query still has a `limit` section.
    pub limit_unsaid: bool,
    /// `select`.
    pub select: Vec<Listed>,
    /// `unselect`.
    pub unselect: Vec<Listed>,
    /// `setup`.
    pub setup: Vec<Change>,
}

/// A line of a section.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Line {
    /// Where the query writes it, its parentheses too.
    pub at: ByteSpan,
    /// What it says.
    pub says: Says,
}

/// What a line says.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Says {
    /// An expression.
    Part(Part),
    /// `cross join $a, $b`: the variables.
    Cross(Vec<String>),
    /// `left join …`, `right join …`: the comparison it joins on.
    Outer(Option<Part>),
}

/// `match: $a, $b over 5m`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Matched {
    /// The section.
    pub at: ByteSpan,
    /// What it groups by: each a [`Kind::Field`] or a [`Kind::Variable`].
    pub by: Vec<Part>,
    /// Its window.
    pub window: Option<Window>,
}

/// The window of `match`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Window {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// Its length in seconds, where it is one the pages have.
    pub seconds: Option<i64>,
    /// Which windows it makes.
    pub kind: WindowKind,
}

/// Which windows a `match` makes.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WindowKind {
    /// `by`, `over every`: blocks that do not overlap.
    Tumbling,
    /// `over`: windows that overlap.
    Hop,
    /// `over … after $e`.
    After(String),
    /// `over … before $e`.
    Before(String),
    /// None of these, which no query that parses and passes the check has.
    Other,
}

/// Values with commas between them.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Listed {
    /// The section.
    pub at: ByteSpan,
    /// The values.
    pub of: Vec<Part>,
}

/// `order: $a desc, $b`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Sorted {
    /// The section.
    pub at: ByteSpan,
    /// Each value, and whether the greatest comes first.
    pub by: Vec<(Part, bool)>,
}

/// `limit: 10`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Limited {
    /// The section.
    pub at: ByteSpan,
    /// How many.
    pub most: u32,
}

/// `name = value` of `options`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Setting {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// Its name, in lower case.
    pub name: String,
    /// The value as it is written, and where; none where it has none.
    pub value: Option<(ByteSpan, String)>,
}

/// A line of `setup`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Change {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// The first variable it names, where it names one.
    pub variable: Option<String>,
    /// What it does to the entity graph.
    pub does: Does,
}

/// What a line of `setup` does.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Does {
    /// `graph_exclude(…)`.
    Exclude(Option<Part>),
    /// `graph_override(…)`.
    Override,
    /// `graph_append [ … ]`.
    Append,
    /// No operation on the graph.
    Nothing,
}

/// An expression, and where it is: without the parentheses around it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Part {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// What it is.
    pub is: Kind,
}

/// An expression.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Kind {
    /// `a and b`: one list for a chain, whatever its parentheses.
    And(Vec<Part>),
    /// `a or b`, the same.
    Or(Vec<Part>),
    /// `not a`, `!a`: the text at the part begins with the one it is.
    Not(Box<Part>),
    /// `a = b nocase`: whether `nocase` is there.
    Compare(Box<Part>, Sign, Box<Part>, bool),
    /// `a in %list`, `a in cidr %table.column nocase`: what is on its right is a
    /// [`Kind::List`] or a [`Kind::Column`] in any query that passes the check.
    In(Box<Part>, Within, Box<Part>, bool),
    /// A call.
    Call(Call),
    /// `a + b - c`: the first, and each operator with what follows it.
    Math(Box<Part>, Vec<(Operator, Part)>),
    /// `-a`.
    Minus(Box<Part>),
    /// `if(a, b, c)`: what stands between its commas.
    If(Vec<Part>),
    /// `2 of [a, b, c]`.
    Of(Least, Vec<Part>),
    /// `any $e.a`, `all $e.a`: whether it is `all`, and the path.
    Each(bool, Box<Part>),
    /// `$e.principal.ip`, and `principal.ip` of a search.
    Field(Path),
    /// `%table.column`: the names of both, without the `%`.
    Column(String, String),
    /// `$x`: its name without the `$`.
    Variable(String),
    /// `#x`: its name without the `#`.
    Count(String),
    /// `window_start` (true) or `window_end`.
    Bound(bool),
    /// `[a, b]`.
    Array(Vec<Part>),
    /// `ip`: a name that stands alone.
    Word(String),
    /// `%list`: its name without the `%`.
    List(String),
    /// `%table.write_row(a: b)`.
    Write(Write),
    /// `"a"`, `` `a` ``: the text, or both it may be where it has an escape that no
    /// page has, without its backslash and with it.
    Text(Vec<String>),
    /// `/a/`: the pattern, its `\/` as `/`.
    Regex(String),
    /// `12`.
    Int(i64),
    /// `1.5`: a finite number.
    Real(f64),
    /// `5m` in seconds.
    Duration(i64),
    /// `true`, `false`.
    Bool(bool),
    /// A number or a duration past what the pages have, or a part that lacks one,
    /// which no query that parses has: the parts inside it.
    Broken(Vec<Part>),
    /// An expression that is in [`DEEPEST`] others: each field, variable, count,
    /// column, call and `any` or `all` that it is or has inside it, in the order
    /// the query has them, a call without its arguments. What is in a path or
    /// behind `any` and `all` is not here twice, and a column beside `in` is not
    /// here. What gives the expression its type is said apart.
    Deep(Vec<Part>, Gives),
}

/// What gives a [`Kind::Deep`] expression the type of its value. `if` has the
/// type of its first value, `min` and `max` that of their first argument, and
/// `window.first` and `window.last` that of their second: these are followed
/// as far as they go, and this is what is reached.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Debug, PartialEq)]
pub enum Gives {
    /// A field, column, variable, count, `any`, `all` or call, a call without
    /// its arguments.
    Part(Box<Part>),
    /// A literal that is no text, arithmetic, a window's bound, a comparison,
    /// `and`, `or`, `not` or `in`.
    Plain,
    /// Anything else, a text among it.
    Text,
}

/// The operator of a comparison.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    /// `=`.
    Eq,
    /// `!=`.
    Ne,
    /// `<`.
    Lt,
    /// `<=`.
    Le,
    /// `>`.
    Gt,
    /// `>=`.
    Ge,
}

/// How `in` compares.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Within {
    /// `in`.
    Plain,
    /// `in regex`.
    Regex,
    /// `in cidr`.
    Cidr,
}

/// An operator of arithmetic.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Operator {
    /// `+`.
    Add,
    /// `-`.
    Subtract,
    /// `*`.
    Multiply,
    /// `/`.
    Divide,
    /// `%`.
    Modulo,
}

/// How many of a list have to hold.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Least {
    /// `any of`.
    Any,
    /// `all of`.
    All,
    /// `2 of`.
    Number(usize),
    /// A number no list has as many of.
    Past,
}

/// A call.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Call {
    /// The function's name in lower case.
    pub name: String,
    /// Its arguments.
    pub args: Vec<Argument>,
    /// Whether `nocase` stands behind it.
    pub nocase: bool,
}

/// An argument of a call.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Argument {
    /// Where the query writes it, with its name.
    pub at: ByteSpan,
    /// Its name as written (`period:1d`), where it has one.
    pub name: Option<String>,
    /// Its value; none for `*`.
    pub value: Option<Part>,
    /// Where the query writes the value, its parentheses too: a box repeats that
    /// text for a word of a metric (`period: 1d`).
    pub value_at: Option<ByteSpan>,
}

/// `%table.write_row(a: b)`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Write {
    /// The table, without its `%`.
    pub table: String,
    /// The function as written.
    pub function: String,
    /// What it writes.
    pub args: Vec<Argument>,
}

/// A path of a field.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Path {
    /// The event variable without its `$`, or nothing for a field that has none.
    pub of: String,
    /// The steps behind it. Those of a field without a variable begin with its
    /// first name.
    pub steps: Vec<Step>,
    /// Whether every key of it is one the pages say how to read.
    pub known: bool,
}

/// A step of a path.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Step {
    /// `.name`.
    Name(String),
    /// `["key"]`.
    Key(String),
    /// `[0]`. One past 64 bits is the most.
    Number(i64),
}

/// What the tree of a text says. The tree is the one
/// [`crate::tree_and_first_error`] gives for a text without an error.
// unproved(library): it reads a rowan tree
#[must_use]
pub fn read(root: SyntaxNode) -> File {
    let Some(file) = ast::SourceFile::cast(root) else {
        return File {
            rules: Vec::new(),
            search: None,
        };
    };
    File {
        rules: file.rule_declarations().map(|r| rule(&r)).collect(),
        search: file.search_query().and_then(|s| search(&s)),
    }
}

/// A rule's sections.
// unproved(library): it reads a rowan tree
fn rule(rule: &ast::RuleDeclaration) -> Query {
    let mut query = empty(span(rule.syntax()));
    for section in rule.sections() {
        add(&mut query, section);
    }
    query
}

/// A search and its stages, where it has any statement or section. One with a
/// stage has one of them, or the text has an error.
// unproved(library): it reads a rowan tree
fn search(search: &ast::SearchQuery) -> Option<Search> {
    let written = search
        .search_events()
        .is_some_and(|e| e.statements().next().is_some())
        || search.sections().next().is_some();
    if !written {
        return None;
    }
    let stages = search
        .stages()
        .filter_map(|stage| {
            let name = stage.stage_name()?.ident_token()?.text().to_owned();
            let query = body(
                span(stage.syntax()),
                stage.search_events(),
                stage.sections(),
            );
            Some((name, query))
        })
        .collect();
    let query = body(
        span(search.syntax()),
        search.search_events(),
        search.sections(),
    );
    Some(Search { stages, query })
}

/// The lines a search or a stage begins with, and its sections.
// unproved(library): it reads a rowan tree
fn body(
    at: ByteSpan,
    events: Option<ast::SearchEvents>,
    sections: impl Iterator<Item = ast::Section>,
) -> Query {
    let mut query = empty(at);
    if let Some(events) = events {
        query.events.extend(events.statements().map(line));
    }
    for section in sections {
        add(&mut query, section);
    }
    query
}

/// A query without a section.
fn empty(at: ByteSpan) -> Query {
    Query {
        at,
        events: Vec::new(),
        matched: Vec::new(),
        outcome: Vec::new(),
        condition: Vec::new(),
        options: Vec::new(),
        export: Vec::new(),
        dedup: Vec::new(),
        order: Vec::new(),
        limit: Vec::new(),
        limit_unsaid: false,
        select: Vec::new(),
        unselect: Vec::new(),
        setup: Vec::new(),
    }
}

/// Puts what a section says beside what those of its kind said before it.
// unproved(library): it reads a rowan tree
fn add(query: &mut Query, section: ast::Section) {
    let at = span(section.syntax());
    match section {
        ast::Section::MetaSection(_) => {}
        ast::Section::EventsSection(s) => query.events.extend(s.statements().map(line)),
        ast::Section::MatchSection(s) => {
            if let Some(clause) = s.match_clause() {
                query.matched.push(matched(at, &clause));
            }
        }
        ast::Section::OutcomeSection(s) => query.outcome.extend(s.statements().map(line)),
        ast::Section::ConditionSection(s) => query.condition.extend(s.statements().map(line)),
        ast::Section::OptionsSection(s) => {
            query
                .options
                .extend(s.option_entries().map(|o| setting(&o)));
        }
        ast::Section::ExportSection(s) => query.export.extend(s.statements().map(line)),
        ast::Section::DedupSection(s) => query.dedup.push(listed(at, s.exprs())),
        ast::Section::OrderSection(s) => query.order.push(Sorted {
            at,
            by: s
                .order_items()
                .filter_map(|item| {
                    let value = part(item.value()?, 0);
                    let down = item
                        .direction()
                        .is_some_and(|t| t.text().eq_ignore_ascii_case("desc"));
                    Some((value, down))
                })
                .collect(),
        }),
        ast::Section::LimitSection(s) => match s.integer_token() {
            Some(n) => query.limit.push(Limited {
                at,
                most: n.text().parse().unwrap_or(u32::MAX),
            }),
            None => query.limit_unsaid = true,
        },
        ast::Section::SelectSection(s) => query.select.push(listed(at, s.exprs())),
        ast::Section::UnselectSection(s) => query.unselect.push(listed(at, s.exprs())),
        // The operations of a section come before its other statements.
        ast::Section::SetupSection(s) => {
            query
                .setup
                .extend(s.graph_operations().map(|o| operation(&o)));
            query.setup.extend(s.statements().map(|s| Change {
                at: span(s.syntax()),
                variable: first_variable(s.syntax()),
                does: Does::Nothing,
            }));
        }
    }
}

/// A statement of `events`, `outcome`, `condition` or `export`.
// unproved(library): it reads a rowan tree
fn line(statement: ast::Statement) -> Line {
    let at = span(statement.syntax());
    let says = match statement {
        ast::Statement::Expr(e) => Says::Part(part(e, 0)),
        ast::Statement::CrossJoin(cross) => Says::Cross(
            cross
                .variables()
                .filter_map(|v| Some(unsigned(&v.variable_token()?, '$')))
                .collect(),
        ),
        ast::Statement::OuterJoin(outer) => {
            Says::Outer(outer.on().map(|c| part(Expr::Comparison(c), 0)))
        }
    };
    Line { at, says }
}

/// The values of `dedup`, `select` or `unselect`.
// unproved(library): it reads a rowan tree
fn listed(at: ByteSpan, of: impl Iterator<Item = Expr>) -> Listed {
    Listed {
        at,
        of: of.map(|e| part(e, 0)).collect(),
    }
}

/// `match`, with a clause.
// unproved(library): it reads a rowan tree
fn matched(at: ByteSpan, clause: &ast::MatchClause) -> Matched {
    Matched {
        at,
        by: clause
            .field_refs()
            .map(|f| part(field_expr(f), 0))
            .collect(),
        window: clause.match_window().map(|w| window(&w)),
    }
}

/// The window of `match`.
// unproved(library): it reads a rowan tree
fn window(window: &ast::MatchWindow) -> Window {
    let seconds = match window.duration_token() {
        Some(duration) => seconds_of(duration.text()),
        None => window
            .time_unit()
            .and_then(|u| u.ident_token())
            .and_then(|unit| {
                let count = window.integer_token();
                unit_seconds(unit.text(), count.as_ref().map(SyntaxToken::text))
            }),
    };
    let lower = |t: SyntaxToken| t.text().to_ascii_lowercase();
    let kind = window.kind().map(lower).unwrap_or_default();
    let direction = window.direction().map(lower);
    let pivot = window
        .pivot()
        .and_then(|v| v.variable_token())
        .map(|t| unsigned(&t, '$'));
    let every = window.every_token().is_some();
    Window {
        at: span(window.syntax()),
        seconds,
        kind: windows(&kind, direction.as_deref(), every, pivot),
    }
}

/// Which windows the words of a `match` make, all in lower case. `over every`
/// says what `by` says.
#[verus_spec(r => ensures r == windows_of(kind@, view_of(direction), every, pivot))]
fn windows(kind: &str, direction: Option<&str>, every: bool, pivot: Option<String>) -> WindowKind {
    let over = kind == "over";
    let Some(direction) = direction else {
        return if kind == "by" || (over && every) {
            WindowKind::Tumbling
        } else if over {
            WindowKind::Hop
        } else {
            WindowKind::Other
        };
    };
    match pivot {
        Some(pivot) if over && direction == "after" => WindowKind::After(pivot),
        Some(pivot) if over && direction == "before" => WindowKind::Before(pivot),
        _ => WindowKind::Other,
    }
}

/// `name = value` of `options`.
// unproved(library): it reads a rowan tree
fn setting(option: &ast::OptionEntry) -> Setting {
    let name = option.option_key().map(|k| k.syntax().text().to_string());
    Setting {
        at: span(option.syntax()),
        // The key is one token, with no space around it.
        name: name.unwrap_or_default().to_ascii_lowercase(),
        value: option
            .value()
            .map(|v| (span(v.syntax()), v.syntax().text().to_string())),
    }
}

/// An operation of `setup` on the entity graph.
// unproved(library): it reads a rowan tree
fn operation(operation: &ast::GraphOperation) -> Change {
    let does = match operation {
        ast::GraphOperation::GraphAppend(_) => Does::Append,
        ast::GraphOperation::GraphJoin(join) => {
            // Only the word in lower case excludes; every other join overrides.
            if join.name().is_some_and(|t| t.text() == "graph_exclude") {
                Does::Exclude(join.join().map(|e| part(e, 0)))
            } else {
                Does::Override
            }
        }
    };
    Change {
        at: span(operation.syntax()),
        variable: first_variable(operation.syntax()),
        does,
    }
}

/// The name of the first variable in a node.
// unproved(library): it walks a rowan tree
fn first_variable(node: &SyntaxNode) -> Option<String> {
    node.descendants()
        .filter_map(ast::Variable::cast)
        .find_map(|v| Some(unsigned(&v.variable_token()?, '$')))
}

/// The bytes a node covers.
// unproved(library): it reads a rowan range
fn span(node: &SyntaxNode) -> ByteSpan {
    let range = node.text_range();
    ByteSpan::new(usize::from(range.start()), usize::from(range.end()))
}

/// A name without the sign before it.
fn unsigned(token: &SyntaxToken, sign: char) -> String {
    token.text().trim_start_matches(sign).to_owned()
}

/// The expression without the parentheses around it.
// unproved(library): it walks a rowan tree
fn unparen(mut expr: Expr) -> Expr {
    while let Expr::ParenExpr(paren) = &expr {
        match paren.expr() {
            Some(inner) => expr = inner,
            None => break,
        }
    }
    expr
}

/// The parts of a chain of `and` (`all`) or of `or`, whatever its parentheses,
/// in their order. A loop, as a text nests them past what calls should.
// unproved(library): it walks a rowan tree
fn chain(expr: Expr, all: bool) -> Vec<Expr> {
    let mut out = Vec::new();
    let mut todo = vec![expr];
    while let Some(one) = todo.pop() {
        match unparen(one) {
            Expr::AndExpr(and) if all => {
                let parts: Vec<Expr> = and.exprs().collect();
                todo.extend(parts.into_iter().rev());
            }
            Expr::OrExpr(or) if !all => {
                let parts: Vec<Expr> = or.exprs().collect();
                todo.extend(parts.into_iter().rev());
            }
            other => out.push(other),
        }
    }
    out
}

/// An expression that is in `depth` others.
// unproved(library): it reads a rowan tree
fn part(expr: Expr, depth: usize) -> Part {
    let expr = unparen(expr);
    let at = span(expr.syntax());
    let is = if depth >= DEEPEST {
        Kind::Deep(deep(expr.syntax()), gives(expr))
    } else {
        kind(expr, depth)
    };
    Part { at, is }
}

/// The parts of what is in `depth` others.
// unproved(library): it reads a rowan tree
fn parts(of: impl IntoIterator<Item = Expr>, depth: usize) -> Vec<Part> {
    of.into_iter().map(|e| part(e, depth + 1)).collect()
}

/// What lacks a part, with those it has.
fn broken(of: impl IntoIterator<Item = Option<Expr>>, depth: usize) -> Kind {
    Kind::Broken(parts(of.into_iter().flatten(), depth))
}

/// What an expression without parentheses around it is.
// unproved(library): it reads a rowan tree
fn kind(expr: Expr, depth: usize) -> Kind {
    let one = |e: Expr| Box::new(part(e, depth + 1));
    match expr {
        Expr::AndExpr(_) => Kind::And(parts(chain(expr, true), depth)),
        Expr::OrExpr(_) => Kind::Or(parts(chain(expr, false), depth)),
        Expr::NotExpr(not) => match not.operand() {
            Some(of) => Kind::Not(one(of)),
            None => Kind::Broken(Vec::new()),
        },
        Expr::UnaryExpr(unary) => {
            let sign = unary.op();
            match (sign.as_ref().map(SyntaxToken::text), unary.operand()) {
                (Some("!"), Some(of)) => Kind::Not(one(of)),
                (Some("-"), Some(of)) => Kind::Minus(one(of)),
                (_, of) => broken([of], depth),
            }
        }
        Expr::Comparison(c) => {
            let sign = c.op().and_then(|t| sign(t.text()));
            match (c.left(), sign, c.right()) {
                (Some(left), Some(sign), Some(right)) => {
                    let nocase = c.nocase_token().is_some();
                    Kind::Compare(one(left), sign, one(right), nocase)
                }
                (left, _, right) => broken([left, right], depth),
            }
        }
        Expr::InExpr(within) => match (within.left(), within.right()) {
            (Some(left), Some(right)) => {
                let word = within.kind().map(|t| t.text().to_ascii_lowercase());
                let how = match word.as_deref() {
                    Some("regex") => Within::Regex,
                    Some("cidr") => Within::Cidr,
                    _ => Within::Plain,
                };
                let nocase = within.nocase_token().is_some();
                Kind::In(one(left), how, one(right), nocase)
            }
            (left, right) => broken([left, right], depth),
        },
        Expr::BinaryExpr(binary) => math(&binary, depth),
        Expr::OfExpr(of) => {
            let terms: Option<Vec<Expr>> = of.terms().map(|a| a.exprs().collect());
            match (of.quantifier(), terms) {
                (Some(least_of), Some(terms)) => {
                    Kind::Of(least(least_of.text()), parts(terms, depth))
                }
                (_, terms) => Kind::Broken(parts(terms.unwrap_or_default(), depth)),
            }
        }
        // Only parentheses with nothing in them are left.
        Expr::ParenExpr(_) => Kind::Broken(Vec::new()),
        Expr::QuantifiedField(quantified) => match quantified.field() {
            Some(field) => Kind::Each(every(&quantified), one(field_expr(field))),
            None => Kind::Broken(Vec::new()),
        },
        Expr::UdmField(field) => udm_field(&field),
        Expr::BareField(field) => bare_field(&field),
        Expr::Variable(v) => named(v.variable_token(), '$', Kind::Variable),
        Expr::CountRef(c) => named(c.count_ref_token(), '#', Kind::Count),
        Expr::FunctionCall(call) => {
            let args = arguments(call.arguments(), depth);
            Kind::Call(called(&call, args))
        }
        Expr::IfExpr(choice) => Kind::If(parts(choice.exprs(), depth)),
        Expr::TableCall(call) => write(&call, depth),
        Expr::ReferenceList(list) => named(list.reference_list_token(), '%', Kind::List),
        Expr::DataTableColumn(column) => table_column(&column),
        Expr::ArrayExpr(array) => Kind::Array(parts(array.exprs(), depth)),
        Expr::Literal(literal) => constant(&literal),
        Expr::WindowBound(bound) => Kind::Bound(bound.window_start_token().is_some()),
        Expr::NameRef(name) => named(name.ident_token(), '$', Kind::Word),
    }
}

/// What a token names, without its sign.
// unproved(library): it reads a rowan token
fn named(token: Option<SyntaxToken>, sign: char, what: fn(String) -> Kind) -> Kind {
    match token {
        Some(token) => what(unsigned(&token, sign)),
        None => Kind::Broken(Vec::new()),
    }
}

/// `a + b - c`: an operator between each part and the next.
// unproved(library): it reads a rowan tree
fn math(binary: &ast::BinaryExpr, depth: usize) -> Kind {
    let operators = binary.op();
    let mut all = parts(binary.exprs(), depth);
    if all.len() != operators.len() + 1 {
        return Kind::Broken(all);
    }
    let rest = all.split_off(1);
    let Some(first) = all.pop() else {
        return Kind::Broken(rest);
    };
    let rest = operators
        .iter()
        .map(|t| operator(t.text()))
        .zip(rest)
        .collect();
    Kind::Math(Box::new(first), rest)
}

/// The operator a comparison writes.
#[verus_spec(r => ensures r == sign_of(written@))]
fn sign(written: &str) -> Option<Sign> {
    Some(if written == "=" {
        Sign::Eq
    } else if written == "!=" {
        Sign::Ne
    } else if written == "<" {
        Sign::Lt
    } else if written == "<=" {
        Sign::Le
    } else if written == ">" {
        Sign::Gt
    } else if written == ">=" {
        Sign::Ge
    } else {
        return None;
    })
}

/// The operator of arithmetic that the grammar takes: `%` is the one left.
#[verus_spec(r => ensures r == operator_of(written@))]
fn operator(written: &str) -> Operator {
    if written == "+" {
        Operator::Add
    } else if written == "-" {
        Operator::Subtract
    } else if written == "*" {
        Operator::Multiply
    } else if written == "/" {
        Operator::Divide
    } else {
        Operator::Modulo
    }
}

/// How many `any of`, `all of` or `2 of` ask for.
#[verus_spec(r => ensures r == least_of(written@))]
fn least(written: &str) -> Least {
    proof! {
        reveal_strlit("any");
        reveal_strlit("all");
    }
    if same_word(written, "any") {
        Least::Any
    } else if same_word(written, "all") {
        Least::All
    } else {
        match decimal_u64(written) {
            Some(n) => match usize::try_from(n) {
                Ok(n) => Least::Number(n),
                Err(_) => Least::Past,
            },
            None => Least::Past,
        }
    }
}

/// Whether a quantified field asks for all its values.
// unproved(library): it reads a rowan tree
fn every(quantified: &ast::QuantifiedField) -> bool {
    quantified
        .quantifier()
        .is_some_and(|t| t.text().eq_ignore_ascii_case("all"))
}

/// A field or a variable, as an expression.
// unproved(library): it reads a rowan tree
fn field_expr(field: ast::FieldRef) -> Expr {
    match field {
        ast::FieldRef::Variable(v) => Expr::Variable(v),
        ast::FieldRef::UdmField(f) => Expr::UdmField(f),
        ast::FieldRef::BareField(f) => Expr::BareField(f),
    }
}

/// `$e.a.b`.
// unproved(library): it reads a rowan tree
fn udm_field(field: &ast::UdmField) -> Kind {
    match field.variable().and_then(|v| v.variable_token()) {
        Some(token) => Kind::Field(path(unsigned(&token, '$'), Vec::new(), field.accessors())),
        None => Kind::Broken(Vec::new()),
    }
}

/// `a.b`, a field without a variable.
// unproved(library): it reads a rowan tree
fn bare_field(field: &ast::BareField) -> Kind {
    match field.root() {
        Some(root) => {
            let first = vec![Step::Name(root.text().to_owned())];
            Kind::Field(path(String::new(), first, field.accessors()))
        }
        None => Kind::Broken(Vec::new()),
    }
}

/// The path of `steps` and then what the accessors say.
// unproved(library): it reads a rowan tree
fn path(of: String, mut steps: Vec<Step>, accessors: impl Iterator<Item = ast::Accessor>) -> Path {
    let mut known = true;
    for accessor in accessors {
        match accessor {
            ast::Accessor::Member(member) => {
                if let Some(name) = member.field_name_token() {
                    steps.push(Step::Name(name.text().to_owned()));
                }
            }
            ast::Accessor::Index(index) => {
                let Some(key) = index.key() else { continue };
                if key.kind() == K::INTEGER {
                    steps.push(Step::Number(key.text().parse().unwrap_or(i64::MAX)));
                    continue;
                }
                let mut texts = readings(key.kind() == K::RAW_STRING, key.text());
                known &= texts.len() == 1;
                // The longer reading, which keeps the backslash.
                steps.push(Step::Key(texts.pop().unwrap_or_default()));
            }
        }
    }
    Path { of, steps, known }
}

/// What stands between the first and the last character of a literal, where
/// each of the two is one byte: its quotes or its slashes.
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
#[verus_spec(r => ensures text_of(r) == between_ends(written@))]
fn between(written: &str) -> Option<String> {
    let mut chars = written.chars();
    let first = chars.next()?;
    let mut held = chars.next()?;
    if !first.is_ascii() {
        return None;
    }
    let mut inner = String::with_capacity(written.len());
    proof_decl! { let ghost mut i: int = 1; }
    proof! { assert(inner@ =~= written@.subrange(1, 1)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i < written@.len(),
            held == written@[i],
            chars.remaining() == written@.skip(i + 1),
            inner@ == written@.subrange(1, i),
        ensures
            i == written@.len() - 1,
        decreases written@.len() - i,
    ))]
    loop {
        let Some(next) = chars.next() else {
            break;
        };
        inner.push(held);
        held = next;
        proof! {
            assert(inner@ =~= written@.subrange(1, i + 1));
            i = i + 1;
        }
    }
    if held.is_ascii() { Some(inner) } else { None }
}

/// The texts a string literal may be, its quotes on: one, or two where it has
/// an escape that no page has, without its backslash and with it. A raw string,
/// between backquotes, has no escapes.
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
#[verus_spec(r => ensures r@.map_values(|t: String| t@) == readings_of(raw, written@))]
fn readings(raw: bool, written: &str) -> Vec<String> {
    let Some(inner) = between(written) else {
        let none = Vec::new();
        proof! { assert(none@.map_values(|t: String| t@) =~= readings_of(raw, written@)); }
        return none;
    };
    if raw {
        let one = vec![inner];
        proof! { assert(one@.map_values(|t: String| t@) =~= readings_of(raw, written@)); }
        return one;
    }
    let mut short = String::with_capacity(inner.as_str().len());
    let mut long = String::with_capacity(inner.as_str().len());
    let mut chars = inner.as_str().chars();
    proof! {
        assert(short@ + unescaped(inner@, false) =~= unescaped(inner@, false));
        assert(long@ + unescaped(inner@, true) =~= unescaped(inner@, true));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            short@ + unescaped(chars.remaining(), false) == unescaped(inner@, false),
            long@ + unescaped(chars.remaining(), true) == unescaped(inner@, true),
        ensures
            short@ == unescaped(inner@, false),
            long@ == unescaped(inner@, true),
        decreases chars.remaining().len(),
    ))]
    loop {
        proof_decl! {
            let ghost rest = chars.remaining();
            let ghost (was_short, was_long) = (short@, long@);
        }
        let Some(c) = chars.next() else {
            proof! {
                assert(short@ =~= unescaped(inner@, false));
                assert(long@ =~= unescaped(inner@, true));
            }
            break;
        };
        let read = if c == '\\' {
            match chars.next() {
                Some('n') => '\n',
                Some('r') => '\r',
                Some('t') => '\t',
                Some(known @ ('"' | '\\')) => known,
                Some(other) => {
                    long.push('\\');
                    other
                }
                None => '\\',
            }
        } else {
            c
        };
        short.push(read);
        long.push(read);
        proof! {
            let after = chars.remaining();
            if c == '\\' && rest.len() > 1 {
                assert(after =~= rest.skip(2));
            } else {
                assert(after =~= rest.skip(1));
            }
            assert(short@ + unescaped(after, false) =~= was_short + unescaped(rest, false));
            assert(long@ + unescaped(after, true) =~= was_long + unescaped(rest, true));
        }
    }
    if short == long {
        let one = vec![short];
        proof! { assert(one@.map_values(|t: String| t@) =~= readings_of(raw, written@)); }
        one
    } else {
        let two = vec![short, long];
        proof! { assert(two@.map_values(|t: String| t@) =~= readings_of(raw, written@)); }
        two
    }
}

/// A literal. A number or a duration past what the pages have is broken.
// unproved(library): it reads a rowan tree
fn constant(literal: &ast::Literal) -> Kind {
    let broken = || Kind::Broken(Vec::new());
    if let Some(t) = literal.string_token() {
        Kind::Text(readings(false, t.text()))
    } else if let Some(t) = literal.raw_string_token() {
        Kind::Text(readings(true, t.text()))
    } else if let Some(t) = literal.integer_token() {
        t.text().parse().map_or_else(|_| broken(), Kind::Int)
    } else if let Some(t) = literal.float_token() {
        real(t.text()).map_or_else(broken, Kind::Real)
    } else if let Some(t) = literal.regex_lit_token() {
        pattern(t.text()).map_or_else(broken, Kind::Regex)
    } else if let Some(t) = literal.duration_token() {
        seconds_of(t.text()).map_or_else(broken, Kind::Duration)
    } else if literal.true_token().is_some() {
        Kind::Bool(true)
    } else if literal.false_token().is_some() {
        Kind::Bool(false)
    } else {
        broken()
    }
}

/// The number of a float literal, where it is a finite one.
// unproved(library): the standard library reads the digits, and nothing is
// decided but whether what it read is finite
fn real(written: &str) -> Option<f64> {
    written.parse().ok().filter(|x: &f64| x.is_finite())
}

/// The pattern of a regular expression literal, between its slashes.
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
#[verus_spec(r => ensures text_of(r) == pattern_of(written@))]
fn pattern(written: &str) -> Option<String> {
    let inner = between(written)?;
    let mut out = String::with_capacity(inner.as_str().len());
    // Whether a `\` is read and not yet written: a `/` after it takes its place.
    let mut held = false;
    let mut chars = inner.as_str().chars();
    proof! {
        assert(held_back(held) + chars.remaining() =~= inner@);
        assert(out@ + unslashed(inner@) =~= unslashed(inner@));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out@ + unslashed(held_back(held) + chars.remaining()) == unslashed(inner@),
        ensures
            out@ + held_back(held) == unslashed(inner@),
        decreases chars.remaining().len(),
    ))]
    loop {
        proof_decl! {
            let ghost rest = chars.remaining();
            let ghost (was, was_held) = (out@, held);
        }
        let Some(c) = chars.next() else {
            proof! {
                reveal_with_fuel(unslashed, 2);
                assert(held_back(held) + rest =~= held_back(held));
                assert(unslashed(held_back(held)) =~= held_back(held));
            }
            break;
        };
        if held && c != '/' {
            out.push('\\');
        }
        held = c == '\\';
        if !held {
            out.push(c);
        }
        proof! {
            reveal_with_fuel(unslashed, 3);
            let after = chars.remaining();
            let before = held_back(was_held) + rest;
            let now = held_back(held) + after;
            assert(rest =~= seq![c] + after);
            if was_held && c == '/' {
                assert(before.skip(2) =~= after);
                assert(now =~= after);
            } else if was_held {
                assert(before.skip(1) =~= rest);
                if c == '\\' {
                    assert(now =~= rest);
                } else {
                    assert(rest.skip(1) =~= after);
                    assert(now =~= after);
                }
            } else {
                assert(before =~= rest);
                if c == '\\' {
                    assert(now =~= rest);
                } else {
                    assert(rest.skip(1) =~= after);
                    assert(now =~= after);
                }
            }
            if c != '\\' {
                assert(rest.skip(1) =~= after);
                assert(unslashed(rest) =~= seq![c] + unslashed(after));
            }
            if was_held && c != '/' {
                assert(unslashed(before) =~= seq!['\\'] + unslashed(rest));
            } else if was_held {
                assert(unslashed(before) =~= seq!['/'] + unslashed(after));
            }
            assert(out@ + unslashed(now) =~= was + unslashed(before));
        }
    }
    if held {
        out.push('\\');
    }
    proof! { assert(out@ =~= unslashed(inner@)); }
    Some(out)
}

/// The seconds of a duration literal (`5m`), up to a hundred years.
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
#[verus_spec(r => ensures r == seconds_written(written@))]
fn seconds_of(written: &str) -> Option<i64> {
    let mut number = String::new();
    let mut unit = written;
    let mut chars = written.chars();
    proof_decl! { let ghost mut i: int = 0; }
    proof! {
        assert(written@.take(0) =~= number@);
        assert(written@.skip(0) =~= written@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= written@.len(),
            unit@ == written@.skip(i),
            number@ == written@.take(i),
            forall|j: int| 0 <= j < i ==> '0' <= #[trigger] written@[j] <= '9',
        invariant_except_break
            chars.remaining() == written@.skip(i),
        ensures
            i == written@.len() || !('0' <= written@[i] <= '9'),
        decreases written@.len() - i,
    ))]
    loop {
        let Some(c) = chars.next() else {
            break;
        };
        proof! { assert(c == written@[i]); }
        if !c.is_ascii_digit() {
            break;
        }
        number.push(c);
        unit = chars.as_str();
        proof! {
            assert(number@ =~= written@.take(i + 1));
            i = i + 1;
        }
    }
    proof! {
        lemma_digits_at_start(written@, i);
        reveal_strlit("s");
        reveal_strlit("m");
        reveal_strlit("h");
        reveal_strlit("d");
        reveal_strlit("w");
    }
    let number = i64::try_from(decimal_u64(number.as_str())?).ok()?;
    let unit: i64 = if same_word(unit, "s") {
        1
    } else if same_word(unit, "m") {
        60
    } else if same_word(unit, "h") {
        3_600
    } else if same_word(unit, "d") {
        86_400
    } else if same_word(unit, "w") {
        604_800
    } else {
        return None;
    };
    let seconds = number.checked_mul(unit)?;
    if seconds <= 3_153_600_000 {
        Some(seconds)
    } else {
        None
    }
}

/// The whole number a text writes, as `str::parse::<i64>` reads it: digits
/// after one `+` or `-` at most, inside 64 bits.
#[verus_spec(r => ensures r == whole(written@))]
fn integer(written: &str) -> Option<i64> {
    let mut chars = written.chars();
    if chars.next() == Some('-') {
        let digits = chars.as_str();
        proof! { assert(digits@ =~= written@.drop_first()); }
        // `decimal_u64` takes a `+`, which may not stand behind the `-`.
        if matches!(digits.chars().next(), Some('+')) {
            return None;
        }
        0_i64.checked_sub_unsigned(decimal_u64(digits)?)
    } else {
        i64::try_from(decimal_u64(written)?).ok()
    }
}

/// The seconds of a window written with a word (`1 hour`, `day`): `count` of
/// them, or one where none is written. The words are those of Google's pages
/// that [`crate::diagnostics`] takes too. A month is one of them and has no
/// length here: no page gives it one.
#[verus_spec(r => ensures r == window_seconds(word@, view_of(count)))]
fn unit_seconds(word: &str, count: Option<&str>) -> Option<i64> {
    proof! {
        reveal_strlit("m");
        reveal_strlit("minute");
        reveal_strlit("minutes");
        reveal_strlit("h");
        reveal_strlit("hour");
        reveal_strlit("hours");
        reveal_strlit("d");
        reveal_strlit("day");
        reveal_strlit("days");
        reveal_strlit("w");
        reveal_strlit("week");
        reveal_strlit("weeks");
    }
    let unit: i64 =
        if same_word(word, "m") || same_word(word, "minute") || same_word(word, "minutes") {
            60
        } else if same_word(word, "h") || same_word(word, "hour") || same_word(word, "hours") {
            3_600
        } else if same_word(word, "d") || same_word(word, "day") || same_word(word, "days") {
            86_400
        } else if same_word(word, "w") || same_word(word, "week") || same_word(word, "weeks") {
            604_800
        } else {
            return None;
        };
    let n: i64 = match count {
        Some(written) => integer(written)?,
        None => 1,
    };
    n.checked_mul(unit)
}

/// The name of a call, in lower case.
// unproved(library): it reads a rowan tree
fn call_name(call: &ast::FunctionCall) -> String {
    let Some(name) = call.function_name() else {
        return String::new();
    };
    let mut out = name
        .ident_token()
        .map(|t| t.text().to_ascii_lowercase())
        .unwrap_or_default();
    if let Some(field) = name.field_name_token() {
        out.push('.');
        out.push_str(&field.text().to_ascii_lowercase());
    }
    out
}

/// A call with these arguments.
fn called(call: &ast::FunctionCall, args: Vec<Argument>) -> Call {
    Call {
        name: call_name(call),
        args,
        nocase: call.nocase_token().is_some(),
    }
}

/// The arguments of what is in `depth` others.
// unproved(library): it reads a rowan tree
fn arguments(all: Option<ast::Arguments>, depth: usize) -> Vec<Argument> {
    all.into_iter()
        .flat_map(|all| all.arguments())
        .map(|argument| match argument {
            ast::Argument::Expr(e) => argument_of(span(e.syntax()), None, Some(e), depth),
            ast::Argument::NamedArgument(n) => {
                let name = n.name().map(|x| x.syntax().text().to_string());
                argument_of(span(n.syntax()), name, n.value(), depth)
            }
        })
        .collect()
}

/// One argument of what is in `depth` others.
// unproved(library): it reads a rowan tree
fn argument_of(at: ByteSpan, name: Option<String>, value: Option<Expr>, depth: usize) -> Argument {
    Argument {
        at,
        name,
        value_at: value.as_ref().map(|v| span(v.syntax())),
        value: value.map(|v| part(v, depth + 1)),
    }
}

/// `%table.write_row(a: b)`.
// unproved(library): it reads a rowan tree
fn write(call: &ast::TableCall, depth: usize) -> Kind {
    let table = call.table().and_then(|t| t.reference_list_token());
    match (table, call.function()) {
        (Some(table), Some(function)) => Kind::Write(Write {
            table: unsigned(&table, '%'),
            function: function.text().to_owned(),
            args: arguments(call.arguments(), depth),
        }),
        // The parser makes this node of a list, a name and a `(` alone.
        _ => Kind::Broken(Vec::new()),
    }
}

/// `%table.column`.
// unproved(library): it reads a rowan tree
fn table_column(column: &ast::DataTableColumn) -> Kind {
    let table = column.table().and_then(|t| t.reference_list_token());
    match (table, column.column()) {
        (Some(table), Some(column)) => {
            Kind::Column(unsigned(&table, '%'), column.text().to_owned())
        }
        _ => Kind::Broken(Vec::new()),
    }
}

/// What a node that is too deep is and has inside it, found with a walk that
/// does not call itself: see [`Kind::Deep`].
// unproved(library): it walks a rowan tree
fn deep(node: &SyntaxNode) -> Vec<Part> {
    node.descendants()
        .filter(|n| {
            let Some(parent) = n.parent().map(|p| p.kind()) else {
                return true;
            };
            let field = matches!(n.kind(), K::UDM_FIELD | K::BARE_FIELD | K::VARIABLE);
            // The field of an `any` below the node is said with the `any`.
            let quantified = field && parent == K::QUANTIFIED_FIELD && n != node;
            let of_a_path = n.kind() == K::VARIABLE && parent == K::UDM_FIELD;
            let of_a_name = n.kind() == K::BARE_FIELD && parent == K::ARGUMENT_NAME;
            let beside_in = n.kind() == K::DATA_TABLE_COLUMN && parent == K::IN_EXPR;
            !(quantified || of_a_path || of_a_name || beside_in)
        })
        .filter_map(Expr::cast)
        .filter_map(leaf)
        .collect()
}

/// What gives a deep expression its type: see [`Gives`]. A loop, as `if`, `min`
/// and their like nest without an end.
// unproved(library): it walks a rowan tree
fn gives(mut expr: Expr) -> Gives {
    loop {
        let inner = match &expr {
            Expr::IfExpr(choice) => choice.exprs().nth(1),
            Expr::FunctionCall(call) => match call_name(call).as_str() {
                "min" | "max" => value_of(call, 0),
                "window.first" | "window.last" => value_of(call, 1),
                _ => None,
            },
            _ => None,
        };
        match inner {
            Some(inner) => expr = unparen(inner),
            None => break,
        }
    }
    match expr {
        Expr::Literal(l) if l.string_token().is_some() || l.raw_string_token().is_some() => {
            Gives::Text
        }
        Expr::Literal(_)
        | Expr::BinaryExpr(_)
        | Expr::UnaryExpr(_)
        | Expr::WindowBound(_)
        | Expr::AndExpr(_)
        | Expr::OrExpr(_)
        | Expr::NotExpr(_)
        | Expr::Comparison(_)
        | Expr::InExpr(_) => Gives::Plain,
        other => leaf(other).map_or(Gives::Text, |part| Gives::Part(Box::new(part))),
    }
}

/// The value of a call's argument `n`, counting those that have one.
// unproved(library): it reads a rowan tree
fn value_of(call: &ast::FunctionCall, n: usize) -> Option<Expr> {
    call.arguments()
        .into_iter()
        .flat_map(|all| all.arguments())
        .filter_map(|argument| match argument {
            ast::Argument::Expr(e) => Some(e),
            ast::Argument::NamedArgument(named) => named.value(),
        })
        .nth(n)
}

/// A field, variable, count, column, call or `any` as [`Kind::Deep`] lists it:
/// nothing for any other expression.
// unproved(library): it reads a rowan tree
fn leaf(expr: Expr) -> Option<Part> {
    let at = span(expr.syntax());
    let is = match expr {
        Expr::UdmField(field) => udm_field(&field),
        Expr::BareField(field) => bare_field(&field),
        Expr::Variable(v) => named(v.variable_token(), '$', Kind::Variable),
        Expr::CountRef(c) => named(c.count_ref_token(), '#', Kind::Count),
        Expr::DataTableColumn(column) => table_column(&column),
        Expr::FunctionCall(call) => Kind::Call(called(&call, Vec::new())),
        Expr::QuantifiedField(quantified) => {
            let field = field_expr(quantified.field()?);
            // A field or a variable, which calls this no further.
            let field = leaf(field)?;
            Kind::Each(every(&quantified), Box::new(field))
        }
        _ => return None,
    };
    Some(Part { at, is })
}

verus! {

/// The characters of a text that may be missing.
pub open spec fn view_of(text: Option<&str>) -> Option<Seq<char>> {
    match text {
        Some(text) => Some(text@),
        None => None,
    }
}

/// The same for a text of its own.
pub open spec fn text_of(text: Option<String>) -> Option<Seq<char>> {
    match text {
        Some(text) => Some(text@),
        None => None,
    }
}

/// The windows of the words of a `match`. Without `after` or `before`: `by` and
/// `over every` are tumbling, `over` hops. With one, only `over` and a pivot make
/// a window. Everything else is `Other`.
pub open spec fn windows_of(
    kind: Seq<char>,
    direction: Option<Seq<char>>,
    every: bool,
    pivot: Option<String>,
) -> WindowKind {
    match direction {
        None => if kind == "by"@ || (kind == "over"@ && every) {
            WindowKind::Tumbling
        } else if kind == "over"@ {
            WindowKind::Hop
        } else {
            WindowKind::Other
        },
        Some(direction) => match pivot {
            Some(pivot) => if kind == "over"@ && direction == "after"@ {
                WindowKind::After(pivot)
            } else if kind == "over"@ && direction == "before"@ {
                WindowKind::Before(pivot)
            } else {
                WindowKind::Other
            },
            None => WindowKind::Other,
        },
    }
}

/// The six comparisons. No other text is one.
pub open spec fn sign_of(written: Seq<char>) -> Option<Sign> {
    if written == "="@ {
        Some(Sign::Eq)
    } else if written == "!="@ {
        Some(Sign::Ne)
    } else if written == "<"@ {
        Some(Sign::Lt)
    } else if written == "<="@ {
        Some(Sign::Le)
    } else if written == ">"@ {
        Some(Sign::Gt)
    } else if written == ">="@ {
        Some(Sign::Ge)
    } else {
        None
    }
}

/// `+`, `-`, `*` and `/` are themselves. Every other text is modulo.
pub open spec fn operator_of(written: Seq<char>) -> Operator {
    if written == "+"@ {
        Operator::Add
    } else if written == "-"@ {
        Operator::Subtract
    } else if written == "*"@ {
        Operator::Multiply
    } else if written == "/"@ {
        Operator::Divide
    } else {
        Operator::Modulo
    }
}

/// `any` and `all` in any case. Else the number the digits write, after one `+`
/// at most, where a `usize` holds it. Else a number past every list.
pub open spec fn least_of(written: Seq<char>) -> Least {
    if g::is(written, "any"@) {
        Least::Any
    } else if g::is(written, "all"@) {
        Least::All
    } else {
        match parse_u64_spec(written) {
            Some(n) => if n <= usize::MAX {
                Least::Number(n as usize)
            } else {
                Least::Past
            },
            None => Least::Past,
        }
    }
}

/// A literal without its first and last character: none where it has fewer than
/// two, or where one of these two is not ASCII.
pub open spec fn between_ends(written: Seq<char>) -> Option<Seq<char>> {
    if written.len() >= 2 && written[0] <= '\u{7f}' && written.last() <= '\u{7f}' {
        Some(written.subrange(1, written.len() - 1))
    } else {
        None
    }
}

/// The text inside quotes, its escapes read. `\n`, `\r`, `\t`, `\"` and `\\` are
/// the pages'. Another one loses its backslash, or keeps it when `keep`. A
/// backslash at the end stays.
pub open spec fn unescaped(text: Seq<char>, keep: bool) -> Seq<char>
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else if text[0] != '\\' || text.len() == 1 {
        seq![text[0]] + unescaped(text.skip(1), keep)
    } else {
        let c = text[1];
        let read = if c == 'n' {
            seq!['\n']
        } else if c == 'r' {
            seq!['\r']
        } else if c == 't' {
            seq!['\t']
        } else if c == '"' || c == '\\' || !keep {
            seq![c]
        } else {
            seq!['\\', c]
        };
        read + unescaped(text.skip(2), keep)
    }
}

/// The readings of a string literal: none without its quotes; the text between
/// them when raw; else the text read without and with the backslash of an unknown
/// escape, once when the two are the same.
pub open spec fn readings_of(raw: bool, written: Seq<char>) -> Seq<Seq<char>> {
    match between_ends(written) {
        None => Seq::empty(),
        Some(inner) => if raw {
            seq![inner]
        } else if unescaped(inner, false) == unescaped(inner, true) {
            seq![unescaped(inner, false)]
        } else {
            seq![unescaped(inner, false), unescaped(inner, true)]
        },
    }
}

/// Each `\/`, from the left, as `/`. Every other character stays.
pub open spec fn unslashed(text: Seq<char>) -> Seq<char>
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else if text.len() >= 2 && text[0] == '\\' && text[1] == '/' {
        seq!['/'] + unslashed(text.skip(2))
    } else {
        seq![text[0]] + unslashed(text.skip(1))
    }
}

/// The pattern of a regular expression literal: what is between its ends, with
/// `\/` as `/`.
pub open spec fn pattern_of(written: Seq<char>) -> Option<Seq<char>> {
    match between_ends(written) {
        Some(inner) => Some(unslashed(inner)),
        None => None,
    }
}

/// The backslash that `pattern` has read and not yet written.
spec fn held_back(held: bool) -> Seq<char> {
    if held {
        seq!['\\']
    } else {
        Seq::empty()
    }
}

/// How many ASCII digits a text begins with.
pub open spec fn digits_at_start(text: Seq<char>) -> int
    decreases text.len(),
{
    if text.len() > 0 && '0' <= text[0] <= '9' {
        1 + digits_at_start(text.skip(1))
    } else {
        0
    }
}

/// The seconds of one of the units of a duration literal, in any case.
pub open spec fn letter_seconds(unit: Seq<char>) -> Option<int> {
    if g::is(unit, "s"@) {
        Some(1int)
    } else if g::is(unit, "m"@) {
        Some(60int)
    } else if g::is(unit, "h"@) {
        Some(3_600int)
    } else if g::is(unit, "d"@) {
        Some(86_400int)
    } else if g::is(unit, "w"@) {
        Some(604_800int)
    } else {
        None
    }
}

/// Digits, then `s`, `m`, `h`, `d` or `w`, and no more than a hundred years of
/// 365 days in all. Everything else has no length.
pub open spec fn seconds_written(written: Seq<char>) -> Option<i64> {
    let digits = written.take(digits_at_start(written));
    match letter_seconds(written.skip(digits_at_start(written))) {
        Some(unit) => if is_digits(digits) && dec(digits) * unit <= 3_153_600_000 {
            Some((dec(digits) * unit) as i64)
        } else {
            None
        },
        None => None,
    }
}

/// What `str::parse::<i64>` reads: after a `-`, digits down to the least `i64`;
/// else digits, after one `+` at most, up to the most.
pub open spec fn whole(written: Seq<char>) -> Option<i64> {
    if written.len() > 0 && written[0] == '-' {
        let digits = written.drop_first();
        if is_digits(digits) && dec(digits) <= -(i64::MIN as int) {
            Some((-(dec(digits) as int)) as i64)
        } else {
            None
        }
    } else {
        match parse_u64_spec(written) {
            Some(n) => if n <= i64::MAX {
                Some(n as i64)
            } else {
                None
            },
            None => None,
        }
    }
}

/// The seconds of one of the words a window is written with, in any case. A
/// month is none: it has no length.
pub open spec fn word_seconds(word: Seq<char>) -> Option<int> {
    if g::is(word, "m"@) || g::is(word, "minute"@) || g::is(word, "minutes"@) {
        Some(60int)
    } else if g::is(word, "h"@) || g::is(word, "hour"@) || g::is(word, "hours"@) {
        Some(3_600int)
    } else if g::is(word, "d"@) || g::is(word, "day"@) || g::is(word, "days"@) {
        Some(86_400int)
    } else if g::is(word, "w"@) || g::is(word, "week"@) || g::is(word, "weeks"@) {
        Some(604_800int)
    } else {
        None
    }
}

/// The count, one where none is written, times the word's seconds. None for
/// another word, a count that is no `i64`, or a product that is none.
pub open spec fn window_seconds(word: Seq<char>, count: Option<Seq<char>>) -> Option<i64> {
    let n = match count {
        Some(count) => whole(count),
        None => Some(1i64),
    };
    match (word_seconds(word), n) {
        (Some(unit), Some(n)) => if i64::MIN <= n * unit <= i64::MAX {
            Some((n * unit) as i64)
        } else {
            None
        },
        _ => None,
    }
}

/// The run of digits a text begins with ends at the first other character.
proof fn lemma_digits_at_start(text: Seq<char>, n: int)
    requires
        0 <= n <= text.len(),
        forall|j: int| 0 <= j < n ==> '0' <= #[trigger] text[j] <= '9',
        n == text.len() || !('0' <= text[n] <= '9'),
    ensures
        digits_at_start(text) == n,
    decreases n,
{
    if n > 0 {
        assert('0' <= text[0] <= '9');
        assert forall|j: int| 0 <= j < n - 1 implies '0' <= #[trigger] text.skip(1)[j] <= '9' by {
            assert(text.skip(1)[j] == text[j + 1]);
        }
        lemma_digits_at_start(text.skip(1), n - 1);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// The reading of a text that parses.
    fn file(source: &str) -> File {
        let (root, error) = crate::tree_and_first_error(source);
        assert_eq!(error, None, "{source}");
        read(root)
    }

    fn rule_of(sections: &str) -> Query {
        let mut rules = file(&format!("rule r {{ {sections} }}")).rules;
        assert_eq!(rules.len(), 1);
        rules.remove(0)
    }

    fn part_of(line: &Line) -> &Part {
        match &line.says {
            Says::Part(part) => part,
            other => panic!("{other:?}"),
        }
    }

    /// The one line of an `events` section.
    fn expression(written: &str) -> Part {
        let query = rule_of(&format!("events: {written}"));
        assert_eq!(query.events.len(), 1, "{written}");
        part_of(&query.events[0]).clone()
    }

    fn all(of: &[Part]) -> String {
        of.iter().map(show).collect::<Vec<_>>().join(", ")
    }

    fn arguments_of(of: &[Argument]) -> String {
        of.iter()
            .map(|a| {
                let value = a.value.as_ref().map_or_else(|| "*".to_owned(), show);
                match &a.name {
                    Some(name) => format!("{name}: {value}"),
                    None => value,
                }
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn path_of(path: &Path) -> String {
        let mut out = if path.of.is_empty() {
            String::new()
        } else {
            format!("${}", path.of)
        };
        for step in &path.steps {
            match step {
                Step::Name(name) => out.push_str(&format!(".{name}")),
                Step::Key(key) => out.push_str(&format!("[{key:?}]")),
                Step::Number(n) => out.push_str(&format!("[{n}]")),
            }
        }
        if !path.known {
            out.push('?');
        }
        out
    }

    /// A part as one line.
    fn show(part: &Part) -> String {
        match &part.is {
            Kind::And(of) => format!("and({})", all(of)),
            Kind::Or(of) => format!("or({})", all(of)),
            Kind::Not(of) => format!("not({})", show(of)),
            Kind::Compare(left, sign, right, nocase) => {
                format!("{sign:?}({}, {}){}", show(left), show(right), flag(*nocase))
            }
            Kind::In(left, how, right, nocase) => {
                format!(
                    "in {how:?}({}, {}){}",
                    show(left),
                    show(right),
                    flag(*nocase)
                )
            }
            Kind::Call(call) => format!(
                "{}({}){}",
                call.name,
                arguments_of(&call.args),
                flag(call.nocase)
            ),
            Kind::Math(first, rest) => {
                let rest: Vec<_> = rest
                    .iter()
                    .map(|(by, of)| format!(" {by:?} {}", show(of)))
                    .collect();
                format!("math({}{})", show(first), rest.concat())
            }
            Kind::Minus(of) => format!("minus({})", show(of)),
            Kind::If(of) => format!("if({})", all(of)),
            Kind::Of(least, of) => format!("{least:?} of({})", all(of)),
            Kind::Each(every, of) => {
                format!("{}({})", if *every { "all" } else { "any" }, show(of))
            }
            Kind::Field(path) => path_of(path),
            Kind::Column(table, column) => format!("%{table}.{column}"),
            Kind::Variable(name) => format!("${name}"),
            Kind::Count(name) => format!("#{name}"),
            Kind::Bound(start) => format!("bound {start}"),
            Kind::Array(of) => format!("[{}]", all(of)),
            Kind::Word(name) => format!("word {name}"),
            Kind::List(name) => format!("%{name}"),
            Kind::Write(write) => format!(
                "%{}!{}({})",
                write.table,
                write.function,
                arguments_of(&write.args)
            ),
            Kind::Text(texts) => format!("{texts:?}"),
            Kind::Regex(pattern) => format!("/{pattern}/"),
            Kind::Int(n) => format!("int {n}"),
            Kind::Real(x) => format!("real {x}"),
            Kind::Duration(s) => format!("{s}s"),
            Kind::Bool(b) => format!("{b}"),
            Kind::Broken(of) => format!("broken({})", all(of)),
            Kind::Deep(of, _) => format!("deep({})", all(of)),
        }
    }

    const fn flag(nocase: bool) -> &'static str {
        if nocase { " nocase" } else { "" }
    }

    fn check(cases: &[(&str, &str)]) {
        for (written, is) in cases {
            assert_eq!(show(&expression(written)), *is, "{written}");
        }
    }

    fn text_at(source: &str, at: ByteSpan) -> &str {
        source.get(at.start..at.end).expect("a place in the text")
    }

    #[test]
    fn each_operator_is_its_kind() {
        check(&[
            ("$a and $b", "and($a, $b)"),
            ("$a or $b", "or($a, $b)"),
            ("not $a", "not($a)"),
            ("!$a", "not($a)"),
            ("-$a", "minus($a)"),
            ("$a = 1", "Eq($a, int 1)"),
            ("$a != 1", "Ne($a, int 1)"),
            ("$a < 1", "Lt($a, int 1)"),
            ("$a <= 1", "Le($a, int 1)"),
            ("$a > 1", "Gt($a, int 1)"),
            ("$a >= 1", "Ge($a, int 1)"),
            ("$a = $b nocase", "Eq($a, $b) nocase"),
            ("$a in %l", "in Plain($a, %l)"),
            ("$a IN REGEX %l", "in Regex($a, %l)"),
            ("$a in cidr %t.c NOCASE", "in Cidr($a, %t.c) nocase"),
            ("$a + $b - $c", "math($a Add $b Subtract $c)"),
            (
                "$a * $b / $c % $d",
                "math($a Multiply $b Divide $c Modulo $d)",
            ),
            ("if($a, 1)", "if($a, int 1)"),
            ("if($a, 1, 2)", "if($a, int 1, int 2)"),
            ("any of [$a, $b]", "Any of($a, $b)"),
            ("ALL of [$a]", "All of($a)"),
            ("2 of [$a, $b, $c]", "Number(2) of($a, $b, $c)"),
            ("99999999999999999999999 of [$a]", "Past of($a)"),
            ("any $e.a = 1", "Eq(any($e.a), int 1)"),
            ("ALL $e.a = 1", "Eq(all($e.a), int 1)"),
            ("all a.b = 1", "Eq(all(.a.b), int 1)"),
            ("any $x", "any($x)"),
            ("$x", "$x"),
            ("#e > 1", "Gt(#e, int 1)"),
            ("window_start < window_end", "Lt(bound true, bound false)"),
            ("[1, 2,]", "[int 1, int 2]"),
            ("ip = %t.c", "Eq(word ip, %t.c)"),
        ]);
    }

    /// The translation boxes `!a` where a value stands and not `not a`: the
    /// text at the part says which it was.
    #[test]
    fn a_negation_begins_where_its_sign_does() {
        for (written, first) in [("(!$a)", "!"), ("(not $a)", "n")] {
            let source = format!("rule r {{ events: {written} }}");
            let line = file(&source).rules[0].events[0].clone();
            let at = part_of(&line).at;
            assert_eq!(text_at(&source, at).get(..1), Some(first), "{written}");
        }
    }

    #[test]
    fn a_chain_is_one_list_whatever_its_parentheses() {
        check(&[
            ("$a and ($b and ($c and $d))", "and($a, $b, $c, $d)"),
            ("(($a and $b) and $c) and $d", "and($a, $b, $c, $d)"),
            ("$a or ($b or $c) or $d", "or($a, $b, $c, $d)"),
            ("$a or ($b and $c)", "or($a, and($b, $c))"),
            ("$a and ($b or $c)", "and($a, or($b, $c))"),
            ("(($a))", "$a"),
            ("not (($a and $b))", "not(and($a, $b))"),
        ]);
    }

    #[test]
    fn a_part_is_without_its_parentheses_and_a_line_with_them() {
        let source = "rule r { events: (($a = (1)) and ($b)) }";
        let line = file(source).rules[0].events[0].clone();
        assert_eq!(text_at(source, line.at), "(($a = (1)) and ($b))");
        let part = part_of(&line);
        assert_eq!(text_at(source, part.at), "($a = (1)) and ($b)");
        let Kind::And(of) = &part.is else {
            panic!("{part:?}");
        };
        assert_eq!(text_at(source, of[0].at), "$a = (1)");
        assert_eq!(text_at(source, of[1].at), "$b");
        let Kind::Compare(left, _, right, _) = &of[0].is else {
            panic!("{part:?}");
        };
        assert_eq!(text_at(source, left.at), "$a");
        assert_eq!(text_at(source, right.at), "1");
    }

    #[test]
    fn each_literal_is_read() {
        let long = format!("1{}.0", "0".repeat(400));
        check(&[
            ("true", "true"),
            ("FALSE", "false"),
            ("12", "int 12"),
            ("9223372036854775807", "int 9223372036854775807"),
            ("9223372036854775808", "broken()"),
            ("1.5", "real 1.5"),
            (&long, "broken()"),
            ("5s", "5s"),
            ("5m", "300s"),
            ("5h", "18000s"),
            ("5d", "432000s"),
            ("2w", "1209600s"),
            ("3153600000s", "3153600000s"),
            ("3153600001s", "broken()"),
            ("9223372036854775807w", "broken()"),
            (r#""a b""#, r#"["a b"]"#),
            (r#""""#, r#"[""]"#),
            (r#""a\n\r\t\"\\z""#, r#"["a\n\r\t\"\\z"]"#),
            (r#""a\.b""#, r#"["a.b", "a\\.b"]"#),
            ("`a\\.b`", r#"["a\\.b"]"#),
            (r"/a\/b\.c/", r"/a/b\.c/"),
        ]);
    }

    #[test]
    fn a_path_is_its_steps() {
        check(&[
            ("$e.principal.ip", "$e.principal.ip"),
            (
                r#"$e.additional.fields["k"]"#,
                r#"$e.additional.fields["k"]"#,
            ),
            ("$e.target.ip[0]", "$e.target.ip[0]"),
            ("$e.ip[99999999999999999999]", "$e.ip[9223372036854775807]"),
            (r#"$e.a["x\.y"]"#, r#"$e.a["x\\.y"]?"#),
            (r#"$e.a["x\.y"].b["z"]"#, r#"$e.a["x\\.y"].b["z"]?"#),
            (r#"$e.a["x\ny"]"#, r#"$e.a["x\ny"]"#),
            ("$e.a[`x\\.y`]", r#"$e.a["x\\.y"]"#),
            ("principal.hostname", ".principal.hostname"),
            (r#"labels["k"][1]"#, r#".labels["k"][1]"#),
        ]);
    }

    #[test]
    fn a_call_is_its_name_and_arguments() {
        check(&[
            ("f()", "f()"),
            ("Count($e.a)", "count($e.a)"),
            ("Strings.To_Lower($a)", "strings.to_lower($a)"),
            ("re.regex($e.a, /x/) NOCASE", "re.regex($e.a, /x/) nocase"),
            (
                r#"m.q(period: 1d, metric: value_sum, a.b: $u, p["k"]: *)"#,
                r#"m.q(period: 86400s, metric: word value_sum, a.b: $u, p["k"]: *)"#,
            ),
        ]);
    }

    #[test]
    fn an_argument_is_where_the_query_writes_it() {
        let source = "rule r { events: f((1), period : (1d), agg: *) }";
        let line = file(source).rules[0].events[0].clone();
        let Kind::Call(call) = &part_of(&line).is else {
            panic!("{line:?}");
        };
        let at: Vec<_> = call.args.iter().map(|a| text_at(source, a.at)).collect();
        assert_eq!(at, ["(1)", "period : (1d)", "agg: *"]);
        let written: Vec<_> = call
            .args
            .iter()
            .map(|a| a.value_at.map(|at| text_at(source, at)))
            .collect();
        assert_eq!(written, [Some("(1)"), Some("(1d)"), None]);
        let values: Vec<_> = call
            .args
            .iter()
            .map(|a| a.value.as_ref().map(|v| text_at(source, v.at)))
            .collect();
        assert_eq!(values, [Some("1"), Some("1d"), None]);
        let names: Vec<_> = call.args.iter().map(|a| a.name.as_deref()).collect();
        assert_eq!(names, [None, Some("period"), Some("agg")]);
    }

    #[test]
    fn a_table_call_and_a_column_are_their_names() {
        check(&[
            ("%t.c", "%t.c"),
            ("%list", "%list"),
            ("%t.Write_Row(a: $x, $y)", "%t!Write_Row(a: $x, $y)"),
            ("%t.read()", "%t!read()"),
        ]);
    }

    #[test]
    fn what_lacks_a_part_is_broken_with_the_parts_it_has() {
        for (written, is) in [
            ("$a =", "broken($a)"),
            ("not", "broken()"),
            ("!", "broken()"),
            ("-", "broken()"),
            ("$a +", "broken($a)"),
            ("$a in", "broken($a)"),
            ("any of", "broken()"),
            ("()", "broken()"),
            ("any", "broken()"),
        ] {
            let (root, error) =
                crate::tree_and_first_error(&format!("rule r {{ events: {written}"));
            assert!(error.is_some(), "{written}");
            let file = read(root);
            let line = &file.rules[0].events[0];
            assert_eq!(show(part_of(line)), is, "{written}");
        }
    }

    #[test]
    fn a_rule_has_each_section_with_those_of_its_kind() {
        let source = r#"rule r {
  meta:
    author = "a"
  events:
    $a
  match:
    $x, $e.principal.ip, target.ip over 5m
  outcome:
    $risk = 1
  condition:
    $e
  options:
    Allow_Zero_Values = TRUE
    suppression_window = 1h
  export:
    %t.write_row(a: $x)
  dedup:
    $x, $y
  order:
    $x desc, $y asc, $z
  limit:
    7
  select:
    $x
  unselect:
    $y
  events:
    ($b)
  match:
    $z by 1h
  dedup:
  order:
}"#;
        let q = file(source).rules.remove(0);
        assert_eq!(q.at, ByteSpan::new(0, source.len()));
        let lines =
            |lines: &[Line]| -> Vec<String> { lines.iter().map(|l| show(part_of(l))).collect() };
        assert_eq!(lines(&q.events), ["$a", "$b"]);
        assert_eq!(text_at(source, q.events[1].at), "($b)");
        assert_eq!(lines(&q.outcome), ["Eq($risk, int 1)"]);
        assert_eq!(lines(&q.condition), ["$e"]);
        assert_eq!(lines(&q.export), ["%t!write_row(a: $x)"]);
        let settings: Vec<_> = q
            .options
            .iter()
            .map(|s| {
                let value = s.value.as_ref().map(|(at, v)| {
                    assert_eq!(text_at(source, *at), v);
                    v.as_str()
                });
                (text_at(source, s.at), s.name.as_str(), value)
            })
            .collect();
        assert_eq!(
            settings,
            [
                (
                    "Allow_Zero_Values = TRUE",
                    "allow_zero_values",
                    Some("TRUE")
                ),
                ("suppression_window = 1h", "suppression_window", Some("1h")),
            ]
        );
        assert_eq!(q.matched.len(), 2);
        assert_eq!(all(&q.matched[0].by), "$x, $e.principal.ip, .target.ip");
        assert_eq!(all(&q.matched[1].by), "$z");
        assert!(text_at(source, q.matched[0].at).starts_with("match:"));
        assert_eq!(text_at(source, q.matched[0].by[0].at), "$x");
        let window = q.matched[0].window.as_ref().expect("a window");
        assert_eq!(text_at(source, window.at), "over 5m");
        assert_eq!(
            (window.seconds, &window.kind),
            (Some(300), &WindowKind::Hop)
        );
        assert_eq!(q.dedup.len(), 2);
        assert_eq!(all(&q.dedup[0].of), "$x, $y");
        assert!(q.dedup[1].of.is_empty());
        assert!(text_at(source, q.dedup[0].at).starts_with("dedup:"));
        assert_eq!(q.order.len(), 2);
        let by: Vec<_> = q.order[0].by.iter().map(|(p, d)| (show(p), *d)).collect();
        assert_eq!(
            by,
            [
                ("$x".to_owned(), true),
                ("$y".to_owned(), false),
                ("$z".to_owned(), false)
            ]
        );
        assert!(text_at(source, q.order[0].at).starts_with("order:"));
        assert!(q.order[1].by.is_empty());
        assert_eq!(q.limit.len(), 1);
        assert_eq!(q.limit[0].most, 7);
        assert!(text_at(source, q.limit[0].at).starts_with("limit:"));
        assert!(!q.limit_unsaid);
        assert_eq!(all(&q.select[0].of), "$x");
        assert!(text_at(source, q.select[0].at).starts_with("select:"));
        assert_eq!(all(&q.unselect[0].of), "$y");
        assert!(text_at(source, q.unselect[0].at).starts_with("unselect:"));
        assert!(q.setup.is_empty());
    }

    #[test]
    fn a_limit_is_the_number_it_says() {
        for (written, most, unsaid) in [
            ("limit: 0", vec![0], false),
            ("limit: 4294967295", vec![u32::MAX], false),
            ("limit: 4294967294", vec![u32::MAX - 1], false),
            ("limit: 4294967296", vec![u32::MAX], false),
            ("limit:", vec![], true),
            ("limit: 1 limit: limit: 2", vec![1, 2], true),
        ] {
            let q = rule_of(written);
            let said: Vec<_> = q.limit.iter().map(|l| l.most).collect();
            assert_eq!((said, q.limit_unsaid), (most, unsaid), "{written}");
        }
    }

    #[test]
    fn an_order_goes_down_for_desc_in_any_case() {
        for written in ["desc", "DESC", "Desc"] {
            let q = rule_of(&format!("order: $x {written}"));
            assert!(q.order[0].by[0].1, "{written}");
        }
    }

    #[test]
    fn a_setup_line_is_named_after_its_first_variable() {
        let q = rule_of("setup: graph_exclude($g.a = $h.b) events: $e");
        assert_eq!(q.setup[0].variable.as_deref(), Some("g"));
    }

    #[test]
    fn a_match_without_a_clause_is_left_out() {
        assert!(rule_of("match:").matched.is_empty());
        let q = rule_of("match: $a");
        assert_eq!(q.matched[0].window, None);
    }

    #[test]
    fn a_window_is_its_length_and_its_kind() {
        use WindowKind::{After, Before, Hop, Other, Tumbling};
        let after = |v: &str| After(v.to_owned());
        for (written, seconds, kind) in [
            ("over 5m", Some(300), Hop),
            ("OVER 5M", Some(300), Hop),
            ("by 5m", Some(300), Tumbling),
            ("over every 5m", Some(300), Tumbling),
            ("by day", Some(86_400), Tumbling),
            ("BY 2 Hours", Some(7_200), Tumbling),
            ("by first minute", Some(60), Tumbling),
            ("by 1 fortnight", None, Tumbling),
            ("over 9223372036854775807w", None, Hop),
            ("over 5m after $p", Some(300), after("p")),
            ("over 5m BEFORE $p", Some(300), Before("p".to_owned())),
            ("by 5m after $p", Some(300), Other),
        ] {
            let q = rule_of(&format!("match: $x {written}"));
            let window = q.matched[0].window.clone().expect("a window");
            assert_eq!((window.seconds, window.kind), (seconds, kind), "{written}");
        }
    }

    #[test]
    fn windows_are_the_words_of_match() {
        use WindowKind::{After, Before, Hop, Other, Tumbling};
        let pivot = Some("p".to_owned());
        for (kind, direction, every, pivot, is) in [
            ("by", None, false, None, Tumbling),
            ("by", None, false, pivot.clone(), Tumbling),
            ("over", None, true, None, Tumbling),
            ("over", None, false, None, Hop),
            ("", None, true, None, Other),
            ("", None, false, None, Other),
            (
                "over",
                Some("after"),
                false,
                pivot.clone(),
                After("p".to_owned()),
            ),
            (
                "over",
                Some("before"),
                true,
                pivot.clone(),
                Before("p".to_owned()),
            ),
            ("over", Some("after"), false, None, Other),
            ("over", Some("before"), false, None, Other),
            ("over", Some("within"), false, pivot.clone(), Other),
            ("by", Some("after"), false, pivot.clone(), Other),
            ("by", Some("before"), false, pivot, Other),
        ] {
            assert_eq!(
                windows(kind, direction, every, pivot),
                is,
                "{kind} {direction:?} {every}"
            );
        }
    }

    #[test]
    fn a_unit_word_is_its_seconds() {
        for (word, count, is) in [
            ("minute", Some("3"), Some(180)),
            ("MINUTES", Some("3"), Some(180)),
            ("m", Some("3"), Some(180)),
            ("hour", Some("2"), Some(7_200)),
            ("h", None, Some(3_600)),
            ("DAYS", Some("2"), Some(172_800)),
            ("d", None, Some(86_400)),
            ("week", Some("1"), Some(604_800)),
            ("w", Some("2"), Some(1_209_600)),
            // No plural of a letter, and no seconds.
            ("ms", Some("1"), None),
            ("hs", Some("1"), None),
            ("ds", None, None),
            ("ws", None, None),
            ("s", None, None),
            ("second", None, None),
            ("seconds", Some("3"), None),
            ("dayss", None, None),
            ("month", None, None),
            ("mo", Some("1"), None),
            ("year", None, None),
            ("day", Some("x"), None),
            ("week", Some("9223372036854775807"), None),
        ] {
            assert_eq!(unit_seconds(word, count), is, "{word} {count:?}");
        }
    }

    #[test]
    fn a_duration_is_its_seconds() {
        for (written, is) in [
            ("0s", Some(0)),
            ("1S", Some(1)),
            ("2m", Some(120)),
            ("2h", Some(7_200)),
            ("2d", Some(172_800)),
            ("2w", Some(1_209_600)),
            ("36500d", Some(3_153_600_000)),
            ("36501d", None),
            ("2y", None),
            ("2", None),
            ("m", None),
        ] {
            assert_eq!(seconds_of(written), is, "{written}");
        }
    }

    #[test]
    fn the_small_readers_take_their_edges() {
        assert_eq!(sign("in"), None);
        assert_eq!(operator("%"), Operator::Modulo);
        assert_eq!(least("Any"), Least::Any);
        assert_eq!(least("0"), Least::Number(0));
        assert_eq!(pattern(""), None);
        assert_eq!(pattern("/"), None);
        assert_eq!(pattern("//"), Some(String::new()));
        assert_eq!(real("inf"), None);
        assert_eq!(real("nan"), None);
        assert_eq!(real("x"), None);
        assert_eq!(real("-2.5"), Some(-2.5));
        assert_eq!(readings(false, ""), Vec::<String>::new());
        assert_eq!(readings(false, "\""), Vec::<String>::new());
        assert_eq!(readings(false, "\"a\\\""), ["a\\"]);
    }

    #[test]
    fn a_setup_line_says_what_it_does_to_the_graph() {
        let source = "rule r { setup: $a
  graph_exclude($g.a = %t.c)
  Graph_Exclude($g.a = %t.c)
  graph_override($h.b = 1)
  graph_append [$i, %t]
  events: $e }";
        let q = file(source).rules.remove(0);
        let setup: Vec<_> = q
            .setup
            .iter()
            .map(|c| {
                let does = match &c.does {
                    Does::Exclude(on) => {
                        format!("exclude {}", on.as_ref().map(show).unwrap_or_default())
                    }
                    Does::Override => "override".to_owned(),
                    Does::Append => "append".to_owned(),
                    Does::Nothing => "nothing".to_owned(),
                };
                (text_at(source, c.at), c.variable.as_deref(), does)
            })
            .collect();
        // The operations come first.
        assert_eq!(
            setup,
            [
                (
                    "graph_exclude($g.a = %t.c)",
                    Some("g"),
                    "exclude Eq($g.a, %t.c)".to_owned()
                ),
                (
                    "Graph_Exclude($g.a = %t.c)",
                    Some("g"),
                    "override".to_owned()
                ),
                ("graph_override($h.b = 1)", Some("h"), "override".to_owned()),
                ("graph_append [$i, %t]", Some("i"), "append".to_owned()),
                ("$a", Some("a"), "nothing".to_owned()),
            ]
        );
        let none = rule_of("setup: graph_append [%t] events: $e");
        assert_eq!(none.setup[0].variable, None);
    }

    #[test]
    fn a_join_line_has_its_variables_or_its_comparison() {
        let q = rule_of("events: cross join $a, $b\n left join $e.a = %t.b\n $c condition: $e");
        assert_eq!(q.events.len(), 3);
        assert_eq!(
            q.events[0].says,
            Says::Cross(vec!["a".to_owned(), "b".to_owned()])
        );
        let Says::Outer(Some(on)) = &q.events[1].says else {
            panic!("{q:?}");
        };
        assert_eq!(show(on), "Eq($e.a, %t.b)");
    }

    #[test]
    fn a_search_has_its_stages_first() {
        let source = "stage one { a.b = 1 match: $x }\nstage two { $x }\n$y\nlimit: 3";
        let file = file(source);
        assert!(file.rules.is_empty());
        let search = file.search.expect("a search");
        let names: Vec<_> = search.stages.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, ["one", "two"]);
        let one = &search.stages[0].1;
        assert_eq!(text_at(source, one.at), "stage one { a.b = 1 match: $x }");
        assert_eq!(show(part_of(&one.events[0])), "Eq(.a.b, int 1)");
        assert_eq!(all(&one.matched[0].by), "$x");
        assert_eq!(show(part_of(&search.stages[1].1.events[0])), "$x");
        assert_eq!(search.query.events.len(), 1);
        assert_eq!(show(part_of(&search.query.events[0])), "$y");
        assert_eq!(search.query.limit[0].most, 3);
    }

    #[test]
    fn a_search_without_anything_is_none() {
        for source in ["", "  // nothing\n", "rule r { events: $a }"] {
            assert_eq!(file(source).search, None, "{source}");
        }
        for source in ["$a", "match:", "stage a { $b } $c", "events: $a"] {
            assert!(file(source).search.is_some(), "{source}");
        }
        assert_eq!(file("rule a { } rule b { }").rules.len(), 2);
    }

    /// `written` behind `count` times `not`.
    fn under_nots(count: usize, written: &str) -> Part {
        let mut part = expression(&format!("{}{written}", "not ".repeat(count)));
        for _ in 0..count {
            let Kind::Not(of) = part.is else {
                panic!("{part:?}");
            };
            part = *of;
        }
        part
    }

    #[test]
    fn what_is_in_thirty_two_others_is_deep() {
        assert_eq!(show(&under_nots(31, "$a")), "$a");
        assert_eq!(show(&under_nots(32, "$a")), "deep($a)");
        assert_eq!(show(&under_nots(32, "1")), "deep()");
        // A chain is one expression, whatever its parentheses.
        assert_eq!(
            show(&under_nots(30, "($a and ($b and $c))")),
            "and($a, $b, $c)"
        );
        assert_eq!(
            show(&under_nots(31, "($a and ($b and $c))")),
            "and(deep($a), deep($b), deep($c))"
        );
    }

    #[test]
    fn a_deep_part_lists_what_is_read_in_it() {
        let written = "(strings.f($e.a[\"k\"], $x, #e, %t.c, a.b: c.d, any $e.b, ALL $y, p.q = %l) nocase \
                       or $z in %t.c or %t.d in %l or max(g.h) or any of [%u.v])";
        assert_eq!(
            show(&under_nots(32, written)),
            "deep(strings.f() nocase, $e.a[\"k\"], $x, #e, %t.c, .c.d, any($e.b), all($y), .p.q, \
             $z, max(), .g.h, %u.v)"
        );
        for (written, is) in [
            ("any $e.b", "deep(any($e.b))"),
            ("%t.c", "deep(%t.c)"),
            ("#x", "deep(#x)"),
            ("f()", "deep(f())"),
            ("(a.b)", "deep(.a.b)"),
        ] {
            assert_eq!(show(&under_nots(32, written)), is, "{written}");
        }
        // The field behind `any` is deeper than the `any`.
        assert_eq!(show(&under_nots(31, "any $e.b")), "any(deep($e.b))");
    }

    /// A list, an `if`, an `of` and a sum are each one more level, as `not` is.
    #[test]
    fn the_parts_of_a_list_an_if_an_of_and_a_sum_are_one_deeper() {
        for (written, is) in [
            ("[$a]", "[deep($a)]"),
            ("if($a, $b)", "if(deep($a), deep($b))"),
            ("any of [$a]", "Any of(deep($a))"),
            ("$a + $b", "math(deep($a) Add deep($b))"),
        ] {
            assert_eq!(show(&under_nots(31, written)), is, "{written}");
        }
    }

    #[test]
    fn a_deep_test_or_window_bound_has_a_plain_type() {
        for written in [
            "($a and $b)",
            "($a or $b)",
            "(not $a)",
            "($a in %l)",
            "window_start",
        ] {
            let deep = under_nots(32, written);
            assert!(
                matches!(deep.is, Kind::Deep(_, Gives::Plain)),
                "{written}: {deep:?}"
            );
        }
    }

    #[test]
    fn a_deep_part_says_what_gives_its_type() {
        let gives = |written: &str| match under_nots(32, written).is {
            Kind::Deep(_, Gives::Part(part)) => show(&part),
            Kind::Deep(_, gives) => format!("{gives:?}"),
            other => panic!("{other:?}"),
        };
        for (written, is) in [
            ("$a", "$a"),
            ("(a.b)", ".a.b"),
            ("#x", "#x"),
            ("%t.c", "%t.c"),
            ("any $e.b", "any($e.b)"),
            ("strings.f($a)", "strings.f()"),
            ("1", "Plain"),
            ("true", "Plain"),
            ("$a + 1", "Plain"),
            ("-$a", "Plain"),
            ("$a = 1", "Plain"),
            ("\"x\"", "Text"),
            ("`x`", "Text"),
            ("[1]", "Text"),
            // Through `if`, `min`, `max`, `window.first` and `window.last`.
            ("if($c, $a, $b)", "$a"),
            ("min(max(n: (if($c, 1))), $a)", "Plain"),
            ("window.first($a, window.last($b, \"x\"))", "Text"),
            // What lacks the part that is followed gives its own.
            ("min()", "min()"),
        ] {
            assert_eq!(gives(written), is, "{written}");
        }
        // Followed with no calls of its own, however long.
        let long = format!(
            "rule r {{ events: {}{}{} }}",
            "max(".repeat(200),
            "$a",
            ")".repeat(200)
        );
        let file = on_a_small_stack(&long);
        let mut part = part_of(&file.rules[0].events[0]);
        while let Kind::Call(call) = &part.is {
            part = call.args[0].value.as_ref().unwrap();
        }
        let Kind::Deep(_, Gives::Part(leaf)) = &part.is else {
            panic!("{part:?}");
        };
        assert_eq!(show(leaf), "$a");
    }

    /// Reads a text on a thread with a small stack. The tree is made and freed
    /// here: the parser is not what this is about.
    fn on_a_small_stack(source: &str) -> File {
        let (root, error) = crate::tree_and_first_error(source);
        assert_eq!(error, None, "{source}");
        let green = root.green().to_owned();
        let kept = green.clone();
        let file = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(move || read(SyntaxNode::new_root(green)))
            .expect("a thread")
            .join()
            .expect("read");
        drop(kept);
        file
    }

    #[test]
    fn deep_nesting_does_not_fill_the_stack() {
        let parens = format!(
            "rule r {{ events: {}$a{} }}",
            "(".repeat(1_000),
            ")".repeat(1_000)
        );
        let file = on_a_small_stack(&parens);
        assert_eq!(show(part_of(&file.rules[0].events[0])), "$a");
        let calls = format!(
            "rule r {{ events: {}$a{} }}",
            "f(".repeat(200),
            ")".repeat(200)
        );
        let file = on_a_small_stack(&calls);
        let is = show(part_of(&file.rules[0].events[0]));
        let deep = format!(
            "{}deep({}$a){}",
            "f(".repeat(DEEPEST),
            "f(), ".repeat(200 - DEEPEST),
            ")".repeat(DEEPEST)
        );
        assert_eq!(is, deep);
        let chained = format!("rule r {{ events: {}$a }}", "$a and ".repeat(5_000));
        let file = on_a_small_stack(&chained);
        let Kind::And(of) = &part_of(&file.rules[0].events[0]).is else {
            panic!("not a chain");
        };
        assert_eq!(of.len(), 5_001);
    }
}

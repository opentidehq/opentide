//! KQL: the shape of a query, whether its time functions need rebasing, and how to rebase them
//! (issue 06a), and its source filter (06b).
//!
//! Everything is read off the typed syntax tree of the query (`opentide_kql::inspect::syntax_tree`,
//! which is `None` for text that does not parse): never the text, so a literal `"now()"`, a
//! comment or a `let` named `now` is never taken for a call. A query that does not parse is
//! [`QueryShape::Unknown`].
//!
//! # Shape
//!
//! A query is [`QueryShape::RowWise`] when its source is a plain table (or a `union` of tables)
//! and every operator after it is a filter, a projection, a row-by-row parse or an order
//! (`OPERATORS`), with at most `let` bindings of constants, and no function of its expressions
//! needs more than the row it is applied to. Everything else, an unknown operator included, is
//! not: `summarize`, `distinct`, `count`, `take`, `limit`, `top`, `join`, `lookup`, a `let` that
//! binds a table or a function, `toscalar`, a subquery, `serialize` and the serialised functions
//! (`row_number`, `prev`, ...), `rand` and `new_guid` (a second run does not see the same row).
//! `sort` is row-wise: it changes the order of rows and not which rows there are, and whatever
//! reads the order (`take`, `top`, `serialize`, `row_number`) is itself not row-wise.
//!
//! A row-wise query that reads the clock (`time_relative`) is still sent run by run by the
//! planner: its `ago(1h)` is part of what it selects, so one query over the whole span would not
//! return what each run sees.
//!
//! # Rebasing
//!
//! `now()` becomes `datetime(<t>)` and `ago(d)` becomes `datetime(<t>) - d`, as the tree says
//! (`now(d)`, which adds an offset, becomes `datetime(<t>) + d`): inside `startofday(now())`, in
//! a `let`, in a function's body, one level inside another. The call is wrapped in parentheses
//! where it stands in an operand position the arithmetic could bind into (`x * ago(1h)`), and its
//! argument where it is more than one token (`ago(1h + 2h)`).

use jiff::Timestamp;
use opentide_kql::{SyntaxKind as K, SyntaxNode};

use super::classify::{Operators, combine};
use super::{NotRebasable, QueryShape, Rebase, SourceFilter};
use QueryShape::{Aggregating, RowWise, Unknown};

/// Each KQL tabular operator of the catalog (`data/catalogs/kql/core/operators.toml`), by name,
/// with its class. A test lists the catalog against this table, so an operator added to the
/// catalog fails it until it is classified here.
pub(super) const OPERATORS: Operators = Operators::new(&[
    ("as", RowWise),
    ("consume", Aggregating),
    ("count", Aggregating),
    ("datatable", Aggregating),
    ("distinct", Aggregating),
    ("evaluate", Aggregating),
    ("extend", RowWise),
    ("externaldata", Aggregating),
    ("facet", Aggregating),
    ("filter", RowWise),
    ("find", Aggregating),
    ("fork", Aggregating),
    ("getschema", Aggregating),
    ("graph-mark-components", Aggregating),
    ("graph-match", Aggregating),
    ("graph-shortest-paths", Aggregating),
    ("graph-to-table", Aggregating),
    ("invoke", Aggregating),
    ("join", Aggregating),
    ("limit", Aggregating),
    ("lookup", Aggregating),
    ("make-graph", Aggregating),
    ("make-series", Aggregating),
    ("mv-apply", Aggregating),
    ("mv-expand", RowWise),
    ("mvexpand", RowWise),
    ("order", RowWise),
    ("parse", RowWise),
    ("parse-kv", RowWise),
    ("parse-where", RowWise),
    ("partition", Aggregating),
    ("print", Aggregating),
    ("project", RowWise),
    ("project-away", RowWise),
    ("project-by-names", RowWise),
    ("project-keep", RowWise),
    ("project-rename", RowWise),
    ("project-reorder", RowWise),
    ("range", Aggregating),
    ("reduce", Aggregating),
    ("render", RowWise),
    ("sample", Aggregating),
    ("sample-distinct", Aggregating),
    ("scan", Aggregating),
    ("search", RowWise),
    ("serialize", Aggregating),
    ("sort", RowWise),
    ("summarize", Aggregating),
    ("take", Aggregating),
    ("top", Aggregating),
    ("top-hitters", Aggregating),
    ("top-nested", Aggregating),
    ("union", Aggregating),
    ("where", RowWise),
]);

/// The functions that make a row's value depend on more than the row: the serialised ones read
/// the rows around it (`prev`, `next`, `row_*`), `rand` and `new_guid` change from one query to
/// the next, and the ones that read another table or run a query (`table`, `materialize`,
/// `toscalar`, `externaldata`).
const NOT_PER_ROW: &[&str] = &[
    "externaldata",
    "materialize",
    "new_guid",
    "next",
    "prev",
    "rand",
    "row_cumsum",
    "row_number",
    "row_rank_dense",
    "row_rank_min",
    "row_window_session",
    "table",
    "toscalar",
];

/// How `text` relates to the rows each run sees.
pub(super) fn classify(text: &str) -> QueryShape {
    let Some(root) = tree(text) else {
        return Unknown;
    };
    shape_of(&root)
}

/// The tree of `text` when it parses clean and holds a query: the empty text, a text of comments
/// and a text of statements with no query are no query, whatever their tree says, so every
/// function below treats them as it does text that does not parse.
fn tree(text: &str) -> Option<SyntaxNode> {
    let root = opentide_kql::inspect::syntax_tree(text)?;
    root.children()
        .any(|child| child.kind() == K::QUERY)
        .then_some(root)
}

fn shape_of(root: &SyntaxNode) -> QueryShape {
    let bound = let_names(root);
    let scalars = scalar_let_names(root);
    let mut queries = 0_usize;
    let mut parts: Vec<QueryShape> = Vec::new();
    for node in root.descendants() {
        let part = match node.kind() {
            K::QUERY => {
                queries += 1;
                RowWise
            }
            // A control command parses only alone, and the text that holds one has no query; the
            // arm stays so that a grammar that lets one stand beside a query cannot make it
            // row-wise.
            K::CONTROL_COMMAND => Unknown,
            K::LET_STATEMENT => let_shape(&node),
            K::TABULAR_SOURCE if is_scalar_reference(&node, &scalars) => RowWise,
            K::TABULAR_SOURCE => source_shape(&node, &bound),
            K::TABULAR_EXPRESSION => {
                // A query's own expression is read through its source and operators; any other
                // is a query inside an expression (`x in (T | project x)`, `(T | where y)`,
                // the body of a `toscalar` or a `materialize`), but for the name of a constant
                // `let` (`x in (list)`).
                if node
                    .parent()
                    .is_some_and(|p| matches!(p.kind(), K::QUERY | K::LET_STATEMENT))
                    || node
                        .first_child()
                        .is_some_and(|source| is_scalar_reference(&source, &scalars))
                {
                    RowWise
                } else {
                    Aggregating
                }
            }
            // A subquery (of `mv-apply`, `fork`, `facet`, `partition`, ...) and the body of a
            // `toscalar` or a `materialize` run a query of their own: not row-wise. Each is read
            // through its operator or the arm above today; the arm stays so that a grammar that
            // lets one stand somewhere new cannot fall through to `_ => RowWise`.
            K::SUBQUERY | K::TOSCALAR_EXPR | K::MATERIALIZE_EXPRESSION => Aggregating,
            K::FUNCTION_CALL => call_shape(&node, &bound),
            kind if is_operator(&node, kind) => operator_shape(&node),
            _ => RowWise,
        };
        parts.push(part);
    }
    if queries == 0 {
        return Unknown;
    }
    combine(parts)
}

/// Whether `node` is an operator of a pipeline: a child of an expression or a subquery that is
/// not the source.
fn is_operator(node: &SyntaxNode, kind: K) -> bool {
    kind != K::TABULAR_SOURCE
        && node
            .parent()
            .is_some_and(|p| matches!(p.kind(), K::TABULAR_EXPRESSION | K::SUBQUERY))
}

/// The class of the operator `node`, by its keyword.
fn operator_shape(node: &SyntaxNode) -> QueryShape {
    node.first_token()
        .map_or(Unknown, |keyword| OPERATORS.shape(keyword.text()))
}

/// The class of the source of a pipeline.
fn source_shape(node: &SyntaxNode, bound: &[String]) -> QueryShape {
    let Some(primary) = node.first_child() else {
        return Unknown;
    };
    // `let w = ago(1d);` reads as a pipeline that is a call: the `let` says what it binds.
    if primary.kind() == K::FUNCTION_CALL && is_let_value(node) {
        return RowWise;
    }
    match primary.kind() {
        K::TABLE_REF => table_shape(&primary, bound),
        K::QUALIFIED_TABLE => RowWise,
        K::UNION_OPERATOR => combine(primary.children().map(|leg| match leg.kind() {
            K::TABLE_REF => table_shape(&leg, bound),
            K::TABLE_PATTERN | K::QUALIFIED_TABLE => RowWise,
            // An option (`kind=outer`) of the union is a node too, and no leg.
            K::OPERATOR_OPTION => RowWise,
            _ => Aggregating,
        })),
        K::SEARCH_SOURCE => primary
            .first_token()
            .map_or(Unknown, |keyword| OPERATORS.shape(keyword.text())),
        // A `print`, a `datatable`, a `range`, a function, a `materialize`, a scalar, ...
        _ => Aggregating,
    }
}

/// Whether the source `node` is only the name of a `let` that binds a constant, in the list of a
/// set test: the parser reads `(list)` in `x in (list)` as a query of one table.
fn is_scalar_reference(source: &SyntaxNode, scalars: &[String]) -> bool {
    source.kind() == K::TABULAR_SOURCE
        && source.parent().is_some_and(|expression| {
            expression.kind() == K::TABULAR_EXPRESSION
                && expression.children().count() == 1
                && expression
                    .parent()
                    .is_some_and(|list| list.kind() == K::EXPRESSION_LIST)
        })
        && source
            .first_child()
            .filter(|primary| primary.kind() == K::TABLE_REF)
            .and_then(|table| table.first_token())
            .is_some_and(|name| scalars.iter().any(|scalar| scalar == name.text()))
}

/// The names of the `let` statements that bind a constant: a value that is neither a function
/// nor a query nor a lone call (which may return a table).
fn scalar_let_names(root: &SyntaxNode) -> Vec<String> {
    root.descendants()
        .filter(|node| node.kind() == K::LET_STATEMENT)
        .filter(|node| {
            node.first_child().is_some_and(|value| {
                !matches!(value.kind(), K::TABULAR_EXPRESSION | K::FUNCTION_DEFINITION)
            })
        })
        .filter_map(|node| {
            node.children_with_tokens()
                .filter_map(|element| element.into_token())
                .find(|token| token.kind() == K::IDENT)
                .map(|token| token.text().to_owned())
        })
        .collect()
}

/// Whether the source `node` is all of the value of a `let`: `let w = ago(1d);`.
fn is_let_value(source: &SyntaxNode) -> bool {
    source.parent().is_some_and(|expression| {
        expression.kind() == K::TABULAR_EXPRESSION
            && expression.children().count() == 1
            && expression
                .parent()
                .is_some_and(|parent| parent.kind() == K::LET_STATEMENT)
    })
}

/// A table named by the query is rows, unless a `let` binds the name (then it is whatever the
/// `let` says, which this classification does not follow).
fn table_shape(table: &SyntaxNode, bound: &[String]) -> QueryShape {
    let name = table.first_token().map(|t| t.text().to_owned());
    match name {
        Some(name) if bound.contains(&name) => Unknown,
        Some(_) => RowWise,
        None => Unknown,
    }
}

/// A `let` binds a constant (a scalar with no query in it) or it does not.
///
/// The value is the node after the `=`: a function definition and a tabular expression are not
/// constants, except that the parser reads a lone call (`ago(1d)`) as a tabular expression of
/// a source and no operator; what such a `let` binds is told by its uses (a table it names as a
/// source is [`Unknown`] there). A scalar holding a query is found by the walk of its own nodes.
fn let_shape(node: &SyntaxNode) -> QueryShape {
    let Some(value) = node.first_child() else {
        return Unknown;
    };
    match value.kind() {
        K::TABULAR_EXPRESSION => {
            let lone_call = value.children().count() == 1
                && value
                    .first_child()
                    .and_then(|source| source.first_child())
                    .is_some_and(|primary| primary.kind() == K::FUNCTION_CALL);
            if lone_call { RowWise } else { Unknown }
        }
        K::FUNCTION_DEFINITION => Unknown,
        _ => RowWise,
    }
}

/// The class of a call of a function: [`NOT_PER_ROW`] names are not row-wise, and a function
/// the catalog does not have and the query does not define (a stored function, a vendor's) is
/// not told: its body is not in the tree, and it may aggregate or read the clock. A function as
/// the source of a pipeline is read by [`source_shape`].
fn call_shape(node: &SyntaxNode, bound: &[String]) -> QueryShape {
    match function_name(node) {
        Some(name) if NOT_PER_ROW.contains(&name.as_str()) => Aggregating,
        Some(_) if hidden_body(node, bound) => Unknown,
        _ => RowWise,
    }
}

/// Whether `call` is of a function whose body the query does not show: not one of the catalog's
/// (`Catalog::core`), and not one a `let` or a parameter of the query binds.
fn hidden_body(call: &SyntaxNode, bound: &[String]) -> bool {
    static KNOWN: std::sync::OnceLock<std::collections::HashSet<String>> =
        std::sync::OnceLock::new();
    let known = KNOWN.get_or_init(|| {
        opentide_kql::Catalog::core()
            .function_names()
            .into_iter()
            .collect()
    });
    function_name(call).is_some_and(|name| !known.contains(&name) && !bound.contains(&name))
}

fn function_name(call: &SyntaxNode) -> Option<String> {
    call.first_token().map(|t| t.text().to_owned())
}

/// The names the query's `let` statements and function parameters bind.
fn let_names(root: &SyntaxNode) -> Vec<String> {
    root.descendants()
        .filter(|node| matches!(node.kind(), K::LET_STATEMENT | K::PARAMETER))
        .filter_map(|node| {
            node.children_with_tokens()
                .filter_map(|element| element.into_token())
                .find(|token| token.kind() == K::IDENT)
                .map(|token| token.text().to_owned())
        })
        .collect()
}

/// Whether `text` reads the clock: a call of `now()` or `ago()`, or of a function whose body the
/// query does not show (a stored function may read it). Text that does not parse, and text with
/// no query in it (the empty text), might, so it is taken to.
pub(super) fn time_relative(text: &str) -> bool {
    let Some(root) = tree(text) else {
        return true;
    };
    let bound = let_names(&root);
    root.descendants().any(|node| {
        clock_call(&node).is_some()
            || (node.kind() == K::FUNCTION_CALL && hidden_body(&node, &bound))
    })
}

/// The two functions that read the clock.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Clock {
    /// `now()`, or `now(offset)`: the instant, plus the offset.
    Now,
    /// `ago(ago)`: the instant, minus the interval.
    Ago,
}

/// `node` as a call of a function that reads the clock.
fn clock_call(node: &SyntaxNode) -> Option<Clock> {
    if node.kind() != K::FUNCTION_CALL {
        return None;
    }
    match function_name(node)?.as_str() {
        "now" => Some(Clock::Now),
        "ago" => Some(Clock::Ago),
        _ => None,
    }
}

/// `text` with every `now()` and `ago(d)` moved to `now`: `datetime(<now>)` and
/// `datetime(<now>) - d`.
///
/// Text that has no such call is returned as it is. [`NotRebasable::Malformed`] when the text
/// does not parse, has no query, or a call has the wrong number of arguments or a named one,
/// [`NotRebasable::Shadowed`] when a `let` or a parameter is named `now` or `ago` (the name may be
/// a function of the query's own).
pub(super) fn rebase(text: &str, now: Timestamp) -> Result<Rebase, NotRebasable> {
    let root = tree(text).ok_or(NotRebasable::Malformed)?;
    let bound = let_names(&root);
    if root
        .descendants()
        .any(|node| node.kind() == K::FUNCTION_CALL && hidden_body(&node, &bound))
    {
        // A stored function may read the clock where the text cannot show it.
        return Err(NotRebasable::Unsupported);
    }
    if !root.descendants().any(|node| clock_call(&node).is_some()) {
        return Ok(Rebase::Rewritten {
            text: text.to_owned(),
            substitutions: 0,
        });
    }
    if let_names(&root)
        .iter()
        .any(|name| name == "now" || name == "ago")
    {
        return Err(NotRebasable::Shadowed);
    }
    let instant = datetime_literal(now);
    let mut out = String::with_capacity(text.len() + 32);
    let mut substitutions = 0;
    render(&root, &instant, &mut out, &mut substitutions)?;
    Ok(Rebase::Rewritten {
        text: out,
        substitutions,
    })
}

/// The KQL literal of `now`: `datetime(2026-12-04T01:00:00Z)`, to the millisecond (a finer
/// fraction is dropped: the clock a run reads is not finer).
fn datetime_literal(now: Timestamp) -> String {
    let millis = now.as_millisecond();
    let at = Timestamp::from_millisecond(millis).unwrap_or(now);
    format!("datetime({at})")
}

/// Writes `node`'s text to `out`, with each clock call below it rewritten.
fn render(
    node: &SyntaxNode,
    instant: &str,
    out: &mut String,
    count: &mut usize,
) -> Result<(), NotRebasable> {
    for element in node.children_with_tokens() {
        if let Some(token) = element.as_token() {
            out.push_str(token.text());
        } else if let Some(child) = element.as_node() {
            match clock_call(child) {
                Some(clock) => rewrite(child, clock, instant, out, count)?,
                None => render(child, instant, out, count)?,
            }
        }
    }
    Ok(())
}

/// Writes the rewrite of the clock call `call` to `out`.
fn rewrite(
    call: &SyntaxNode,
    clock: Clock,
    instant: &str,
    out: &mut String,
    count: &mut usize,
) -> Result<(), NotRebasable> {
    *count += 1;
    let mut arguments = call.children();
    let argument = arguments.next();
    if arguments.next().is_some()
        || argument
            .as_ref()
            .is_some_and(|a| a.kind() == K::NAMED_ARGUMENT)
    {
        return Err(NotRebasable::Malformed);
    }
    // A bare `datetime(...)` is one operand wherever it stands.
    let wrap = argument.is_some() && !stands_alone(call);
    if wrap {
        out.push('(');
    }
    out.push_str(instant);
    match (clock, argument) {
        (Clock::Now, None) => {}
        (Clock::Now | Clock::Ago, Some(argument)) => {
            out.push_str(if clock == Clock::Now { " + " } else { " - " });
            // A clock call is rewritten to arithmetic, so it is no single operand here.
            let bare = match argument.kind() {
                K::LITERAL | K::NAME_REF | K::PAREN_EXPR => true,
                K::FUNCTION_CALL => clock_call(&argument).is_none(),
                _ => false,
            };
            if !bare {
                out.push('(');
            }
            render_argument(&argument, instant, out, count)?;
            if !bare {
                out.push(')');
            }
        }
        (Clock::Ago, None) => return Err(NotRebasable::Malformed),
    }
    if wrap {
        out.push(')');
    }
    Ok(())
}

/// Writes `argument` (which may itself hold a clock call: `ago(totimespan(now() - x))`).
fn render_argument(
    argument: &SyntaxNode,
    instant: &str,
    out: &mut String,
    count: &mut usize,
) -> Result<(), NotRebasable> {
    match clock_call(argument) {
        Some(clock) => rewrite(argument, clock, instant, out, count),
        None => render(argument, instant, out, count),
    }
}

/// Whether a `now` or `ago` call needs no parentheses around its rewrite: its parent binds
/// looser than `+` and `-`, or encloses it.
fn stands_alone(call: &SyntaxNode) -> bool {
    call.parent().is_some_and(|parent| {
        matches!(
            parent.kind(),
            K::FUNCTION_CALL
                | K::COMPARISON_EXPR
                | K::ASSIGNMENT
                | K::NAMED_ARGUMENT
                | K::LET_STATEMENT
                | K::WHERE_OPERATOR
                | K::FILTER_OPERATOR
                | K::PAREN_EXPR
                | K::RANGE
                | K::TABULAR_SOURCE
        )
    })
}

/// The tables `text` reads, and a query that counts their events.
///
/// The source only, never the detection logic: the spec counts "the table, index, data view,
/// repository or stream, before the detection logic", and a count with the rule's own `where` would
/// report a rule that is correctly quiet as `no_data`. The tables are those of
/// `opentide_kql::shape::Shape.tables`, in order and once each: the first table of the pipeline and
/// the ones a `join`, `lookup`, `union` or `toscalar` reads. A name a `let` binds is not one (the
/// table it reads is). One query counts them all, so that its result is their sum: `['T'] | count`,
/// or `union ['A'], ['B'] | count`. Names are always bracket-quoted, which is valid for any table
/// and for one named like a keyword.
///
/// `None` when the query reads no table (`print`, `datatable`); when a name holds a wildcard (`*`,
/// `Sign*`, as in `search *` or `union Sign*`), which a quoted name would read as a table literally so
/// called and count as empty (including a wildcard leg that the shape does not list); when it also
/// reads a table of another database, a stored function, `table(...)`, `external_table(...)`,
/// `materialized_view(...)`, a `let` function (or an alias of one) called with an argument (which
/// may be a table), an `as` alias in any case, a piped `find`, or a subquery of `partition` or
/// `mv-apply`, whose sources a count of the listed ones would miss; when a name cannot be written back (a quote, a backslash or a newline
/// in it); and when the text does not parse.
pub(super) fn source_filter(text: &str) -> Option<SourceFilter> {
    let root = tree(text)?;
    if reads_unlisted_source(&root) {
        return None;
    }
    let shape = opentide_kql::shape::shape(text)?;
    let mut names: Vec<&str> = Vec::new();
    for (name, _) in &shape.tables {
        if !names.contains(&name.as_str()) {
            names.push(name);
        }
    }
    let quoted: Vec<String> = names
        .iter()
        .map(|name| table_name(name))
        .collect::<Option<_>>()?;
    if quoted.is_empty() {
        return None;
    }
    let tables = if let [only] = quoted.as_slice() {
        only.clone()
    } else {
        format!("union {}", quoted.join(", "))
    };
    Some(SourceFilter::new(names, format!("{tables}\n| count")))
}

/// Whether the query reads a source that `Shape.tables` does not list, so that a count of the listed
/// ones would be narrower than the query: a wildcard leg of a `union` or a `search` (`Sign*`), a
/// table of another database or cluster (`database("d").T`), a stored function, and `table("T")`.
fn reads_unlisted_source(root: &SyntaxNode) -> bool {
    let bound = let_names(root);
    root.descendants().any(|node| match node.kind() {
        K::TABLE_PATTERN | K::QUALIFIED_TABLE => true,
        // `T | as t1 | union t1`: the shape lists `t1` as a table, and it is a name the query binds.
        // `T | find in (U) where ...`: the tables `find` reads are not in the shape.
        K::AS_OPERATOR | K::FIND_OPERATOR => true,
        // An operator the parser does not know, in any case (`AS t1`), or the source of a subquery of
        // `partition by ... ( U | ... )` and `mv-apply ... on ( U | ... )`, which reads as one: its
        // tables are not in the shape.
        K::UNKNOWN_OPERATOR => true,
        K::FUNCTION_CALL => {
            hidden_body(&node, &bound)
                || function_name(&node).is_some_and(|name| {
                    SOURCE_FUNCTIONS
                        .iter()
                        .any(|source| source.eq_ignore_ascii_case(&name))
                        // `let f = (t:(a:int)) { t | where a == 1 }; f(U)`, or `let g = f; g(U)`: an
                        // argument of a call of a name the query binds may be a table, which the
                        // shape does not list.
                        || (node.children().next().is_some() && bound.contains(&name))
                })
        }
        _ => false,
    })
}

/// The functions that read a table the shape does not list: by name, from another source, or from a
/// stored definition.
const SOURCE_FUNCTIONS: &[&str] = &[
    "cluster",
    "database",
    "external_table",
    "externaldata",
    "materialized_view",
    "table",
];

/// `name` as a query writes a table: in brackets and quotes, which is valid for any name. `None`
/// for a name that is a wildcard, or that cannot be written back.
fn table_name(name: &str) -> Option<String> {
    if name.is_empty() || name.contains(['*', '?', '\'', '\\', '\n', '\r']) {
        None
    } else {
        Some(format!("['{name}']"))
    }
}

#[cfg(test)]
mod tests;

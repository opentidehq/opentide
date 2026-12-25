//! A tabular expression: a source and the operators after its pipes.
//! `kql.ungram` has each operator's shape.

use super::reserved::{self, Place};
use super::{P, expr, statement};
#[cfg(verus_keep_ghost)]
use super::{bad, reads, ready, within};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::syntax::SyntaxKind as K;
use opentide_parse::CompletedMarker;
#[cfg(verus_keep_ghost)]
use opentide_parse::group_follows;
use vstd::prelude::*;

/// What a comma-separated list holds: a value, and not a function pointer, so
/// that the proof knows which rule each item reads.
#[derive(Clone, Copy)]
enum Item {
    /// `name = value` or an expression.
    AssignmentOrExpr,
    /// `name = value`.
    Assignment,
    /// The name an assignment gives.
    DeclaredName,
    /// An expression.
    Expr,
    /// A column of `distinct`, or `*`.
    Distinct,
    /// A column or a pattern of columns.
    ColumnRef,
    /// A column and its order.
    Reorder,
    /// `new = old`.
    Rename,
    /// A sort key.
    Sort,
    /// A level of `top-nested`.
    TopNested,
    /// A table of `union`.
    UnionLeg,
    /// What `mv-expand` expands.
    MvExpand,
    /// What `mv-apply` expands.
    MvApply,
    /// An aggregate of `make-series`.
    SeriesAggregate,
    /// A column of `facet`.
    Ident,
    /// A parameter, or a column `scan` declares.
    Parameter,
    /// A table of a search's `in` list.
    SearchTable,
    /// A column of `find ... project`.
    FindColumn,
    /// A table of nodes and its key.
    NodeTable,
    /// A table `graph-to-table` makes.
    GraphToTable,
    /// A value of `datatable`.
    DatatableValue,
}

/// One item of a list.
fn item(p: &mut P<'_>, item: Item) {
    match item {
        Item::AssignmentOrExpr => assignment_or_expr(p),
        Item::Assignment => assignment(p),
        Item::DeclaredName => declared_name(p),
        Item::Expr => {
            expr::expr(p);
        }
        Item::Distinct => distinct_item(p),
        Item::ColumnRef => column_ref(p),
        Item::Reorder => reorder_item(p),
        Item::Rename => rename_item(p),
        Item::Sort => sort_item(p),
        Item::TopNested => top_nested_clause(p),
        Item::UnionLeg => union_leg(p),
        Item::MvExpand => mv_expand_item(p),
        Item::MvApply => mv_apply_item(p),
        Item::SeriesAggregate => series_aggregate(p),
        Item::Ident => ident(p),
        Item::Parameter => statement::parameter(p),
        Item::SearchTable => search_table(p),
        Item::FindColumn => find_column(p),
        Item::NodeTable => make_graph_node_table(p),
        Item::GraphToTable => graph_to_table_item(p),
        Item::DatatableValue => expr::literal(p, "a value of `datatable`"),
    }
}

/// `item, item, ...`
fn list(p: &mut P<'_>, of: Item) {
    loop {
        item(p, of);
        if !p.eat(K::COMMA) {
            break;
        }
    }
}

/// `item, item,` up to `close`, a trailing comma allowed.
fn list_until(p: &mut P<'_>, close: K, of: Item) {
    loop {
        item(p, of);
        if !p.eat(K::COMMA) || p.at(close) {
            break;
        }
    }
}

/// `source | operator | operator`
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::table(old(p)@.toks, old(p)@.pos)),
)]
pub(super) fn tabular_expression(p: &mut P<'_>) {
    let m = p.start();
    if p.enter() {
        let s = p.start();
        source(p);
        p.done(s, K::TABULAR_SOURCE);
        stages(p);
        p.exit();
    }
    p.done(m, K::TABULAR_EXPRESSION);
}

/// `| operator | operator`, or nothing.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::stages(old(p)@.toks, old(p)@.pos), Some(final(p)@.pos)),
)]
pub(super) fn stages(p: &mut P<'_>) {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, g::stages(old(p)@.toks, old(p)@.pos), g::stages(p@.toks, p@.pos)),
        ensures
            ready(*p),
            within(p@, old(p)@, g::stages(old(p)@.toks, old(p)@.pos), Some(p@.pos)),
        decreases p@.left(),
    ))]
    loop {
        if !p.at(K::PIPE) {
            break;
        }
        p.bump();
        operator(p);
    }
}

#[verus_verify]
const MATERIALIZE_OUTSIDE_LET: &str = "`materialize(...)` must be the whole value of a `let`: name it first, as in `let x = materialize(T);`, then use `x`";

/// `materialize(...)`, the whole value of a `let`: the one place Kusto takes it
/// in (#5370). An operator after it, or `materialize` as any other table, is an
/// error, and still read, so that nothing after it is noise.
#[verus_spec(
    requires
        ready(*old(p)),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::MATERIALIZE_KW),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos + 1, K::L_PAREN),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::materialized(old(p)@.toks, old(p)@.pos)),
)]
pub(super) fn materialized(p: &mut P<'_>) {
    let m = p.start();
    let s = p.start();
    materialize_call(p);
    p.done(s, K::TABULAR_SOURCE);
    if matches!(p.current(), K::PIPE) {
        p.error(MATERIALIZE_OUTSIDE_LET);
        stages(p);
    }
    p.done(m, K::TABULAR_EXPRESSION);
}

/// `materialize ( table )`, from its keyword.
#[verus_spec(
    requires
        ready(*old(p)),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::MATERIALIZE_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, if g::on(old(p)@.toks, old(p)@.pos + 1, K::L_PAREN) {
            g::then(old(p)@.toks, g::table(old(p)@.toks, old(p)@.pos + 2), K::R_PAREN)
        } else {
            None
        }),
)]
fn materialize_call(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    p.expect(K::L_PAREN);
    tabular_expression(p);
    p.expect(K::R_PAREN);
    p.done(m, K::MATERIALIZE_EXPRESSION);
}

/// A scalar expression already parsed, as the source of the pipeline that
/// follows it: `a and b | project c` (the current token is the `|`).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::stages(old(p)@.toks, old(p)@.pos), Some(final(p)@.pos)),
)]
pub(super) fn pipe_scalar(p: &mut P<'_>, value: CompletedMarker) {
    let scalar = p.precede(value);
    let scalar = p.done(scalar, K::SCALAR_SOURCE);
    let source = p.precede(scalar);
    let source = p.done(source, K::TABULAR_SOURCE);
    let m = p.precede(source);
    if p.enter() {
        stages(p);
        p.exit();
    }
    p.done(m, K::TABULAR_EXPRESSION);
}

/// The operators after `mv-apply ... on (`, and in `fork`, `facet` and
/// `partition`: no source table.
fn subquery(p: &mut P<'_>) {
    let m = p.start();
    if p.enter() {
        operator(p);
        while p.at(K::PIPE) {
            p.bump();
            operator(p);
        }
        p.exit();
    }
    p.done(m, K::SUBQUERY);
}

/// `( subquery )`
fn paren_subquery(p: &mut P<'_>) {
    p.expect(K::L_PAREN);
    subquery(p);
    p.expect(K::R_PAREN);
}

/// A table, a call, a parenthesised pipeline, or a source operator.
/// Also what a `join` or `lookup` reads on its right.
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::source(old(p)@.toks, old(p)@.pos)),
)]
fn source(p: &mut P<'_>) {
    if at_scalar_source(p) {
        let m = p.start();
        expr::expr(p);
        p.done(m, K::SCALAR_SOURCE);
        return;
    }
    let next = p.nth(1);
    match p.current() {
        K::L_PAREN => paren_tabular(p),
        K::PRINT_KW => print_operator(p),
        K::UNION_KW => union_operator(p),
        K::DATATABLE_KW => datatable(p),
        K::EXTERNALDATA_KW | K::EXTERNAL_DATA_KW => externaldata(p),
        // `range` alone is a table to Kusto: `range | take 1`.
        K::RANGE_KW
            if !matches!(
                next,
                K::L_PAREN | K::PIPE | K::SEMICOLON | K::R_PAREN | K::R_BRACE | K::EOF
            ) && (next != K::ON_KW || p.nth(2) == K::FROM_KW) =>
        {
            range_operator(p);
        }
        K::MATERIALIZE_KW => {
            p.error(MATERIALIZE_OUTSIDE_LET);
            materialize_call(p);
        }
        K::SEARCH_KW | K::FIND_KW => search_source(p),
        _ if p.call_at(0) => call_or_qualified_table(p, false),
        _ => table_name(p, next != K::ON_KW),
    }
}

/// Whether the source is an expression (`2 * 3`, `-1`, `"x"`, `T + 1`,
/// `T.a`, `f(1) + 1`): Kusto reads any expression as a query. A literal or a
/// sign starts one; a name, a call or a group is one only when an operator, a
/// `.` or a test follows it (`T`, `f(1)`, `(T)` and `database("d").T` stay
/// tables), and a
/// source keyword (`search *`, `find in (T)`, `print`) never is.
fn at_scalar_source(p: &P<'_>) -> bool {
    match p.current() {
        K::STRING
        | K::NUMBER
        | K::TIMESPAN
        | K::TYPED_LITERAL
        | K::BOOLEAN
        | K::NULL_KW
        | K::MINUS
        | K::PLUS => true,
        K::DYNAMIC_KW | K::TOSCALAR_KW => p.nth(1) == K::L_PAREN,
        K::PRINT_KW
        | K::UNION_KW
        | K::DATATABLE_KW
        | K::EXTERNALDATA_KW
        | K::EXTERNAL_DATA_KW
        | K::RANGE_KW
        | K::MATERIALIZE_KW
        | K::SEARCH_KW
        | K::FIND_KW => false,
        _ if p.any_name_at(0) => {
            let after = if p.nth(1) == K::L_PAREN {
                p.after_group(1)
            } else {
                1
            };
            // `T.a`; after a call, a `.` is a scope's table
            // (`database("d").T`), or an error (`DATABASE("d").T`).
            p.value_goes_on(after) && (after == 1 || p.nth(after) != K::DOT)
        }
        // `(a) + 1`, though `(a)` alone is a table.
        K::L_PAREN => p.value_goes_on(p.after_group(0)),
        _ => false,
    }
}

/// The functions that name another scope's table: `cluster("c")`,
/// `database("d")`, `workspace("w")`, `app("a")`, and those of Azure Monitor
/// for a table of Resource Graph (`arg("")`) and of Data Explorer
/// (`adx("https://…/d")`), spelt in lower case.
pub(super) const SCOPES: [&str; 6] = ["cluster", "database", "workspace", "app", "arg", "adx"];

/// The index of the token after the table in another scope that starts here
/// (`database("d").T`, `cluster("c").database("d").f(1)`), if one does.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r matches Some(n) ==> p@.pos + n <= p@.toks.len(),
        p@.cut() || match r {
            Some(n) => g::after_qualified(p@.toks, p@.pos) == Some(p@.pos + n),
            None => g::after_qualified(p@.toks, p@.pos) is None,
        },
)]
pub(super) fn after_qualified_table(p: &P<'_>) -> Option<usize> {
    proof! { p.0.lemma_length(); }
    if !at_scope(p, 0) {
        return None;
    }
    let mut n = p.after_group(1);
    if !matches!(p.nth(n), K::DOT) {
        return None;
    }
    // `cluster(...)` names the cluster a `database(...)` is in.
    if is_cluster(p.nth_text(0)) {
        if !at_scope(p, n + 1) {
            return None;
        }
        n = p.after_group(n + 2);
        if !matches!(p.nth(n), K::DOT) {
            return None;
        }
    }
    // `.['T']`: the name is three tokens after a dot.
    let mut left: usize = if matches!(p.nth(n + 1), K::L_BRACKET) {
        4
    } else {
        2
    };
    proof_decl! { let ghost end = g::within_text(p@.toks, p@.pos + n + left); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.pos + n <= p@.toks.len() <= usize::MAX,
            p@.cut() || g::within_text(p@.toks, p@.pos + n + left) == end,
        ensures
            p@.cut() || p@.pos + n == end,
        decreases left,
    ))]
    loop {
        if left == 0 || matches!(p.nth(n), K::EOF) {
            break;
        }
        n += 1;
        left -= 1;
    }
    Some(if matches!(p.nth(n), K::L_PAREN) {
        p.after_group(n)
    } else {
        n
    })
}

/// Whether a scope is called at the token `n` ahead: `database("d")`.
#[verus_spec(r =>
    requires
        ready(*p),
        p@.pos + n <= p@.toks.len(),
    ensures
        r ==> p@.pos + n + 1 < p@.toks.len(),
        p@.cut() || r == g::scope(p@.toks, p@.pos + n),
)]
fn at_scope(p: &P<'_>, n: usize) -> bool {
    proof! { p.0.lemma_length(); }
    p.any_name_at(n) && matches!(p.nth(n + 1), K::L_PAREN) && is_scope(p.nth_text(n))
}

/// Whether `name`, bracketed or not, is one of [`SCOPES`]. Trusted: the grammar
/// takes the list as it is.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::scope_name(name@))]
pub(super) fn is_scope(name: &str) -> bool {
    SCOPES.contains(&crate::schema::unquote_name(name))
}

/// Whether `name`, bracketed or not, is `cluster`. Trusted, as [`is_scope`].
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::cluster_name(name@))]
pub(super) fn is_cluster(name: &str) -> bool {
    crate::schema::unquote_name(name) == "cluster"
}

/// A table by name, quoted (`['My Table']`) or not, or "expected a name".
/// `starts` when it starts a query, and is no operand (`union T`, `join T`).
fn table_name(p: &mut P<'_>, starts: bool) {
    let m = p.start();
    // `.['My Table']` after a scope: the lexer reads a `[` after a dot as an
    // index, so the quoted name comes as its three tokens.
    if !(p.eat(K::QUOTED_IDENT) || p.at(K::L_BRACKET) && p.eat_open_name()) {
        // Kusto starts a query at these two operators: no table is meant.
        if !starts || !matches!(p.nth_text(0), "project" | "__executeAndCache") {
            p.refuse_reserved(Place::Read);
        }
        p.expect_name();
    }
    p.done(m, K::TABLE_REF);
}

/// A call (`f(x)`), or a table in another scope: a scope call, then a
/// dot and the table's name (`database("d").SecurityEvent`,
/// `workspace("w").['T']`, `app("a").requests`), with `cluster("c")`
/// before a `database(...)` (`cluster("c").database("d").T`). A pattern
/// (`database("d").Sec*`) only where a union takes one (`patterns`). Kusto's
/// scope functions are spelled in lower case; a scope call with no dot after
/// it stays a call, and one with a dot but no table after it is an error.
fn call_or_qualified_table(p: &mut P<'_>, patterns: bool) {
    let scope = |p: &P<'_>| {
        if !p.call_at(0) {
            return None;
        }
        let name = crate::schema::unquote_name(p.nth_text(0));
        SCOPES.into_iter().find(|scope| name == *scope)
    };
    let Some(first) = scope(p) else {
        let typeof_ = p.current() == K::TYPEOF_KW;
        table_call(p, typeof_);
        return;
    };
    let call = expr::function_call(p);
    if !p.at(K::DOT) {
        return;
    }
    let m = p.precede(call);
    p.bump();
    // `cluster(...)` names the cluster a `database(...)` is in.
    if first == "cluster" {
        reread_called(p);
        if scope(p) == Some("database") {
            expr::function_call(p);
        } else {
            p.expected("`database(...)` after `cluster(...)`");
        }
        if !p.eat(K::DOT) {
            p.expected("`.` and a table name");
            p.done(m, K::QUALIFIED_TABLE);
            return;
        }
    }
    reread_called(p);
    if p.call_at(0) {
        // `database("d").f(1)`: a function stored there.
        p.refuse_reserved(Place::Called);
        expr::function_call(p);
    } else if !(patterns && table_run(p, Some(K::TABLE_REF))) {
        table_name(p, false);
    }
    p.done(m, K::QUALIFIED_TABLE);
}

/// One operator after a pipe.
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::stage(old(p)@.toks, old(p)@.pos)),
)]
fn operator(p: &mut P<'_>) {
    // These two are nodes of their own, not wrapped.
    if p.current() == K::UNION_KW {
        return union_operator(p);
    }
    if p.current() == K::RANGE_KW {
        return range_operator(p);
    }
    let m = p.start();
    let kind = match p.current() {
        K::WHERE_KW => predicate(p, K::WHERE_OPERATOR),
        K::FILTER_KW => predicate(p, K::FILTER_OPERATOR),
        K::PROJECT_KW => {
            p.bump();
            list(p, Item::AssignmentOrExpr);
            K::PROJECT_OPERATOR
        }
        K::PROJECT_AWAY_KW | K::PROJECT_KEEP_KW => project_away_keep(p),
        K::PROJECT_REORDER_KW => {
            p.bump();
            list(p, Item::Reorder);
            K::PROJECT_REORDER_OPERATOR
        }
        K::PROJECT_RENAME_KW => {
            p.bump();
            list(p, Item::Rename);
            K::PROJECT_RENAME_OPERATOR
        }
        K::EXTEND_KW => {
            p.bump();
            list(p, Item::AssignmentOrExpr);
            K::EXTEND_OPERATOR
        }
        K::SUMMARIZE_KW => summarize(p),
        K::JOIN_KW | K::LOOKUP_KW => join(p),
        K::PARSE_KW | K::PARSE_WHERE_KW => parse_operator(p),
        // `parse-kv Message as (Level: string, Host: string)
        // with (pair_delimiter = " ", kv_delimiter = "=")`
        // (https://learn.microsoft.com/kusto/query/parse-kv-operator).
        K::PARSE_KV_KW => parse_kv(p),
        K::TAKE_KW | K::LIMIT_KW => take_limit(p),
        K::TOP_KW => top_operator(p),
        K::COUNT_KW => count_operator(p),
        K::SORT_KW | K::ORDER_KW => sort_operator(p),
        K::MV_EXPAND_KW | K::MVEXPAND_KW => mv_expand(p),
        K::MV_APPLY_KW => mv_apply(p),
        K::MAKE_SERIES_KW => make_series(p),
        K::EVALUATE_KW => evaluate_operator(p),
        K::DISTINCT_KW => distinct_operator(p),
        K::RENDER_KW => render_operator(p),
        K::SERIALIZE_KW => serialize_operator(p),
        K::AS_KW => as_operator(p),
        K::TOP_HITTERS_KW => top_hitters_operator(p),
        K::REDUCE_KW => reduce(p),
        K::TOP_NESTED_KW => {
            list(p, Item::TopNested);
            K::TOP_NESTED_OPERATOR
        }
        K::SAMPLE_DISTINCT_KW => sample_distinct_operator(p),
        K::FORK_KW => fork_operator(p),
        K::FACET_KW => facet(p),
        K::PARTITION_KW => partition(p),
        K::SCAN_KW => scan(p),
        K::SEARCH_KW => search_operator(p),
        K::MAKE_GRAPH_KW => make_graph(p),
        K::GRAPH_MATCH_KW => graph_match(p, K::GRAPH_MATCH_OPERATOR, &["cycles"]),
        K::GRAPH_SHORTEST_PATHS_KW => {
            graph_match(p, K::GRAPH_SHORTEST_PATHS_OPERATOR, &["output", "cycles"])
        }
        K::GRAPH_TO_TABLE_KW => graph_to_table(p),
        K::GRAPH_MARK_COMPONENTS_KW => graph_mark_components(p),
        K::FIND_KW => {
            find_rest(p);
            K::FIND_OPERATOR
        }
        K::INVOKE_KW | K::GETSCHEMA_KW | K::SAMPLE_KW | K::EXTERNALDATA_KW | K::CONSUME_KW => {
            keyword_operator(p)
        }
        _ => unknown_operator(p),
    };
    p.done(m, kind);
}

/// The options of `parse-kv`, which knows no other.
const PARSE_KV_OPTIONS: &[&str] = &[
    "pair_delimiter",
    "kv_delimiter",
    "quote",
    "escape",
    "greedy",
    "regex",
];

/// `parse-kv`: the expression, the typed columns and the options.
fn parse_kv(p: &mut P<'_>) -> K {
    p.bump();
    expr::expr(p);
    if p.expect(K::AS_KW) {
        typed_columns(p);
    }
    with_options(p, PARSE_KV_OPTIONS);
    K::PARSE_KV_OPERATOR
}

/// `count`, or `count as Total`: the name a bare word.
fn count_operator(p: &mut P<'_>) -> K {
    p.bump();
    if p.eat(K::AS_KW) {
        if p.current() == K::IDENT {
            p.refuse_reserved(Place::Called);
            p.bump();
        } else {
            p.expected("a name");
        }
    }
    K::COUNT_OPERATOR
}

/// `top n by x`.
fn top_operator(p: &mut P<'_>) -> K {
    p.bump();
    hint_options(p);
    // `top by x`: the count is missing, not a column named `by`.
    if p.at(K::BY_KW) {
        p.expected("an expression");
    } else {
        expr::expr(p);
    }
    // Kusto requires the `by`: `top 10` alone is an error.
    // It takes one sort key: `top 1 by a, b` is an error too.
    if p.expect(K::BY_KW) {
        sort_item(p);
    }
    K::TOP_OPERATOR
}

/// `evaluate` and its plugin call.
fn evaluate_operator(p: &mut P<'_>) -> K {
    p.bump();
    hint_options(p);
    if p.call_at(0) {
        p.refuse_reserved(Place::Called);
        expr::function_call(p);
    } else {
        p.expected("a plugin call");
    }
    if p.eat(K::COLON) {
        evaluate_schema(p);
    }
    K::EVALUATE_OPERATOR
}

/// The columns a plugin returns: `(Name: string, Port: int)`, after a `*` for
/// those it is given. Kusto takes `()`, and `(* a: int)` with no comma.
fn evaluate_schema(p: &mut P<'_>) {
    let m = p.start();
    p.expect(K::L_PAREN);
    let columns = !p.eat(K::STAR) || p.eat(K::COMMA) || p.current() != K::R_PAREN;
    if columns && p.current() != K::R_PAREN {
        column_types(p);
    }
    p.expect(K::R_PAREN);
    p.done(m, K::EVALUATE_SCHEMA);
}

/// `distinct` and its columns, `*` among them.
fn distinct_operator(p: &mut P<'_>) -> K {
    p.bump();
    hint_options(p);
    list(p, Item::Distinct);
    K::DISTINCT_OPERATOR
}

/// A column, or `*` for all of them.
fn distinct_item(p: &mut P<'_>) {
    if p.at(K::STAR) {
        let star = p.start();
        p.bump();
        p.done(star, K::STAR_ARG);
    } else {
        assignment_or_expr(p);
    }
}

/// A call where a table or a list may stand, its name no keyword.
fn table_call(p: &mut P<'_>, typeof_: bool) {
    let word = p.nth_text(0);
    if p.current() == K::BOOLEAN || reserved::in_table_calls(word) {
        let message = reserved::called_message(word);
        p.error(&message);
    }
    expr::call(p, typeof_);
}

/// Asks for `['f'](` after a dot to be read again as a name: before a `(` it
/// is no index.
fn reread_called(p: &mut P<'_>) {
    if p.nth(3) == K::L_PAREN && p.at_open_name() {
        p.reread_name();
    }
}

/// `render` and its legacy properties.
fn render_operator(p: &mut P<'_>) -> K {
    p.bump();
    // `3Dchart` is Kusto's one chart type that starts with a digit (#3440):
    // it rejects `3dchart` as it does any other name of the kind.
    let chart = p.nth_text(0);
    if chart.starts_with(|c: char| c.is_ascii_digit()) && chart != "3Dchart" {
        p.expected("a name");
        if p.name_at(0) {
            p.bump_as(K::IDENT);
        }
    } else {
        p.expect_name();
    }
    // The legacy properties before `with`: `render barchart kind=stacked`.
    // Kusto reads `kind` and `accumulate` as an option value,
    // `title` as a primary expression with no operator after it.
    loop {
        if at_named_option(p, &["kind", "accumulate"]) {
            option_after_name(p, K::OPERATOR_OPTION);
        } else if at_named_option(p, &["title"]) {
            let property = p.start();
            p.bump_as(K::IDENT);
            p.bump();
            expr::postfix(p);
            p.done(property, K::NAMED_ARGUMENT);
        } else {
            break;
        }
    }
    if p.at(K::WITH_KW) {
        render_with(p);
    }
    K::RENDER_OPERATOR
}

/// `as` and its hint and name.
fn as_operator(p: &mut P<'_>) -> K {
    p.bump();
    // `hint.materialized` is the one hint `as` takes.
    while p.at(K::HINT_NAME) && p.nth_text(0) == "hint.materialized" && p.nth(1) == K::EQ {
        option_after_name(p, K::HINT_OPTION);
    }
    p.expect_name_at(Place::Listed);
    K::AS_OPERATOR
}

/// `top-hitters n of x by y`.
fn top_hitters_operator(p: &mut P<'_>) -> K {
    p.bump();
    expr::expr(p);
    p.expect(K::OF_KW);
    expr::expr(p);
    if p.at(K::BY_KW) {
        let by = p.start();
        p.bump();
        expr::expr(p);
        p.done(by, K::TOP_HITTERS_BY);
    }
    K::TOP_HITTERS_OPERATOR
}

/// `sample-distinct n of x`.
fn sample_distinct_operator(p: &mut P<'_>) -> K {
    p.bump();
    hint_options(p);
    expr::expr(p);
    p.expect(K::OF_KW);
    expr::expr(p);
    K::SAMPLE_DISTINCT_OPERATOR
}

/// `fork` and its branches.
fn fork_operator(p: &mut P<'_>) -> K {
    p.bump();
    fork_branch(p);
    while p.at(K::L_PAREN) || (p.nth(1) == K::EQ && p.any_name_at(0)) {
        fork_branch(p);
    }
    K::FORK_OPERATOR
}

/// An operator keyword the grammar does not know: a name and an optional expression.
fn unknown_operator(p: &mut P<'_>) -> K {
    let print = p.current() == K::PRINT_KW;
    if p.name_at(0) {
        p.bump_as(K::IDENT);
    } else {
        p.expected("an operator");
    }
    // `T | print` prints nothing: an error.
    if print || expr::at_expr_start(p) {
        expr::expr(p);
    }
    K::UNKNOWN_OPERATOR
}

/// `project-away` and `project-keep`.
fn project_away_keep(p: &mut P<'_>) -> K {
    let kind = if p.current() == K::PROJECT_AWAY_KW {
        K::PROJECT_AWAY_OPERATOR
    } else {
        K::PROJECT_KEEP_OPERATOR
    };
    p.bump();
    list(p, Item::ColumnRef);
    kind
}

/// `take n` and `limit n`.
fn take_limit(p: &mut P<'_>) -> K {
    let kind = if p.current() == K::TAKE_KW {
        K::TAKE_OPERATOR
    } else {
        K::LIMIT_OPERATOR
    };
    p.bump();
    hint_options(p);
    // `take -1`, `take 1 + 1`, `take toint(n)`: the count is an
    // expression to Kusto.
    expr::expr(p);
    kind
}

/// The option names Kusto reads after `serialize`: those of every operator.
#[rustfmt::skip]
const SERIALIZE_OPTIONS: &[&str] = &[
    "__crossCluster", "__crossDB", "__id", "__isFuzzy", "__noWithSource", "__packedColumn",
    "__sourceColumnIndex", "bagexpansion", "cycles", "decodeblocks", "expandoutput",
    "force_remote", "isfuzzy", "kind", "with_itemindex", "with_match_id", "with_source",
    "with_step_name", "withsource",
];

/// `serialize` and its optional columns.
fn serialize_operator(p: &mut P<'_>) -> K {
    p.bump();
    // Kusto reads any operator's option before the columns: `kind = 1` here
    // names no column.
    while at_named_option(p, SERIALIZE_OPTIONS) {
        option_after_name(p, K::OPERATOR_OPTION);
    }
    if expr::at_expr_start(p) {
        list(p, Item::AssignmentOrExpr);
    }
    K::SERIALIZE_OPERATOR
}

/// `search` as an operator.
fn search_operator(p: &mut P<'_>) -> K {
    // `T | search kind=case_sensitive in (U) "x"`: a source's grammar.
    p.bump();
    search_options(p);
    search_body(p, Find::No);
    K::SEARCH_OPERATOR
}

/// `graph-mark-components` and its options.
fn graph_mark_components(p: &mut P<'_>) -> K {
    p.bump();
    while at_named_option(p, &["kind", "with_component_id"]) {
        option_after_name(p, K::OPERATOR_OPTION);
    }
    K::GRAPH_MARK_COMPONENTS_OPERATOR
}

/// `invoke f()`, `getschema`, `sample 5`, `consume`.
fn keyword_operator(p: &mut P<'_>) -> K {
    match p.current() {
        K::INVOKE_KW => {
            p.bump();
            invoked(p);
        }
        K::GETSCHEMA_KW => {
            p.bump();
            // `getschema kind=csl`: its one option.
            if at_named_option(p, &["kind"]) {
                option_after_name(p, K::OPERATOR_OPTION);
            }
        }
        K::SAMPLE_KW => {
            p.bump();
            hint_options(p);
            expr::expr(p);
        }
        K::CONSUME_KW => {
            p.bump();
            loop {
                if at_named_option(p, &["decodeblocks"]) {
                    option_after_name(p, K::OPERATOR_OPTION);
                } else if at_known_hint(p) {
                    option_after_name(p, K::HINT_OPTION);
                } else {
                    break;
                }
            }
        }
        // `externaldata` starts a query, and is no operator.
        _ => {
            p.expected("an operator");
            p.bump();
        }
    }
    K::KEYWORD_OPERATOR
}

/// What `invoke` takes: calls, joined by dots (`f(1)`, `database("d").f()`),
/// and nothing else a value may be.
fn invoked(p: &mut P<'_>) {
    if !at_calls(p) {
        // `invoke long(1)` too: a conversion, one token to the lexer.
        p.expected("a function to invoke");
        return;
    }
    // The other keywords the expression reports.
    if !reserved::in_calls(p.nth_text(0)) {
        p.refuse_reserved(Place::Called);
    }
    expr::postfix(p);
}

/// Whether calls joined by dots start here, and end the value.
fn at_calls(p: &P<'_>) -> bool {
    if !p.call_at(0) {
        return false;
    }
    let mut n = p.after_group(1);
    while p.nth(n) == K::DOT {
        // `.['f'](1)`: the name is three tokens after a dot.
        let bracketed = p.nth(n + 1) == K::L_BRACKET
            && p.nth(n + 2) == K::STRING
            && p.nth(n + 3) == K::R_BRACKET;
        let open = if bracketed { n + 4 } else { n + 2 };
        if p.nth(open) != K::L_PAREN || !(bracketed || p.any_name_at(n + 1)) {
            return false;
        }
        n = p.after_group(open);
    }
    !p.value_goes_on(n)
}

/// `sort by` and `order by`.
fn sort_operator(p: &mut P<'_>) -> K {
    p.bump();
    hint_options(p);
    p.expect(K::BY_KW);
    list(p, Item::Sort);
    K::SORT_OPERATOR
}

/// `where predicate`
fn predicate(p: &mut P<'_>, kind: K) -> K {
    p.bump();
    expr::expr(p);
    kind
}

// ------------------------------------------------------------------ items

/// `name = value` or an expression.
fn assignment_or_expr(p: &mut P<'_>) {
    let named = (p.name_at(0) || p.at(K::QUOTED_IDENT)) && p.nth(1) == K::EQ;
    // `current`, not `at`: a `(` is no token to offer where the item is
    // missing (`project long` says only that `long` is a keyword).
    let tuple = p.current() == K::L_PAREN && p.nth(p.after_group(0)) == K::EQ;
    if named || tuple {
        assignment(p);
    } else {
        expr::expr(p);
    }
}

/// `Name = expr`, or `(A, B) = expr` (a tuple assignment).
fn assignment(p: &mut P<'_>) {
    let m = p.start();
    let kind = if p.at(K::L_PAREN) {
        let tuple = p.start();
        p.bump();
        list(p, Item::DeclaredName);
        p.expect(K::R_PAREN);
        p.done(tuple, K::NAME_TUPLE);
        K::TUPLE_ASSIGNMENT
    } else {
        declared_name(p);
        K::ASSIGNMENT
    };
    p.expect(K::EQ);
    expr::expr(p);
    p.done(m, kind);
}

/// A plain or quoted name.
fn name_ref(p: &mut P<'_>) {
    if p.at(K::QUOTED_IDENT) || p.name_at(0) {
        expr::name_ref(p);
    } else {
        let m = p.start();
        p.expected("a name");
        p.done(m, K::NAME_REF);
    }
}

/// The name an assignment gives.
fn declared_name(p: &mut P<'_>) {
    p.refuse_reserved(Place::Declared);
    name_ref(p);
}

/// Reports a reserved word where a pattern may stand. A pattern may start
/// with a word of the language (`where*`), but not with an option's name or a
/// boolean (`kind*`).
fn refuse_unless_pattern(p: &mut P<'_>, place: Place) {
    let alone = p.nth(1) != K::STAR || !p.touches(0);
    if alone || p.current() == K::BOOLEAN || !reserved::at(Place::Read, p.nth_text(0)) {
        p.refuse_reserved(place);
    }
}

/// Whether the current token can be part of a column pattern.
fn gluable(p: &P<'_>) -> bool {
    matches!(p.current(), K::NUMBER | K::TIMESPAN | K::STAR) || p.name_at(0)
}

/// A name, or a pattern (`User*`, `3p*`, `*Id`, `*`): a run of touching
/// words, numbers and stars with a star in it. A single token is a name.
fn column_ref(p: &mut P<'_>) {
    if p.at(K::QUOTED_IDENT) {
        expr::name_ref(p);
        return;
    }
    // A number starts neither (`project-away 3*`).
    if !gluable(p) || matches!(p.current(), K::NUMBER | K::TIMESPAN) {
        name_ref(p);
        return;
    }
    refuse_unless_pattern(p, Place::Listed);
    let m = p.start();
    let mut star = false;
    let mut end = None;
    loop {
        let range = p.current_range();
        if end.is_some() && range.map(|r| r.start()) != end {
            break;
        }
        end = range.map(|r| r.end());
        match p.current() {
            K::STAR => {
                star = true;
                p.bump();
            }
            K::NUMBER | K::TIMESPAN => p.bump(),
            _ => p.bump_as(K::IDENT),
        }
        if !gluable(p) {
            break;
        }
    }
    p.done(m, if star { K::COLUMN_PATTERN } else { K::NAME_REF });
}

/// `a`, `a desc`, `*`.
fn reorder_item(p: &mut P<'_>) {
    let m = p.start();
    column_ref(p);
    if matches!(
        p.current(),
        K::ASC_KW | K::DESC_KW | K::GRANNY_ASC_KW | K::GRANNY_DESC_KW
    ) {
        p.bump();
    }
    p.done(m, K::REORDER_ITEM);
}

/// `new = old`
fn rename_item(p: &mut P<'_>) {
    let m = p.start();
    declared_name(p);
    p.expect(K::EQ);
    if p.current() != K::BOOLEAN {
        p.refuse_reserved(Place::Read);
    }
    name_ref(p);
    p.done(m, K::RENAME_ITEM);
}

/// `expr asc nulls first`
fn sort_item(p: &mut P<'_>) {
    let m = p.start();
    expr::expr(p);
    if matches!(p.current(), K::ASC_KW | K::DESC_KW) {
        p.bump();
    }
    nulls(p);
    p.done(m, K::SORT_ITEM);
}

/// `nulls first`, `nulls last`
fn nulls(p: &mut P<'_>) {
    if p.eat(K::NULLS_KW) && !p.eat(K::FIRST_KW) {
        p.expect(K::LAST_KW);
    }
}

// ---------------------------------------------------------------- options

/// Whether `name = value` starts here, the name being a word or a hint.
fn at_option(p: &P<'_>) -> bool {
    (p.name_at(0) || p.current() == K::HINT_NAME) && p.nth(1) == K::EQ
}

/// The options whose value names a column.
const NAMING: &[&str] = &[
    "with_itemindex",
    "with_node_id",
    "with_source",
    "with_source_id",
    "with_target_id",
    "withsource",
];

/// `name = value`: the value is a word, a boolean, a number or a run of
/// strings.
fn option_value(p: &mut P<'_>) {
    let v = p.start();
    match p.current() {
        // `threshold=-0.1`: Kusto takes a sign that touches its number.
        K::MINUS | K::PLUS if matches!(p.nth(1), K::NUMBER | K::TIMESPAN) && p.touches(0) => {
            p.bump();
            p.bump();
        }
        K::BOOLEAN | K::NUMBER | K::TIMESPAN => p.bump(),
        K::STRING => {
            while p.current() == K::STRING {
                p.bump();
            }
        }
        _ if p.name_at(0) => p.bump_as(K::IDENT),
        _ => p.expected("an option value"),
    }
    p.done(v, K::OPTION_VALUE);
}

fn option_after_name(p: &mut P<'_>, kind: K) {
    let naming = NAMING.contains(&p.nth_text(0));
    let m = p.start();
    if p.at(K::HINT_NAME) {
        p.bump();
    } else {
        p.bump_as(K::IDENT);
    }
    p.expect(K::EQ);
    if naming && p.current() != K::BOOLEAN {
        p.refuse_reserved(Place::Listed);
    }
    named_option_value(p, naming);
    p.done(m, kind);
}

/// An option's value, which may be bracketed when it names a column
/// (`naming`): `kind=['inner']` means no kind to Kusto.
fn named_option_value(p: &mut P<'_>, naming: bool) {
    if naming && p.current() == K::QUOTED_IDENT {
        let v = p.start();
        p.bump();
        p.done(v, K::OPTION_VALUE);
    } else {
        option_value(p);
    }
}

/// `kind=inner isfuzzy=true hint.strategy=shuffle`: any name.
fn options(p: &mut P<'_>) {
    while at_option(p) {
        if p.current() == K::HINT_NAME && !HINTS.contains(&p.nth_text(0)) {
            let message = format!("`{}` is no hint Kusto knows", p.nth_text(0));
            p.error(&message);
        }
        option_after_name(p, K::OPERATOR_OPTION);
    }
}

/// The options of `mv-expand`: a fixed set of names.
/// The option names are keywords here, as in the old grammar: `bagexpansion`
/// without `=` is an error, not a column.
fn mv_options(p: &mut P<'_>) {
    while matches!(
        p.current(),
        K::KIND_KW | K::BAGEXPANSION_KW | K::WITH_ITEMINDEX_KW | K::HINT_NAME
    ) {
        // `mv-expand kind`: without its `=`, `kind` is a column.
        if p.current() == K::KIND_KW && p.nth(1) != K::EQ {
            break;
        }
        let naming = p.current() == K::WITH_ITEMINDEX_KW;
        let m = p.start();
        p.bump();
        p.expect(K::EQ);
        if naming && p.current() != K::BOOLEAN {
            p.refuse_reserved(Place::Listed);
        }
        named_option_value(p, naming);
        p.done(m, K::MV_OPTION);
    }
}

/// `hint.*` options only, of the names Kusto knows (`HINTS`): any other
/// (`hint.x=1`) is left for the operator's next step to report, as Kusto
/// reports it.
fn hint_options(p: &mut P<'_>) {
    while at_known_hint(p) {
        option_after_name(p, K::HINT_OPTION);
    }
}

/// Whether `hint.name = value` starts here, the name one of [`HINTS`].
fn at_known_hint(p: &P<'_>) -> bool {
    p.current() == K::HINT_NAME && p.nth(1) == K::EQ && HINTS.contains(&p.nth_text(0))
}

/// The `hint.*` names Kusto's parser knows, spelt as it spells them: it
/// matches case-sensitively, so `hint.Strategy` is no hint either.
const HINTS: &[&str] = &[
    "hint.concurrency",
    "hint.distribution",
    "hint.materialized",
    "hint.num_partitions",
    "hint.pass_filters",
    "hint.pass_filters_column",
    "hint.progressive_top",
    "hint.remote",
    "hint.shufflekey",
    "hint.spread",
    "hint.strategy",
];

// -------------------------------------------------------------- operators

fn summarize(p: &mut P<'_>) -> K {
    p.bump();
    hint_options(p);
    if !p.at(K::BY_KW) && expr::at_expr_start(p) {
        list(p, Item::AssignmentOrExpr);
    }
    if p.eat(K::BY_KW) {
        list(p, Item::AssignmentOrExpr);
    }
    K::SUMMARIZE_OPERATOR
}

/// `join` and `lookup`: options, the right side, `on`, conditions. A `join`
/// may say `where` and one predicate over both sides in place of its `on`
/// (#5200); Kusto refuses that of a `lookup`.
fn join(p: &mut P<'_>) -> K {
    let kind = if p.current() == K::JOIN_KW {
        K::JOIN_OPERATOR
    } else {
        K::LOOKUP_OPERATOR
    };
    p.bump();
    options(p);
    let s = p.start();
    source(p);
    p.done(s, K::TABULAR_SOURCE);
    if kind == K::JOIN_OPERATOR && p.eat(K::WHERE_KW) {
        expr::expr(p);
    } else {
        p.expect(K::ON_KW);
        list(p, Item::Expr);
    }
    kind
}

fn union_operator(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    options(p);
    list(p, Item::UnionLeg);
    p.done(m, K::UNION_OPERATOR);
}

/// `(T | where x)`, at its `(`.
#[verus_spec(
    requires
        ready(*old(p)),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::then(old(p)@.toks, g::table(old(p)@.toks, old(p)@.pos + 1), K::R_PAREN)),
)]
pub(super) fn paren_tabular(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    tabular_expression(p);
    p.expect(K::R_PAREN);
    p.done(m, K::PAREN_TABULAR);
}

fn union_leg(p: &mut P<'_>) {
    if p.at(K::L_PAREN) {
        paren_tabular(p);
    } else if p.call_at(0) {
        call_or_qualified_table(p, true);
    } else if !table_run(p, Some(K::TABLE_REF)) {
        table_name(p, false);
    }
}

/// A table or a table pattern (`Sec*`, `*Events`, `Sec*Events`, `*`): a run
/// of touching words, numbers, timespans and stars that starts with a word or
/// a star, consumed as it is read, as [`column_ref`] reads a column pattern.
/// With a star it is a pattern, as Kusto takes in a union and a search's `in`
/// list; without one it is a single name, closed as `plain`, or left a bare
/// token when `plain` is `None`. Returns false, consuming nothing, at
/// anything else.
fn table_run(p: &mut P<'_>, plain: Option<K>) -> bool {
    if !(p.at(K::STAR) || p.name_at(0)) {
        return false;
    }
    refuse_unless_pattern(p, Place::Read);
    let m = p.start();
    let mut star = false;
    let mut end = None;
    loop {
        let range = p.current_range();
        if end.is_some()
            && (range.map(|r| r.start()) != end
                || !(matches!(p.current(), K::STAR | K::NUMBER | K::TIMESPAN) || p.name_at(0)))
        {
            break;
        }
        end = range.map(|r| r.end());
        match p.current() {
            K::STAR => {
                star = true;
                p.bump();
            }
            K::NUMBER | K::TIMESPAN => p.bump(),
            _ => p.bump_as(K::IDENT),
        }
    }
    match (star, plain) {
        (true, _) => {
            p.done(m, K::TABLE_PATTERN);
        }
        (false, Some(kind)) => {
            p.done(m, kind);
        }
        (false, None) => p.abandon(m),
    }
    true
}

/// One table of a search's `in` list: a name, a pattern, or a table in
/// another scope (`database("d").T`, `cluster("c").database("d").T*`).
fn search_table(p: &mut P<'_>) {
    if p.call_at(0)
        && SCOPES.contains(&crate::schema::unquote_name(p.nth_text(0)))
        && p.nth(p.after_group(1)) == K::DOT
    {
        call_or_qualified_table(p, true);
    } else if !table_run(p, None) && !p.eat(K::QUOTED_IDENT) {
        p.expect_name();
    }
}

fn parse_operator(p: &mut P<'_>) -> K {
    let kind = if p.current() == K::PARSE_KW {
        K::PARSE_OPERATOR
    } else {
        K::PARSE_WHERE_OPERATOR
    };
    p.bump();
    options(p);
    expr::expr(p);
    p.expect(K::WITH_KW);
    let mut pieces = 0;
    while matches!(p.current(), K::STRING | K::STAR) || p.any_name_at(0) || p.at_open_name() {
        parse_piece(p);
        pieces += 1;
    }
    if pieces == 0 {
        p.expected("a pattern");
    }
    kind
}

/// `"text"`, `*` or `name:type`.
fn parse_piece(p: &mut P<'_>) {
    let m = p.start();
    if matches!(p.current(), K::STRING | K::STAR) {
        p.bump();
        p.done(m, K::PARSE_PIECE);
    } else {
        // After a string or a type the lexer reads an index: again, as a name.
        if p.at_open_name() {
            p.reread_name();
            p.eat_open_name();
        } else {
            p.refuse_reserved(Place::Declared);
            p.bump_any_name();
        }
        if p.eat(K::COLON) {
            statement::type_(p);
        }
        p.done(m, K::PARSE_COLUMN);
    }
}

/// Reports a word of the operator's own (`own`) where an item starts:
/// `mv-expand limit`, `make-series on = count()`. What the expression reports
/// by itself is left to it.
fn refuse_own_word(p: &mut P<'_>, own: &[K]) {
    let word = own.contains(&p.current());
    if word && (p.nth(1) == K::EQ || !reserved::at(Place::Read, p.nth_text(0))) {
        p.keyword_error();
    }
}

fn mv_expand(p: &mut P<'_>) -> K {
    p.bump();
    mv_options(p);
    list(p, Item::MvExpand);
    if p.eat(K::LIMIT_KW) {
        expr::expr(p);
    }
    K::MV_EXPAND_OPERATOR
}

/// `col`, `x = col`, `col to typeof(int)`.
fn mv_expand_item(p: &mut P<'_>) {
    refuse_own_word(p, &[K::LIMIT_KW, K::TO_KW]);
    mv_item(p);
}

/// The same after `mv-apply`, which takes `limit = col` too.
fn mv_apply_item(p: &mut P<'_>) {
    if p.nth(1) != K::EQ || p.current() != K::LIMIT_KW {
        refuse_own_word(p, &[K::LIMIT_KW, K::TO_KW]);
    }
    mv_item(p);
}

fn mv_item(p: &mut P<'_>) {
    let m = p.start();
    assignment_or_expr(p);
    if p.eat(K::TO_KW) {
        p.expect(K::TYPEOF_KW);
        p.expect(K::L_PAREN);
        statement::typeof_type(p);
        p.expect(K::R_PAREN);
    }
    p.done(m, K::MV_EXPAND_ITEM);
}

fn mv_apply(p: &mut P<'_>) -> K {
    p.bump();
    mv_options(p);
    if p.current() == K::ON_KW && p.nth(1) != K::EQ {
        refuse_own_word(p, &[K::ON_KW]);
    }
    list(p, Item::MvApply);
    if p.eat(K::LIMIT_KW) {
        expr::expr(p);
    }
    p.expect(K::ON_KW);
    paren_subquery(p);
    K::MV_APPLY_OPERATOR
}

fn make_series(p: &mut P<'_>) -> K {
    p.bump();
    mv_options(p);
    list(p, Item::SeriesAggregate);
    p.expect(K::ON_KW);
    expr::expr(p);
    if p.eat(K::IN_KW) {
        if p.current() == K::RANGE_KW && p.nth(1) == K::L_PAREN {
            expr::function_call(p);
        } else {
            p.expected("`range(start, stop, step)`");
        }
    } else {
        if p.eat(K::FROM_KW) {
            expr::expr(p);
        }
        if p.eat(K::TO_KW) {
            expr::expr(p);
        }
        if p.expect(K::STEP_KW) {
            expr::expr(p);
        }
    }
    if p.eat(K::BY_KW) {
        list(p, Item::AssignmentOrExpr);
    }
    K::MAKE_SERIES_OPERATOR
}

/// `x = avg(y) default = 0`
fn series_aggregate(p: &mut P<'_>) {
    refuse_own_word(p, &[K::FROM_KW, K::IN_KW, K::ON_KW]);
    let m = p.start();
    assignment_or_expr(p);
    if p.at(K::DEFAULT_KW) {
        let d = p.start();
        p.bump();
        p.expect(K::EQ);
        expr::expr(p);
        p.done(d, K::SERIES_DEFAULT);
    }
    p.done(m, K::SERIES_AGGREGATE);
}

/// `range x from 1 to 10 step 1`
fn range_operator(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    p.expect_name_at(Place::Listed);
    p.expect(K::FROM_KW);
    expr::expr(p);
    p.expect(K::TO_KW);
    expr::expr(p);
    p.expect(K::STEP_KW);
    expr::expr(p);
    p.done(m, K::RANGE_OPERATOR);
}

/// `top-nested 3 of x with others = "o" by count() desc nulls last`
fn top_nested_clause(p: &mut P<'_>) {
    let m = p.start();
    p.expect(K::TOP_NESTED_KW);
    if !p.at(K::OF_KW) {
        expr::expr(p);
    }
    let of = p.start();
    p.expect(K::OF_KW);
    assignment_or_expr(p);
    p.done(of, K::TOP_NESTED_OF);
    if p.at(K::WITH_KW) {
        let others = p.start();
        p.bump();
        p.expect(K::OTHERS_KW);
        p.expect(K::EQ);
        expr::expr(p);
        p.done(others, K::TOP_NESTED_OTHERS);
    }
    let by = p.start();
    p.expect(K::BY_KW);
    assignment_or_expr(p);
    if matches!(p.current(), K::ASC_KW | K::DESC_KW) {
        p.bump();
    }
    nulls(p);
    p.done(by, K::TOP_NESTED_BY);
    p.done(m, K::TOP_NESTED_CLAUSE);
}

/// `name = (subquery)` or `(subquery)`.
fn fork_branch(p: &mut P<'_>) {
    let m = p.start();
    if p.nth(1) == K::EQ && p.any_name_at(0) {
        p.refuse_reserved(Place::Listed);
        p.bump_any_name();
        p.bump();
    }
    paren_subquery(p);
    p.done(m, K::FORK_BRANCH);
}

fn facet(p: &mut P<'_>) -> K {
    p.bump();
    p.expect(K::BY_KW);
    list(p, Item::Ident);
    if p.eat(K::WITH_KW) {
        if p.at(K::L_PAREN) {
            paren_subquery(p);
        } else if p.enter() {
            operator(p);
            p.exit();
        }
    }
    K::FACET_OPERATOR
}

fn ident(p: &mut P<'_>) {
    refuse_own_word(p, &[K::WITH_KW]);
    p.expect_name_at(Place::Read);
}

fn partition(p: &mut P<'_>) -> K {
    p.bump();
    hint_options(p);
    p.expect(K::BY_KW);
    p.expect_name_at(Place::Read);
    if p.eat(K::IN_KW) {
        if p.at(K::DYNAMIC_KW) {
            expr::dynamic_literal(p);
        } else if p.call_at(0) {
            table_call(p, false);
        } else {
            p.expected("a call or a dynamic list");
        }
    }
    if p.at(K::L_BRACE) {
        p.bump();
        tabular_expression(p);
        p.expect(K::R_BRACE);
    } else {
        paren_subquery(p);
    }
    K::PARTITION_OPERATOR
}

fn scan(p: &mut P<'_>) -> K {
    p.bump();
    options(p);
    if p.at(K::ORDER_KW) {
        p.bump();
        p.expect(K::BY_KW);
        list(p, Item::Sort);
    }
    if p.at(K::PARTITION_KW) {
        p.bump();
        p.expect(K::BY_KW);
        list(p, Item::Expr);
    }
    if p.eat(K::DECLARE_KW) {
        p.expect(K::L_PAREN);
        if !p.at(K::R_PAREN) {
            list(p, Item::Parameter);
        }
        p.expect(K::R_PAREN);
    }
    p.expect(K::WITH_KW);
    p.expect(K::L_PAREN);
    scan_step(p);
    while p.at(K::STEP_KW) {
        scan_step(p);
    }
    p.expect(K::R_PAREN);
    K::SCAN_OPERATOR
}

/// `step s optional output = last: predicate => n = s.n + 1;`
fn scan_step(p: &mut P<'_>) {
    let m = p.start();
    if !p.expect(K::STEP_KW) {
        p.done(m, K::SCAN_STEP);
        return;
    }
    p.expect_name_at(Place::Declared);
    p.eat(K::OPTIONAL_KW);
    if p.eat(K::OUTPUT_KW) {
        p.expect(K::EQ);
        if matches!(p.current(), K::ALL_KW | K::LAST_KW | K::NONE_KW) {
            p.bump();
        } else {
            p.expected("`all`, `last` or `none`");
        }
    }
    p.expect(K::COLON);
    expr::expr(p);
    if p.eat(K::FAT_ARROW) {
        list(p, Item::Assignment);
    }
    p.expect(K::SEMICOLON);
    p.done(m, K::SCAN_STEP);
}

/// `print a = 1, 2`
fn print_operator(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    list(p, Item::AssignmentOrExpr);
    p.done(m, K::PRINT_OPERATOR);
}

/// `datatable (…) […]` or `externaldata (…) […]`, at its keyword: a
/// function's argument ([`super::expr`]).
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::table_literal(old(p)@.toks, old(p)@.pos)),
)]
pub(super) fn tabular_literal(p: &mut P<'_>) {
    if p.at(K::DATATABLE_KW) {
        datatable(p);
    } else {
        externaldata(p);
    }
}

/// `datatable (a: string, b: int) [ "x", 1 ]`
fn datatable(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    typed_columns(p);
    p.expect(K::L_BRACKET);
    if !p.at(K::R_BRACKET) {
        list_until(p, K::R_BRACKET, Item::DatatableValue);
    }
    p.expect(K::R_BRACKET);
    p.done(m, K::DATATABLE_EXPRESSION);
}

/// `(a: string, b: int, ...)`, with an optional trailing comma, or `()`: a
/// table of no columns (#5200).
fn typed_columns(p: &mut P<'_>) {
    p.expect(K::L_PAREN);
    if !p.at(K::R_PAREN) {
        column_types(p);
    }
    p.expect(K::R_PAREN);
}

/// `a: string, b: int`, with an optional trailing comma before the `)`.
fn column_types(p: &mut P<'_>) {
    loop {
        let c = p.start();
        p.expect_name_at(Place::Declared);
        p.expect(K::COLON);
        statement::type_(p);
        p.done(c, K::DATATABLE_COLUMN);
        if !p.eat(K::COMMA) || p.at(K::R_PAREN) {
            break;
        }
    }
}

/// `externaldata (c: string) [@"https://..."] with (format = "csv")`
fn externaldata(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    options(p);
    typed_columns(p);
    p.expect(K::L_BRACKET);
    list_until(p, K::R_BRACKET, Item::Expr);
    p.expect(K::R_BRACKET);
    with_options(p, &[]);
    p.done(m, K::EXTERNALDATA_EXPRESSION);
}

/// `with (format = "csv", ignoreFirstRecord = true)`, when `with` comes: the
/// options of `names`, or any where there is none. `with ()` has none.
fn with_options(p: &mut P<'_>, names: &[&str]) {
    if p.eat(K::WITH_KW) {
        p.expect(K::L_PAREN);
        if p.current() == K::R_PAREN {
            p.bump();
            return;
        }
        loop {
            let known = names.is_empty() || at_named_option(p, names);
            if known && at_option(p) {
                option_after_name(p, K::OPERATOR_OPTION);
            } else {
                p.expected("an option");
                break;
            }
            if !p.eat(K::COMMA) {
                break;
            }
        }
        p.expect(K::R_PAREN);
    }
}

/// `search "x"`, `search in (A, B) x`, `find in (T) where x`.
fn search_source(p: &mut P<'_>) {
    let m = p.start();
    if p.at(K::FIND_KW) {
        find_rest(p);
    } else {
        p.bump();
        search_options(p);
        search_body(p, Find::No);
    }
    p.done(m, K::SEARCH_SOURCE);
}

/// `find in (T) where x project a`, at the start of a query or after a pipe.
/// The `where` may be left out only when neither an option nor an `in`
/// list comes before it (`find "x"`), as Kusto reads it.
fn find_rest(p: &mut P<'_>) {
    p.bump();
    let options = find_options(p);
    search_body(
        p,
        if options {
            Find::Where
        } else {
            Find::MaybeWhere
        },
    );
    if p.at(K::PROJECT_KW) {
        find_project(p);
    }
}

/// The options `find` takes, as Kusto reads them: `datascope` (`all` or
/// `hotcache`) first if at all, then `kind`, `withsource` (or
/// `with_source`), `isfuzzy`, `bagexpansion`, `decodeblocks` and the hints
/// Kusto knows. Any other name is no option (`find foo=1 where x`), nor is
/// a `datascope` after another option. Whether there was one.
fn find_options(p: &mut P<'_>) -> bool {
    const NAMES: &[&str] = &[
        "kind",
        "withsource",
        "with_source",
        "isfuzzy",
        "bagexpansion",
        "decodeblocks",
    ];
    let mut any = false;
    if at_named_option(p, &["datascope"]) {
        let value_ok = matches!(p.nth_text(2), "all" | "hotcache") && p.name_at(2);
        option_after_name(p, K::OPERATOR_OPTION);
        if !value_ok {
            p.expected("`all` or `hotcache`");
        }
        any = true;
    }
    while at_named_option(p, NAMES)
        || (p.at(K::HINT_NAME) && p.nth(1) == K::EQ && HINTS.contains(&p.nth_text(0)))
    {
        option_after_name(p, K::OPERATOR_OPTION);
        any = true;
    }
    any
}

/// What a search's body takes before its predicate.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Find {
    /// `search`: no `where`.
    No,
    /// `find` with no option: a `where`, or none.
    MaybeWhere,
    /// `find` after an option or an `in` list: the `where` is required.
    Where,
}

/// The options `search` takes, as Kusto reads them: `kind` with one
/// of its three values, `withsource` (or `with_source`), `bagexpansion` and
/// `isfuzzy`. Any other name is not an option (`search foo=1 "x"`).
fn search_options(p: &mut P<'_>) {
    const NAMES: &[&str] = &[
        "kind",
        "withsource",
        "with_source",
        "bagexpansion",
        "isfuzzy",
    ];
    while at_named_option(p, NAMES) {
        let kind = p.nth_text(0) == "kind";
        let value_ok = matches!(
            p.nth_text(2),
            "default" | "case_insensitive" | "case_sensitive"
        ) && p.name_at(2);
        option_after_name(p, K::OPERATOR_OPTION);
        if kind && !value_ok {
            p.expected("`default`, `case_insensitive` or `case_sensitive`");
        }
    }
}

/// What follows a search's options: its tables, then its predicate, after a
/// `where` only in a `find`.
// unproved(pending #5185): an operator's body, which the grammar does not state
// yet
fn search_body(p: &mut P<'_>, find: Find) {
    // `in` after `search` starts the table list, as in the old grammar.
    let mut find = find;
    if p.at(K::IN_KW) {
        p.bump();
        if p.expect(K::L_PAREN) {
            list(p, Item::SearchTable);
            p.expect(K::R_PAREN);
        }
        if find == Find::MaybeWhere {
            find = Find::Where;
        }
    }
    match find {
        Find::No => {}
        Find::MaybeWhere => {
            p.eat(K::WHERE_KW);
        }
        Find::Where => {
            p.expect(K::WHERE_KW);
        }
    }
    let find = find != Find::No;
    // `search * and a == 1`: the star is every row, and stands first or not
    // at all, so it is no part of the predicate.
    if !find && p.at(K::STAR) && p.nth(1) == K::AND_KW {
        p.bump();
        p.bump();
        expr::expr(p);
        return;
    }
    // `search *`: every row, the star standing alone where the predicate is.
    // Elsewhere a bare `*` is no expression (`T | where *` is an error).
    if !find && p.at(K::STAR) && statement::value_ends(p, 1) {
        let m = p.start();
        p.bump();
        p.done(m, K::STAR_EXPR);
        return;
    }
    expr::expr(p);
}

/// `project a, ['b c']:long` or `project-smart` after a `find`: the columns
/// are names with an optional scalar type, no expressions. `project-smart`
/// is three tokens here, which must touch, as Kusto reads them.
fn find_project(p: &mut P<'_>) {
    let m = p.start();
    let smart = p.nth(1) == K::MINUS
        && p.nth(2) == K::IDENT
        && p.nth_text(2) == "smart"
        && p.touches(0)
        && p.touches(1);
    p.bump();
    if smart {
        p.bump();
        p.bump();
    } else {
        list(p, Item::FindColumn);
    }
    p.done(m, K::FIND_PROJECT);
}

/// `name` or `name: type`, the type a scalar one. A word Kusto keeps
/// (`project long`, `project where`, `project kind`) is no column unless
/// bracketed.
fn find_column(p: &mut P<'_>) {
    let m = p.start();
    if p.name_at(0) && (p.current() == K::BOOLEAN || reserved::in_find_project(p.nth_text(0))) {
        p.keyword_error();
    }
    if !p.eat(K::QUOTED_IDENT) {
        p.expect_name();
    }
    if p.eat(K::COLON) {
        let t = p.start();
        if p.current() == K::DYNAMIC_KW {
            p.bump();
        } else {
            statement::scalar_type_name(p, true);
        }
        p.done(t, K::TYPE);
    }
    p.done(m, K::FIND_COLUMN);
}

// ------------------------------------------------- render, reduce

/// The properties of `render`: after a list of columns, one of these names is
/// no column but a property that misses its value.
const RENDER_PROPERTIES: &[&str] = &[
    "accumulate",
    "anomalycolumns",
    "legend",
    "series",
    "title",
    "xaxis",
    "xcolumn",
    "xmax",
    "xmin",
    "xtitle",
    "yaxis",
    "ycolumns",
    "ymax",
    "ymin",
    "ysplit",
    "ytitle",
];

/// `with (title = "x", ycolumns = a, b)`: a property's value is a primary
/// expression with no operator after it, or a list of columns' names.
fn render_with(p: &mut P<'_>) {
    let m = p.start();
    p.bump();
    p.expect(K::L_PAREN);
    if !p.at(K::R_PAREN) {
        // Whether a bare name may come: only after a property whose value is
        // a list of columns, as Kusto reads them.
        let mut in_list = false;
        loop {
            if p.name_at(0) && p.nth(1) == K::EQ {
                in_list = matches!(p.nth_text(0), "ycolumns" | "series" | "anomalycolumns");
                let property = p.start();
                p.bump_as(K::IDENT);
                p.bump();
                if in_list {
                    declared_name(p);
                } else {
                    expr::signed(p);
                }
                p.done(property, K::NAMED_ARGUMENT);
            } else if in_list && p.any_name_at(0) && !RENDER_PROPERTIES.contains(&p.nth_text(0)) {
                declared_name(p);
            } else {
                p.expected("`name = value`");
                break;
            }
            if !p.eat(K::COMMA) {
                break;
            }
        }
    }
    p.expect(K::R_PAREN);
    p.done(m, K::RENDER_WITH);
}

/// Whether `name = value` starts here with one of `names`, spelt exactly.
fn at_named_option(p: &P<'_>, names: &[&str]) -> bool {
    p.name_at(0) && p.nth(1) == K::EQ && names.contains(&p.nth_text(0))
}

/// `reduce kind=source by x with threshold=0.1, characters="ab"`
fn reduce(p: &mut P<'_>) -> K {
    const WITH: &[&str] = &["kind", "threshold", "characters"];
    p.bump();
    while at_named_option(p, &["kind"]) {
        option_after_name(p, K::OPERATOR_OPTION);
    }
    p.expect(K::BY_KW);
    expr::expr(p);
    // Kusto accepts a `with` that no option follows.
    if p.eat(K::WITH_KW) && p.name_at(0) && p.nth(1) == K::EQ {
        loop {
            if !at_named_option(p, WITH) {
                p.expected("`threshold`, `characters` or `kind`");
                break;
            }
            option_after_name(p, K::OPERATOR_OPTION);
            if !p.eat(K::COMMA) {
                break;
            }
        }
    }
    K::REDUCE_OPERATOR
}

// ------------------------------------------------------------ graph operators

/// A name for a graph's node, edge or column: a word or a quoted name.
fn graph_name(p: &mut P<'_>) -> bool {
    if p.at(K::QUOTED_IDENT) || p.name_at(0) {
        p.refuse_reserved(Place::Listed);
        expr::name_ref(p);
        true
    } else {
        p.expected("a name");
        false
    }
}

/// Whether the token at `n` is `text` of the comparison class: the `<` and
/// `>` of a graph edge's arrow head.
fn at_arrow_head(p: &P<'_>, n: usize, text: &str) -> bool {
    p.nth(n) == K::CMP_OP && p.nth_text(n) == text
}

/// `make-graph a --> b`, with `with Nodes on id` or `with_node_id=id`, and
/// `partitioned-by p (operators)`. The arrow's tokens touch.
fn make_graph(p: &mut P<'_>) -> K {
    p.bump();
    graph_name(p);
    let arrow = p.start();
    if p.at(K::MINUS) && p.nth(1) == K::MINUS && p.touches(0) {
        let head = at_arrow_head(p, 2, ">") && p.touches(1);
        p.bump();
        p.bump();
        if head {
            p.bump();
        }
    } else {
        p.expected("`-->` or `--`");
    }
    p.done(arrow, K::MAKE_GRAPH_ARROW);
    graph_name(p);
    if p.at(K::WITH_KW) {
        let m = p.start();
        p.bump();
        list(p, Item::NodeTable);
        p.done(m, K::MAKE_GRAPH_NODES);
    } else if at_named_option(p, &["with_node_id"]) {
        // The column it makes: `with_node_id=1` is an error here, though not
        // in `graph-to-table`.
        if matches!(
            p.nth(2),
            K::NUMBER | K::TIMESPAN | K::STRING | K::BOOLEAN | K::MINUS | K::PLUS
        ) {
            p.expected("a name");
        }
        option_after_name(p, K::OPERATOR_OPTION);
    }
    if p.nth_text(0) == "partitioned"
        && p.nth(1) == K::MINUS
        && p.nth(2) == K::BY_KW
        && p.touches(0)
        && p.touches(1)
    {
        let m = p.start();
        p.bump_as(K::IDENT);
        p.bump();
        p.bump();
        graph_name_token(p);
        paren_subquery(p);
        p.done(m, K::MAKE_GRAPH_PARTITION);
    }
    K::MAKE_GRAPH_OPERATOR
}

/// The partition column: a name, bare, not a reference.
fn graph_name_token(p: &mut P<'_>) {
    p.expect_name_at(Place::Listed);
}

/// A table of nodes: what a join takes on its right, but no source operator
/// (`print`, `union`, `range`) and no operator after a value (`T + 1`).
fn graph_node_source(p: &mut P<'_>) {
    let operator = match p.current() {
        K::PRINT_KW | K::UNION_KW | K::SEARCH_KW | K::FIND_KW | K::MATERIALIZE_KW => true,
        K::RANGE_KW => p.nth(1) != K::ON_KW,
        _ => false,
    };
    if operator {
        p.expected("a table");
    } else if at_scalar_source(p) {
        let m = p.start();
        expr::postfix(p);
        p.done(m, K::SCALAR_SOURCE);
    } else {
        source(p);
    }
}

/// `Nodes on id`, the table a source.
fn make_graph_node_table(p: &mut P<'_>) {
    let m = p.start();
    let s = p.start();
    graph_node_source(p);
    p.done(s, K::TABULAR_SOURCE);
    p.expect(K::ON_KW);
    graph_name(p);
    p.done(m, K::MAKE_GRAPH_NODE_TABLE);
}

/// `graph-match` and `graph-shortest-paths`: options (`names`), a pattern,
/// then `where` and `project`, each optional as Kusto reads it.
fn graph_match(p: &mut P<'_>, kind: K, names: &[&str]) -> K {
    p.bump();
    while at_named_option(p, names) {
        option_after_name(p, K::OPERATOR_OPTION);
    }
    graph_pattern(p);
    if p.eat(K::WHERE_KW) {
        expr::expr(p);
    }
    if p.at(K::PROJECT_KW) {
        let m = p.start();
        p.bump();
        list(p, Item::AssignmentOrExpr);
        p.done(m, K::GRAPH_PROJECT);
    }
    kind
}

/// Paths separated by commas.
fn graph_pattern(p: &mut P<'_>) {
    let m = p.start();
    loop {
        graph_path(p);
        if !p.eat(K::COMMA) {
            break;
        }
    }
    p.done(m, K::GRAPH_PATTERN);
}

/// Nodes and edges as written: Kusto parses any run of them and checks the
/// alternation later, so none is required here. At least one is.
fn graph_path(p: &mut P<'_>) {
    let m = p.start();
    let mut any = false;
    loop {
        if p.at(K::L_PAREN) {
            let n = p.start();
            p.bump();
            if p.at(K::QUOTED_IDENT) || p.name_at(0) {
                p.refuse_reserved(Place::Listed);
                expr::name_ref_token(p);
            }
            p.expect(K::R_PAREN);
            p.done(n, K::GRAPH_NODE);
        } else if at_graph_edge(p) {
            graph_edge(p);
        } else {
            break;
        }
        any = true;
    }
    if !any {
        p.expected("a graph pattern, such as `(a)-[e]->(b)`");
    }
    p.done(m, K::GRAPH_PATH);
}

/// Where an edge starts: `-[`, `--`, `<-[` or `<--`, the tokens touching.
fn at_graph_edge(p: &P<'_>) -> bool {
    let back = at_arrow_head(p, 0, "<");
    let dash = usize::from(back);
    (!back || p.touches(0))
        && p.nth(dash) == K::MINUS
        && matches!(p.nth(dash + 1), K::L_BRACKET | K::MINUS)
        && p.touches(dash)
}

/// `-[e]->`, `<-[e*1..3]-`, `-->`, `<--`, `--`.
fn graph_edge(p: &mut P<'_>) {
    let m = p.start();
    let back = at_arrow_head(p, 0, "<");
    if back {
        p.bump();
    }
    p.bump();
    let mut bracketed = false;
    if p.at(K::L_BRACKET) {
        bracketed = true;
        p.bump();
        if p.at(K::QUOTED_IDENT) || p.name_at(0) {
            p.refuse_reserved(Place::Listed);
            expr::name_ref_token(p);
        }
        if p.at(K::STAR) {
            let r = p.start();
            p.bump();
            expr::signed(p);
            p.expect(K::DOT_DOT);
            expr::signed(p);
            p.done(r, K::GRAPH_RANGE);
        }
        if !p.at(K::R_BRACKET) {
            p.expected("`]`");
            p.done(m, K::GRAPH_EDGE);
            return;
        }
        if p.nth(1) == K::MINUS && p.touches(0) {
            p.bump();
        } else {
            p.expected("`]-` or `]->`, the tokens together");
            p.bump();
            p.done(m, K::GRAPH_EDGE);
            return;
        }
    }
    // The closing dash: the second of a bare `--`, or the one after `]`.
    // The arrow head `>` goes with a bare `-->`, and with a bracketed edge;
    // `<-->` is no arrow.
    let head = (bracketed || !back) && at_arrow_head(p, 1, ">") && p.touches(0);
    p.bump();
    if head {
        p.bump();
    }
    p.done(m, K::GRAPH_EDGE);
}

/// `graph-to-table nodes as N with_node_id=id, edges as E with_source_id=s`.
fn graph_to_table(p: &mut P<'_>) -> K {
    p.bump();
    list(p, Item::GraphToTable);
    K::GRAPH_TO_TABLE_OPERATOR
}

fn graph_to_table_item(p: &mut P<'_>) {
    let names: &[&str] = if !p.name_at(0) {
        &[]
    } else if p.nth_text(0) == "nodes" {
        &["with_node_id", "kind"]
    } else if p.nth_text(0) == "edges" {
        &["with_source_id", "with_target_id", "kind"]
    } else {
        &[]
    };
    if names.is_empty() {
        p.expected("`nodes` or `edges`");
        return;
    }
    let m = p.start();
    p.bump_as(K::IDENT);
    if p.eat(K::AS_KW) {
        graph_name_token(p);
    }
    while at_named_option(p, names) {
        option_after_name(p, K::OPERATOR_OPTION);
    }
    p.done(m, K::GRAPH_TO_TABLE_ITEM);
}

verus! {

broadcast use group_follows;

} // verus!

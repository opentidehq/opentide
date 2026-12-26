//! A tabular expression: a source and the operators after its pipes.
//! `kql.ungram` has each operator's shape.

mod graph;
mod rows;
mod shapes;
mod shared;
mod sources;

use super::{P, expr};
#[cfg(verus_keep_ghost)]
use super::{bad, reads, ready, within};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::syntax::SyntaxKind as K;
use opentide_parse::CompletedMarker;
#[cfg(verus_keep_ghost)]
use opentide_parse::group_follows;
use vstd::prelude::*;

use graph::{graph_mark_components, graph_match, graph_to_table, make_graph};
use rows::{
    as_operator, count_operator, distinct_operator, evaluate_operator, keyword_operator, predicate,
    project_away_keep, sample_distinct_operator, serialize_operator, sort_operator, summarize,
    take_limit, top_hitters_operator, top_operator, unknown_operator,
};
use shapes::{
    facet, fork_operator, make_series, mv_apply, mv_expand, parse_kv, parse_operator, partition,
    reduce, render_operator, scan,
};
use shared::{Item, list};
pub(super) use sources::after_qualified_table;
#[cfg(test)]
pub(super) use sources::{SCOPES, is_cluster, is_scope};
use sources::{
    call_or_qualified_table, datatable, externaldata, find_rest, join, print_operator,
    range_operator, search_operator, search_source, table_name, union_operator,
};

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
            let named = p.name_width(0);
            let after = if p.nth(named) == K::L_PAREN {
                p.after_group(named)
            } else {
                named
            };
            // `T.a`; after a call, a `.` is a scope's table
            // (`database("d").T`), or an error (`DATABASE("d").T`).
            p.value_goes_on(after) && (after == named || p.nth(after) != K::DOT)
        }
        // `(a) + 1`, though `(a)` alone is a table.
        K::L_PAREN => p.value_goes_on(p.after_group(0)),
        _ => false,
    }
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

verus! {

broadcast use group_follows;

} // verus!

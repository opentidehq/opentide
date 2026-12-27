//! A tabular expression: a source and the operators after its pipes.
//! `kql.ungram` has each operator's shape.

mod graph;
mod rows;
mod shapes;
mod shared;
mod sources;

use super::{P, expr};
#[cfg(verus_keep_ghost)]
use super::{bad, lemma_group_end, reads, ready, within};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::syntax::SyntaxKind as K;
use opentide_parse::CompletedMarker;
#[cfg(verus_keep_ghost)]
use opentide_parse::{Tok, group_follows};
use vstd::prelude::*;

use graph::{
    graph_mark_components, graph_match_operator, graph_shortest_paths_operator, graph_to_table,
    make_graph,
};
use rows::{
    as_operator, count_operator, distinct_operator, evaluate_operator, extend, keyword_operator,
    predicate, project, project_away_keep, project_rename, project_reorder,
    sample_distinct_operator, serialize_operator, sort_operator, summarize, take_limit,
    top_hitters_operator, top_operator, unknown_operator,
};
use shapes::{
    facet, fork_operator, make_series, mv_apply, mv_expand, parse_kv, parse_operator, partition,
    reduce, render_operator, scan,
};
pub(crate) use shared::Item;
#[cfg(verus_keep_ghost)]
pub(crate) use shared::Values;
use shared::list;
pub(super) use sources::after_qualified_table;
use sources::{
    call_or_qualified_table, datatable, externaldata, find_rest, join, print_operator,
    range_operator, search_operator, search_source, table_name, union_operator,
};
#[cfg(test)]
pub(super) use sources::{is_cluster, is_scope};

/// `source | operator | operator`
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::table(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 31nat,
)]
pub(super) fn tabular_expression(p: &mut P<'_>) {
    let m = p.start();
    if p.enter() {
        let s = p.start();
        source(p);
        p.done(s, K::TABULAR_SOURCE);
        proof! { lemma_table(old(p)@.toks, old(p)@.pos); }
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
    decreases old(p)@.left(), 0nat,
)]
pub(super) fn stages(p: &mut P<'_>) {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, g::stages(old(p)@.toks, old(p)@.pos), g::stages(p@.toks, p@.pos)),
            p@.left() <= old(p)@.left(),
        ensures
            ready(*p),
            within(p@, old(p)@, g::stages(old(p)@.toks, old(p)@.pos), Some(p@.pos)),
        decreases p@.left(),
    ))]
    loop {
        proof! { lemma_stages(p@.toks, p@.pos); }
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
    decreases old(p)@.left(), 33nat,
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
    decreases old(p)@.left(), if old(p)@.live() {
        29nat
    } else {
        32nat
    },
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
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::subquery(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 31nat,
)]
fn subquery(p: &mut P<'_>) {
    let m = p.start();
    if p.enter() {
        proof_decl! {
            let ghost begun = p@;
            let ghost whole = g::subquery(old(p)@.toks, old(p)@.pos);
        }
        proof! { lemma_subquery(old(p)@.toks, old(p)@.pos); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                begun.toks == p@.toks,
                begun.left() <= old(p)@.left(),
            invariant_except_break
                ready(*p),
                p@.left() <= begun.left(),
                within(p@, begun, whole, match g::stage(p@.toks, p@.pos) {
                    Some(e) => if g::ahead(p@.toks, p@.pos, e) {
                        g::stages(p@.toks, e)
                    } else {
                        None
                    },
                    None => None,
                }),
            ensures
                ready(*p),
                reads(p@, begun, whole),
            decreases p@.left(),
        ))]
        loop {
            operator(p);
            proof! { lemma_stages(p@.toks, p@.pos); }
            if !p.at(K::PIPE) {
                break;
            }
            p.bump();
        }
        p.exit();
    }
    p.done(m, K::SUBQUERY);
}

/// Whether the `range` at the front starts a table. `range` alone is a name to
/// Kusto: `range | take 1`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == g::range_starts(p@.toks, p@.pos),
)]
fn range_starts(p: &P<'_>) -> bool {
    proof! { p.0.lemma_length(); }
    let next = p.nth(1);
    !matches!(
        next,
        K::L_PAREN | K::PIPE | K::SEMICOLON | K::R_PAREN | K::R_BRACE | K::WHERE_KW | K::EOF
    ) && (!matches!(next, K::ON_KW) || matches!(p.nth(2), K::FROM_KW))
}

/// A table, a call, a parenthesised pipeline, or a source operator.
/// Also what a `join` or `lookup` reads on its right, but the operator.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::source(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 30nat,
)]
fn source(p: &mut P<'_>) {
    proof! {
        reveal(g::source);
        p.0.lemma_length();
    }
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
        K::RANGE_KW if range_starts(p) => range_operator(p),
        K::MATERIALIZE_KW => {
            p.error(MATERIALIZE_OUTSIDE_LET);
            materialize_call(p);
        }
        K::SEARCH_KW | K::FIND_KW => search_source(p),
        _ if p.call_at(0) => call_or_qualified_table(p, false),
        _ => table_name(p, !matches!(next, K::ON_KW)),
    }
}

/// Whether the source is an expression (`2 * 3`, `-1`, `"x"`, `T + 1`,
/// `T.a`, `f(1) + 1`): Kusto reads any expression as a query. A literal or a
/// sign starts one; a name, a call or a group is one only when an operator, a
/// `.` or a test follows it (`T`, `f(1)`, `(T)` and `database("d").T` stay
/// tables), and a
/// source keyword (`search *`, `find in (T)`, `print`) never is.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == g::scalar_source(p@.toks, p@.pos),
)]
fn at_scalar_source(p: &P<'_>) -> bool {
    proof! {
        p.0.lemma_length();
    }
    match p.current() {
        K::STRING
        | K::NUMBER
        | K::TIMESPAN
        | K::TYPED_LITERAL
        | K::BOOLEAN
        | K::NULL_KW
        | K::MINUS
        | K::PLUS => true,
        K::DYNAMIC_KW | K::TOSCALAR_KW => matches!(p.nth(1), K::L_PAREN),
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
            let after = if matches!(p.nth(named), K::L_PAREN) {
                p.after_group(named)
            } else {
                named
            };
            // `T.a`; after a call, a `.` is a scope's table
            // (`database("d").T`), or an error (`DATABASE("d").T`).
            p.value_goes_on(after) && (after == named || !matches!(p.nth(after), K::DOT))
        }
        // `(a) + 1`, though `(a)` alone is a table.
        K::L_PAREN => p.value_goes_on(p.after_group(0)),
        _ => false,
    }
}

/// One operator after a pipe.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::stage(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 30nat,
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn operator(p: &mut P<'_>) {
    match p.current() {
        // These two are nodes of their own, not wrapped.
        K::UNION_KW => {
            proof! { reveal(g::stage); }
            union_operator(p);
        }
        K::RANGE_KW => {
            proof! { reveal(g::stage); }
            range_operator(p);
        }
        K::WHERE_KW
        | K::FILTER_KW
        | K::PROJECT_KW
        | K::PROJECT_AWAY_KW
        | K::PROJECT_KEEP_KW
        | K::PROJECT_REORDER_KW
        | K::PROJECT_RENAME_KW
        | K::EXTEND_KW
        | K::SUMMARIZE_KW
        | K::JOIN_KW
        | K::LOOKUP_KW
        | K::PARSE_KW
        | K::PARSE_WHERE_KW
        | K::PARSE_KV_KW
        | K::TAKE_KW
        | K::LIMIT_KW => first_operators(p),
        K::TOP_KW
        | K::COUNT_KW
        | K::SORT_KW
        | K::ORDER_KW
        | K::MV_EXPAND_KW
        | K::MVEXPAND_KW
        | K::MV_APPLY_KW
        | K::MAKE_SERIES_KW
        | K::EVALUATE_KW
        | K::DISTINCT_KW
        | K::RENDER_KW
        | K::SERIALIZE_KW
        | K::AS_KW
        | K::TOP_HITTERS_KW
        | K::REDUCE_KW
        | K::TOP_NESTED_KW => second_operators(p),
        K::SAMPLE_DISTINCT_KW
        | K::FORK_KW
        | K::FACET_KW
        | K::PARTITION_KW
        | K::SCAN_KW
        | K::SEARCH_KW => third_operators(p),
        K::MAKE_GRAPH_KW
        | K::GRAPH_MATCH_KW
        | K::GRAPH_SHORTEST_PATHS_KW
        | K::GRAPH_TO_TABLE_KW
        | K::GRAPH_MARK_COMPONENTS_KW
        | K::FIND_KW => fourth_operators(p),
        K::INVOKE_KW | K::GETSCHEMA_KW | K::SAMPLE_KW | K::EXTERNALDATA_KW | K::CONSUME_KW => {
            fifth_operators(p);
        }
        _ => other_operator(p),
    }
}

/// A word that names no operator.
#[verus_spec(
    requires
        ready(*old(p)),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::WHERE_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::FILTER_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::PROJECT_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::PROJECT_AWAY_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::PROJECT_KEEP_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::PROJECT_REORDER_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::PROJECT_RENAME_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::EXTEND_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::SUMMARIZE_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::JOIN_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::LOOKUP_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::PARSE_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::PARSE_WHERE_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::PARSE_KV_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::TAKE_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::LIMIT_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::TOP_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::COUNT_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::SORT_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::ORDER_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::MV_EXPAND_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::MVEXPAND_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::MV_APPLY_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::MAKE_SERIES_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::EVALUATE_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::DISTINCT_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::RENDER_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::SERIALIZE_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::AS_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::TOP_HITTERS_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::REDUCE_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::TOP_NESTED_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::SAMPLE_DISTINCT_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::FORK_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::FACET_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::PARTITION_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::SCAN_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::SEARCH_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::MAKE_GRAPH_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::GRAPH_MATCH_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::GRAPH_SHORTEST_PATHS_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::GRAPH_TO_TABLE_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::GRAPH_MARK_COMPONENTS_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::FIND_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::INVOKE_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::GETSCHEMA_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::SAMPLE_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::EXTERNALDATA_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::CONSUME_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::UNION_KW),
        bad(old(p)@) || !g::on(old(p)@.toks, old(p)@.pos, K::RANGE_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::stage(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn other_operator(p: &mut P<'_>) {
    proof! { reveal(g::stage); }
    let m = p.start();
    let kind = unknown_operator(p);
    p.done(m, kind);
}

// The operators in five groups, `first_operators` to `fifth_operators`: each
// is proved by itself, which keeps the proofs small.

#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::WHERE_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::FILTER_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::PROJECT_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::PROJECT_AWAY_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::PROJECT_KEEP_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::PROJECT_REORDER_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::PROJECT_RENAME_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::EXTEND_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::SUMMARIZE_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::JOIN_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::LOOKUP_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::PARSE_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::PARSE_WHERE_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::PARSE_KV_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::TAKE_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::LIMIT_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::stage(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 29nat,
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn first_operators(p: &mut P<'_>) {
    proof! {
        reveal(g::stage);
        reveal(g::where_);
        reveal(g::project_);
        reveal(g::project_away_);
        reveal(g::project_reorder_);
        reveal(g::project_rename_);
    }
    let m = p.start();
    let kind = match p.current() {
        K::WHERE_KW => predicate(p, K::WHERE_OPERATOR),
        K::FILTER_KW => predicate(p, K::FILTER_OPERATOR),
        K::PROJECT_KW => project(p),
        K::PROJECT_AWAY_KW | K::PROJECT_KEEP_KW => project_away_keep(p),
        K::PROJECT_REORDER_KW => project_reorder(p),
        K::PROJECT_RENAME_KW => project_rename(p),
        K::EXTEND_KW => extend(p),
        K::SUMMARIZE_KW => summarize(p),
        K::JOIN_KW | K::LOOKUP_KW => join(p),
        K::PARSE_KW | K::PARSE_WHERE_KW => parse_operator(p),
        // `parse-kv Message as (Level: string, Host: string)
        // with (pair_delimiter = " ", kv_delimiter = "=")`
        // (https://learn.microsoft.com/kusto/query/parse-kv-operator).
        K::PARSE_KV_KW => parse_kv(p),
        K::TAKE_KW | K::LIMIT_KW => take_limit(p),
        // Reached only where an error is recorded.
        _ => unknown_operator(p),
    };
    p.done(m, kind);
}

#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::TOP_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::COUNT_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::SORT_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::ORDER_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::MV_EXPAND_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::MVEXPAND_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::MV_APPLY_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::MAKE_SERIES_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::EVALUATE_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::DISTINCT_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::RENDER_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::SERIALIZE_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::AS_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::TOP_HITTERS_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::REDUCE_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::TOP_NESTED_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::stage(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 29nat,
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn second_operators(p: &mut P<'_>) {
    proof! {
        reveal(g::stage);
        reveal(g::top_nested_);
    }
    let m = p.start();
    let kind = match p.current() {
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
        // Reached only where an error is recorded.
        _ => unknown_operator(p),
    };
    p.done(m, kind);
}

#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::SAMPLE_DISTINCT_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::FORK_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::FACET_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::PARTITION_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::SCAN_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::SEARCH_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::stage(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 29nat,
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn third_operators(p: &mut P<'_>) {
    proof! { reveal(g::stage); }
    let m = p.start();
    let kind = match p.current() {
        K::SAMPLE_DISTINCT_KW => sample_distinct_operator(p),
        K::FORK_KW => fork_operator(p),
        K::FACET_KW => facet(p),
        K::PARTITION_KW => partition(p),
        K::SCAN_KW => scan(p),
        K::SEARCH_KW => search_operator(p),
        // Reached only where an error is recorded.
        _ => unknown_operator(p),
    };
    p.done(m, kind);
}

#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::MAKE_GRAPH_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::GRAPH_MATCH_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::GRAPH_SHORTEST_PATHS_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::GRAPH_TO_TABLE_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::GRAPH_MARK_COMPONENTS_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::FIND_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::stage(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 29nat,
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn fourth_operators(p: &mut P<'_>) {
    proof! { reveal(g::stage); }
    let m = p.start();
    let kind = match p.current() {
        K::MAKE_GRAPH_KW => make_graph(p),
        K::GRAPH_MATCH_KW => graph_match_operator(p),
        K::GRAPH_SHORTEST_PATHS_KW => graph_shortest_paths_operator(p),
        K::GRAPH_TO_TABLE_KW => graph_to_table(p),
        K::GRAPH_MARK_COMPONENTS_KW => graph_mark_components(p),
        K::FIND_KW => {
            find_rest(p);
            K::FIND_OPERATOR
        }
        // Reached only where an error is recorded.
        _ => unknown_operator(p),
    };
    p.done(m, kind);
}

#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::INVOKE_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::GETSCHEMA_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::SAMPLE_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::EXTERNALDATA_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::CONSUME_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::stage(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 29nat,
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn fifth_operators(p: &mut P<'_>) {
    proof! { reveal(g::stage); }
    let m = p.start();
    let kind = match p.current() {
        K::INVOKE_KW | K::GETSCHEMA_KW | K::SAMPLE_KW | K::EXTERNALDATA_KW | K::CONSUME_KW => {
            keyword_operator(p)
        }
        // Reached only where an error is recorded.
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
    decreases old(p)@.left(), if old(p)@.live() {
        22nat
    } else {
        32nat
    },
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
#[verus_spec(
    requires
        ready(*old(p)),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::DATATABLE_KW) || g::on(old(p)@.toks, old(p)@.pos, K::EXTERNALDATA_KW)
            || g::on(old(p)@.toks, old(p)@.pos, K::EXTERNAL_DATA_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::table_literal(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), if old(p)@.live() {
        4nat
    } else {
        42nat
    },
)]
pub(super) fn tabular_literal(p: &mut P<'_>) {
    proof! { reveal(g::table_literal); }
    if p.at(K::DATATABLE_KW) {
        datatable(p);
    } else {
        externaldata(p);
    }
}

verus! {

broadcast use group_follows;
// The rules that call an opaque rule of their own recursion: Verus unfolds one
// only where that rule is revealed too.

proof fn lemma_table(t: Seq<Tok>, i: int)
    ensures
        g::table(t, i) == (match g::source(t, i) {
            Some(e) => if g::ahead(t, i, e) {
                g::stages(t, e)
            } else {
                None
            },
            None => None,
        }),
{
    reveal(g::source);
}

proof fn lemma_stages(t: Seq<Tok>, i: int)
    ensures
        g::stages(t, i) == (if g::on(t, i, K::PIPE) {
            match g::stage(t, i + 1) {
                Some(e) => if g::ahead(t, i + 1, e) {
                    g::stages(t, e)
                } else {
                    None
                },
                None => None,
            }
        } else {
            Some(i)
        }),
{
    reveal(g::stage);
}

proof fn lemma_subquery(t: Seq<Tok>, i: int)
    ensures
        g::subquery(t, i) == (match g::stage(t, i) {
            Some(e) => if g::ahead(t, i, e) {
                g::stages(t, e)
            } else {
                None
            },
            None => None,
        }),
{
    reveal(g::subquery);
    reveal(g::stage);
}

} // verus!

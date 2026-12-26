//! The graph operators: `make-graph`, `graph-match` and their like.

use super::{
    at_scalar_source,
    shared::{Item, at_named_option, list, named_options, option_after_name, paren_subquery},
    source,
};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::parser::reserved::Place;
use crate::parser::{P, expr};
#[cfg(verus_keep_ghost)]
use crate::parser::{bad, reads, ready};
use crate::syntax::SyntaxKind as K;
use vstd::prelude::*;

/// `graph-mark-components` and its options.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::GRAPH_MARK_COMPONENTS_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::graph_mark_components_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn graph_mark_components(p: &mut P<'_>) -> K {
    proof! { reveal(g::graph_mark_components_); }
    p.bump();
    let names = ["kind", "with_component_id"];
    proof! { assert(names@ =~= seq!["kind", "with_component_id"]); }
    named_options(p, &names);
    K::GRAPH_MARK_COMPONENTS_OPERATOR
}

/// A name for a graph's node, edge or column: a word or a quoted name.
fn graph_name(p: &mut P<'_>) -> bool {
    if p.at(K::QUOTED_IDENT) || p.any_name_at(0) {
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
// unproved(pending #5185)
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::MAKE_GRAPH_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::make_graph_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn make_graph(p: &mut P<'_>) -> K {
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
// unproved(pending #5185)
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::make_graph_node_table(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 39nat,
)]
pub(super) fn make_graph_node_table(p: &mut P<'_>) {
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
pub(super) fn graph_match(p: &mut P<'_>, kind: K, names: &[&str]) -> K {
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

/// `graph-match`, whose one option is `cycles`.
// Trusted until `graph_match` is proved (#5185).
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::GRAPH_MATCH_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::graph_match_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn graph_match_operator(p: &mut P<'_>) -> K {
    graph_match(p, K::GRAPH_MATCH_OPERATOR, &["cycles"])
}

/// `graph-shortest-paths`, which takes `output` too.
// Trusted until `graph_match` is proved (#5185).
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::GRAPH_SHORTEST_PATHS_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::graph_shortest_paths_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn graph_shortest_paths_operator(p: &mut P<'_>) -> K {
    graph_match(p, K::GRAPH_SHORTEST_PATHS_OPERATOR, &["output", "cycles"])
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
            if p.at(K::QUOTED_IDENT) || p.any_name_at(0) {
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
        if p.at(K::QUOTED_IDENT) || p.any_name_at(0) {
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
// unproved(pending #5185)
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::GRAPH_TO_TABLE_KW),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::graph_to_table_(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 28nat,
)]
pub(super) fn graph_to_table(p: &mut P<'_>) -> K {
    p.bump();
    list(p, Item::GraphToTable);
    K::GRAPH_TO_TABLE_OPERATOR
}

// unproved(pending #5185)
#[verus_verify(external_body)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::graph_to_table_item(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 26nat,
)]
pub(super) fn graph_to_table_item(p: &mut P<'_>) {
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

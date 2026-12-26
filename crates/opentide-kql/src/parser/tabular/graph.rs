//! The graph operators: `make-graph`, `graph-match` and their like.

use super::{
    at_scalar_source,
    shared::{Item, at_named_option, list, named_options, option_after_name, paren_subquery},
    source,
};
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::parser::reserved::{self, Place};
use crate::parser::{P, expr};
#[cfg(verus_keep_ghost)]
use crate::parser::{bad, reads, ready, within};
use crate::syntax::SyntaxKind as K;
#[cfg(verus_keep_ghost)]
use opentide_parse::group_follows;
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
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::graph_name(old(p)@.toks, old(p)@.pos)),
)]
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
#[verus_spec(r =>
    requires
        ready(*p),
        n <= 0xffff,
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::arrow_head(p@.toks, p@.pos + n, text@),
)]
fn at_arrow_head(p: &P<'_>, n: usize, text: &str) -> bool {
    matches!(p.nth(n), K::CMP_OP) && reserved::same(p.nth_text(n), text)
}

/// `make-graph a --> b`, with `with Nodes on id` or `with_node_id=id`, and
/// `partitioned-by p (operators)`. The arrow's tokens touch.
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
    proof! { reveal(g::make_graph_); }
    p.bump();
    graph_name(p);
    graph_arrow(p);
    graph_name(p);
    graph_nodes(p);
    graph_partition(p);
    K::MAKE_GRAPH_OPERATOR
}

/// `-->` or `--`, the tokens touching.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::graph_arrow(old(p)@.toks, old(p)@.pos)),
)]
fn graph_arrow(p: &mut P<'_>) {
    let arrow = p.start();
    if p.at(K::MINUS) && matches!(p.nth(1), K::MINUS) && p.touches(0) {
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
}

/// `with Nodes on id, ...` or `with_node_id=id`, or nothing.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::graph_nodes(old(p)@.toks, old(p)@.pos), Some(final(p)@.pos)),
    decreases old(p)@.left(), 27nat,
)]
fn graph_nodes(p: &mut P<'_>) {
    if p.at(K::WITH_KW) {
        let m = p.start();
        p.bump();
        list(p, Item::NodeTable);
        p.done(m, K::MAKE_GRAPH_NODES);
    } else if at_with_node_id(p) {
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
}

/// `partitioned-by p (operators)`, or nothing.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::graph_partition(old(p)@.toks, old(p)@.pos), Some(final(p)@.pos)),
    decreases old(p)@.left(), 27nat,
)]
fn graph_partition(p: &mut P<'_>) {
    proof! { reveal(g::paren_subquery); }
    if reserved::same(p.nth_text(0), "partitioned")
        && matches!(p.nth(1), K::MINUS)
        && matches!(p.nth(2), K::BY_KW)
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
}

/// Whether `with_node_id=` is here.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::named_option(p@.toks, p@.pos, seq!["with_node_id"]),
)]
fn at_with_node_id(p: &P<'_>) -> bool {
    let names = ["with_node_id"];
    proof! { assert(names@ =~= seq!["with_node_id"]); }
    at_named_option(p, &names)
}

/// The partition column: a name, bare, not a reference.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::graph_name(old(p)@.toks, old(p)@.pos)),
)]
fn graph_name_token(p: &mut P<'_>) {
    p.expect_name_at(Place::Listed);
}

/// A table of nodes: what a join takes on its right, but no source operator
/// (`print`, `union`, `range`) and no operator after a value (`T + 1`).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::graph_node_source(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 31nat,
)]
fn graph_node_source(p: &mut P<'_>) {
    proof! { reveal(g::graph_node_source); reveal(g::source); reveal(g::value); }
    let operator = match p.current() {
        K::PRINT_KW | K::UNION_KW | K::SEARCH_KW | K::FIND_KW | K::MATERIALIZE_KW => true,
        K::RANGE_KW => !matches!(p.nth(1), K::ON_KW),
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
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::make_graph_node_table(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 39nat,
)]
pub(super) fn make_graph_node_table(p: &mut P<'_>) {
    proof! { reveal(g::make_graph_node_table); reveal(g::graph_node_source); }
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
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        r == kind,
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::graph_matched(old(p)@.toks, old(p)@.pos + 1, names@)),
    decreases old(p)@.left(), 27nat,
)]
pub(super) fn graph_match(p: &mut P<'_>, kind: K, names: &[&str]) -> K {
    proof! { reveal(g::expr); }
    p.bump();
    named_options(p, names);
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
    proof! { reveal(g::graph_match_); }
    let names = ["cycles"];
    proof! { assert(names@ =~= seq!["cycles"]); }
    graph_match(p, K::GRAPH_MATCH_OPERATOR, &names)
}

/// `graph-shortest-paths`, which takes `output` too.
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
    proof! { reveal(g::graph_shortest_paths_); }
    let names = ["output", "cycles"];
    proof! { assert(names@ =~= seq!["output", "cycles"]); }
    graph_match(p, K::GRAPH_SHORTEST_PATHS_OPERATOR, &names)
}

/// Paths separated by commas.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::graph_pattern(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 14nat,
)]
fn graph_pattern(p: &mut P<'_>) {
    proof_decl! { let ghost whole = g::graph_pattern(old(p)@.toks, old(p)@.pos); }
    let m = p.start();
    proof_decl! { let ghost begun = p@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
        invariant_except_break
            ready(*p),
            within(p@, old(p)@, whole, g::graph_pattern(p@.toks, p@.pos)),
        ensures
            ready(*p),
            reads(p@, old(p)@, whole),
        decreases p@.left(),
    ))]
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
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::graph_path(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 13nat,
)]
fn graph_path(p: &mut P<'_>) {
    proof_decl! { let ghost whole = g::graph_path(old(p)@.toks, old(p)@.pos); }
    let m = p.start();
    let mut any = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            p@.follows(old(p)@),
            p@.level(old(p)@),
        invariant_except_break
            ready(*p),
            !any ==> p@.cut() || p@.pos == old(p)@.pos,
            any ==> p@.cut() || p@.failed() || old(p)@.pos < p@.pos,
            within(p@, old(p)@, whole, if any {
                g::graph_elements(p@.toks, p@.pos)
            } else {
                g::graph_path(p@.toks, p@.pos)
            }),
        ensures
            ready(*p),
            any ==> reads(p@, old(p)@, whole),
            !any ==> bad(old(p)@) || p@.cut() || whole is None,
        decreases p@.left(),
    ))]
    loop {
        if p.at(K::L_PAREN) {
            graph_node(p);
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

/// `(a)`, or `()`, at its `(`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN),
    ensures
        ready(*final(p)),
        final(p)@.left() < old(p)@.left(),
        reads(final(p)@, old(p)@, g::graph_node(old(p)@.toks, old(p)@.pos)),
)]
fn graph_node(p: &mut P<'_>) {
    let n = p.start();
    p.bump();
    if p.at(K::QUOTED_IDENT) || p.any_name_at(0) {
        p.refuse_reserved(Place::Listed);
        expr::name_ref_token(p);
    }
    p.expect(K::R_PAREN);
    p.done(n, K::GRAPH_NODE);
}

/// Where an edge starts: `-[`, `--`, `<-[` or `<--`, the tokens touching.
#[expect(
    clippy::bool_to_int_with_if,
    reason = "the prover has no contract for `usize::from`"
)]
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::edge_starts(p@.toks, p@.pos),
)]
fn at_graph_edge(p: &P<'_>) -> bool {
    let back = at_arrow_head(p, 0, "<");
    let dash: usize = if back { 1 } else { 0 };
    (!back || p.touches(0))
        && matches!(p.nth(dash), K::MINUS)
        && matches!(p.nth(dash + 1), K::L_BRACKET | K::MINUS)
        && p.touches(dash)
}

/// `[label]` and the dash that touches it, from the `[`, to that dash. `false`
/// where the edge ends early, with its error.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        // The `[` stands after its dash.
        0 < old(p)@.pos,
        bad(old(p)@) || g::on(old(p)@.toks, old(p)@.pos, K::L_BRACKET),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        final(p)@.left() < old(p)@.left(),
        !r ==> bad(final(p)@),
        bad(old(p)@) || final(p)@.cut() || if final(p)@.failed() {
            g::edge_closing(old(p)@.toks, old(p)@.pos - 1) is None
        } else {
            g::edge_closing(old(p)@.toks, old(p)@.pos - 1) == Some(final(p)@.pos)
        },
    decreases old(p)@.left(), 11nat,
)]
fn edge_brackets(p: &mut P<'_>) -> bool {
    p.bump();
    edge_label(p);
    if !p.at(K::R_BRACKET) {
        p.expected("`]`");
        return false;
    }
    if matches!(p.nth(1), K::MINUS) && p.touches(0) {
        p.bump();
        true
    } else {
        p.expected("`]-` or `]->`, the tokens together");
        p.bump();
        false
    }
}

/// `e*1..3`: a name and a range, each of them optional.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        within(final(p)@, old(p)@, g::edge_label(old(p)@.toks, old(p)@.pos), Some(final(p)@.pos)),
    decreases old(p)@.left(), 11nat,
)]
fn edge_label(p: &mut P<'_>) {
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
}

/// `-[e]->`, `<-[e*1..3]-`, `-->`, `<--`, `--`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        bad(old(p)@) || g::edge_starts(old(p)@.toks, old(p)@.pos),
    ensures
        ready(*final(p)),
        final(p)@.left() < old(p)@.left(),
        reads(final(p)@, old(p)@, g::graph_edge(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 12nat,
)]
fn graph_edge(p: &mut P<'_>) {
    let m = p.start();
    let back = at_arrow_head(p, 0, "<");
    if back {
        p.bump();
    }
    p.bump();
    let bracketed = p.at(K::L_BRACKET);
    if bracketed && !edge_brackets(p) {
        p.done(m, K::GRAPH_EDGE);
        return;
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
    proof! { reveal(g::graph_to_table_); }
    p.bump();
    list(p, Item::GraphToTable);
    K::GRAPH_TO_TABLE_OPERATOR
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        reads(final(p)@, old(p)@, g::graph_to_table_item(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 26nat,
)]
pub(super) fn graph_to_table_item(p: &mut P<'_>) {
    let nodes = ["with_node_id", "kind"];
    let edges = ["with_source_id", "with_target_id", "kind"];
    proof! {
        assert(nodes@ =~= seq!["with_node_id", "kind"]);
        assert(edges@ =~= seq!["with_source_id", "with_target_id", "kind"]);
    }
    let names: &[&str] = if !p.name_at(0) {
        &[]
    } else if reserved::same(p.nth_text(0), "nodes") {
        &nodes
    } else if reserved::same(p.nth_text(0), "edges") {
        &edges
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
    named_options(p, names);
    p.done(m, K::GRAPH_TO_TABLE_ITEM);
}

#[cfg(verus_keep_ghost)]
verus! {

broadcast use group_follows;

} // verus!

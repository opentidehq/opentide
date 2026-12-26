//! The graph operators. A rule reads its keyword first and takes rank 28;
//! `graph_to_table_item` takes 25, `make_graph_node_table` 39, over a source.
//! The rules of a pattern stand past the keyword, so they take small ranks.

use super::*;
use crate::parser::reserved::Place;
use crate::parser::tabular::Item;

verus! {

/// `"graph-mark-components" (("kind" | "with_component_id") "=" value)*`.
#[verifier::opaque]
pub open spec fn graph_mark_components_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::GRAPH_MARK_COMPONENTS_KW) {
        named_options(t, i + 1, seq!["kind", "with_component_id"])
    } else {
        None
    }
}

// ---- Names
/// `NAME`, bracketed or not and no keyword: a graph's node, edge or column.
pub open spec fn graph_name(t: Seq<Tok>, i: int) -> Option<int> {
    if named(t, i, Place::Listed) {
        Some(past_name(t, i))
    } else {
        None
    }
}

// ---- make-graph
/// Whether the token at `i` is the comparison `head`: the `<` and the `>` of
/// an arrow.
pub open spec fn arrow_head(t: Seq<Tok>, i: int, head: Seq<char>) -> bool {
    on(t, i, K::CMP_OP) && text(t, i) == head
}

/// `"-" "-" ">"?`, the tokens touching: `-->` or `--`.
pub open spec fn graph_arrow(t: Seq<Tok>, i: int) -> Option<int> {
    if on(t, i, K::MINUS) && on(t, i + 1, K::MINUS) && touching(t, i) {
        if arrow_head(t, i + 2, ">"@) && touching(t, i + 1) {
            Some(i + 3)
        } else {
            Some(i + 2)
        }
    } else {
        None
    }
}

/// `("with" node_table ("," node_table)* | "with_node_id" "=" NAME)?`: the
/// column `with_node_id` makes is no literal here, though it may be one in
/// `graph-to-table`.
pub open spec fn graph_nodes(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if on(t, i, K::WITH_KW) {
        items(t, i + 1, Item::NodeTable)
    } else if named_option(t, i, seq!["with_node_id"]) {
        if on(t, i + 2, K::NUMBER) || on(t, i + 2, K::TIMESPAN) || on(t, i + 2, K::STRING) || on(
            t,
            i + 2,
            K::BOOLEAN,
        ) || on(t, i + 2, K::MINUS) || on(t, i + 2, K::PLUS) {
            None
        } else {
            option_after_name(t, i)
        }
    } else {
        Some(i)
    }
}

/// `("partitioned-by" NAME "(" subquery ")")?`, `partitioned-by` written
/// without a space.
pub open spec fn graph_partition(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if text(t, i) == "partitioned"@ && on(t, i + 1, K::MINUS) && on(t, i + 2, K::BY_KW) && touching(
        t,
        i,
    ) && touching(t, i + 1) {
        match graph_name(t, i + 3) {
            Some(e) => if ahead(t, i, e) {
                paren_subquery(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `"make-graph" NAME graph_arrow NAME graph_nodes graph_partition`.
#[verifier::opaque]
pub open spec fn make_graph_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if !on(t, i, K::MAKE_GRAPH_KW) {
        None
    } else {
        match graph_name(t, i + 1) {
            Some(a) => match graph_arrow(t, a) {
                Some(b) => match graph_name(t, b) {
                    Some(c) => if ahead(t, i, c) {
                        match graph_nodes(t, c) {
                            Some(d) => if ahead(t, i, d) {
                                graph_partition(t, d)
                            } else {
                                None
                            },
                            None => None,
                        }
                    } else {
                        None
                    },
                    None => None,
                },
                None => None,
            },
            None => None,
        }
    }
}

/// The table of a graph's nodes: what a join takes on its right, but no source
/// operator (`print`, `union`, `range`, `search`, `find`, `materialize`) and
/// no operator after a value (`T + 1`). `range on` is left to the source.
#[verifier::opaque]
pub open spec fn graph_node_source(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 38nat,
{
    if on(t, i, K::PRINT_KW) || on(t, i, K::UNION_KW) || on(t, i, K::SEARCH_KW) || on(
        t,
        i,
        K::FIND_KW,
    ) || on(t, i, K::MATERIALIZE_KW) || on(t, i, K::RANGE_KW) && !on(t, i + 1, K::ON_KW) {
        None
    } else if scalar_source(t, i) {
        value(t, i)
    } else {
        source(t, i)
    }
}

/// `node_table: graph_node_source "on" NAME`.
#[verifier::opaque]
pub open spec fn make_graph_node_table(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 39nat,
{
    match then(t, graph_node_source(t, i), K::ON_KW) {
        Some(e) => graph_name(t, e),
        None => None,
    }
}

// ---- Patterns
/// `"(" NAME? ")"`.
pub open spec fn graph_node(t: Seq<Tok>, i: int) -> Option<int> {
    if !on(t, i, K::L_PAREN) || reserved(t, i + 1, Place::Listed) {
        None
    } else if any_name(t, i + 1) {
        then(t, Some(past_name(t, i + 1)), K::R_PAREN)
    } else {
        then(t, Some(i + 1), K::R_PAREN)
    }
}

/// Whether an edge starts at `i`: `-[`, `--`, `<-[` or `<--`, the tokens
/// touching.
pub open spec fn edge_starts(t: Seq<Tok>, i: int) -> bool {
    let back = arrow_head(t, i, "<"@);
    let dash = if back {
        i + 1
    } else {
        i
    };
    (!back || touching(t, i)) && on(t, dash, K::MINUS) && (on(t, dash + 1, K::L_BRACKET) || on(
        t,
        dash + 1,
        K::MINUS,
    )) && touching(t, dash)
}

/// `NAME? ("*" signed ".." signed)?`: what the brackets of an edge hold.
pub open spec fn edge_label(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if reserved(t, i, Place::Listed) {
        None
    } else {
        let e = if any_name(t, i) {
            past_name(t, i)
        } else {
            i
        };
        if !on(t, e, K::STAR) {
            Some(e)
        } else {
            match then(t, signed(t, e + 1), K::DOT_DOT) {
                Some(f) => if ahead(t, i, f) {
                    signed(t, f)
                } else {
                    None
                },
                None => None,
            }
        }
    }
}

/// Where the closing dash of an edge is, whose first dash is at `dash`: the
/// next token of `--`, or the one after the `]` of `-[label]-`, which touches
/// it.
pub open spec fn edge_closing(t: Seq<Tok>, dash: int) -> Option<int>
    decreases left(t, dash), 1nat,
{
    if !on(t, dash + 1, K::L_BRACKET) {
        Some(dash + 1)
    } else if dash < 0 {
        None
    } else {
        match edge_label(t, dash + 2) {
            Some(e) => if on(t, e, K::R_BRACKET) && on(t, e + 1, K::MINUS) && touching(t, e) {
                Some(e + 1)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `"<"? "-" ("[" edge_label "]")? "-" ">"?`, where an edge starts: the head
/// `>` touches its dash, and follows a bracketed edge or a bare `--`, so that
/// `<-->` is no arrow.
pub open spec fn graph_edge(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    let back = arrow_head(t, i, "<"@);
    let dash = if back {
        i + 1
    } else {
        i
    };
    match edge_closing(t, dash) {
        Some(c) => if (on(t, dash + 1, K::L_BRACKET) || !back) && arrow_head(t, c + 1, ">"@)
            && touching(t, c) {
            Some(c + 2)
        } else {
            Some(c + 1)
        },
        None => None,
    }
}

/// `(graph_node | graph_edge)*`: Kusto reads any run of them, and checks that
/// they alternate later.
pub open spec fn graph_elements(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 3nat,
{
    if on(t, i, K::L_PAREN) {
        match graph_node(t, i) {
            Some(e) => if ahead(t, i, e) {
                graph_elements(t, e)
            } else {
                None
            },
            None => None,
        }
    } else if edge_starts(t, i) {
        match graph_edge(t, i) {
            Some(e) => if ahead(t, i, e) {
                graph_elements(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `(graph_node | graph_edge)+`.
pub open spec fn graph_path(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 4nat,
{
    if on(t, i, K::L_PAREN) || edge_starts(t, i) {
        graph_elements(t, i)
    } else {
        None
    }
}

/// `graph_path ("," graph_path)*`.
pub open spec fn graph_pattern(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 5nat,
{
    match graph_path(t, i) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
            graph_pattern(t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

// ---- graph-match
/// What `graph-match` and `graph-shortest-paths` take, their options of
/// `names`: `(OPTION "=" value)* graph_pattern ("where" expr)?
/// ("project" assignment_or_expr ("," assignment_or_expr)*)?`.
pub open spec fn graph_matched(t: Seq<Tok>, i: int, names: Seq<&str>) -> Option<int>
    decreases left(t, i), 6nat,
{
    match named_options(t, i, names) {
        Some(e) => if e == i || ahead(t, i, e) {
            match graph_pattern(t, e) {
                Some(f) => if ahead(t, i, f) {
                    let filtered = if on(t, f, K::WHERE_KW) {
                        expr(t, f + 1)
                    } else {
                        Some(f)
                    };
                    match filtered {
                        Some(g) => if ahead(t, i, g) && on(t, g, K::PROJECT_KW) {
                            items(t, g + 1, Item::AssignmentOrExpr)
                        } else {
                            Some(g)
                        },
                        None => None,
                    }
                } else {
                    None
                },
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// `"graph-match" graph_matched`, its one option `cycles`.
#[verifier::opaque]
pub open spec fn graph_match_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::GRAPH_MATCH_KW) {
        graph_matched(t, i + 1, seq!["cycles"])
    } else {
        None
    }
}

/// `"graph-shortest-paths" graph_matched`, which takes `output` too.
#[verifier::opaque]
pub open spec fn graph_shortest_paths_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::GRAPH_SHORTEST_PATHS_KW) {
        graph_matched(t, i + 1, seq!["output", "cycles"])
    } else {
        None
    }
}

// ---- graph-to-table
/// `("as" NAME)? (OPTION "=" value)*`, each option of `names`.
pub open spec fn graph_table_rest(t: Seq<Tok>, i: int, names: Seq<&str>) -> Option<int> {
    let called = if on(t, i, K::AS_KW) {
        graph_name(t, i + 1)
    } else {
        Some(i)
    };
    match called {
        Some(e) => named_options(t, e, names),
        None => None,
    }
}

/// `"nodes" ("as" NAME)? (("with_node_id" | "kind") "=" value)*
/// | "edges" ("as" NAME)? (("with_source_id" | "with_target_id" | "kind") "=" value)*`.
pub open spec fn graph_to_table_item(t: Seq<Tok>, i: int) -> Option<int> {
    if name(t, i) && text(t, i) == "nodes"@ {
        graph_table_rest(t, i + 1, seq!["with_node_id", "kind"])
    } else if name(t, i) && text(t, i) == "edges"@ {
        graph_table_rest(t, i + 1, seq!["with_source_id", "with_target_id", "kind"])
    } else {
        None
    }
}

/// `"graph-to-table" graph_to_table_item ("," graph_to_table_item)*`.
#[verifier::opaque]
pub open spec fn graph_to_table_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::GRAPH_TO_TABLE_KW) {
        items(t, i + 1, Item::GraphToTable)
    } else {
        None
    }
}

} // verus!

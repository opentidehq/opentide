//! The graph operators. A rule reads its keyword first and takes rank 28;
//! `graph_to_table_item` takes 25, `make_graph_node_table` 39, over a source.

use super::*;
use crate::syntax::SyntaxKind as K;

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

// ---- Not stated yet (#5185)
/// `make-graph`.
pub uninterp spec fn make_graph_(t: Seq<Tok>, i: int) -> Option<int>;

/// A table of nodes and its key.
pub uninterp spec fn make_graph_node_table(t: Seq<Tok>, i: int) -> Option<int>;

/// `graph-match`.
pub uninterp spec fn graph_match_(t: Seq<Tok>, i: int) -> Option<int>;

/// `graph-shortest-paths`.
pub uninterp spec fn graph_shortest_paths_(t: Seq<Tok>, i: int) -> Option<int>;

/// `graph-to-table`.
pub uninterp spec fn graph_to_table_(t: Seq<Tok>, i: int) -> Option<int>;

/// A table that `graph-to-table` makes.
pub uninterp spec fn graph_to_table_item(t: Seq<Tok>, i: int) -> Option<int>;

} // verus!

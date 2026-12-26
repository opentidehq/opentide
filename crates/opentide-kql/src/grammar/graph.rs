//! The graph operators. A rule reads its keyword first and takes rank 28;
//! `graph_to_table_item` takes 25, `make_graph_node_table` 39, over a source.

use super::*;

verus! {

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

/// `graph-mark-components`.
pub uninterp spec fn graph_mark_components_(t: Seq<Tok>, i: int) -> Option<int>;

} // verus!

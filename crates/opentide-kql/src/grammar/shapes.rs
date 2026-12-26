//! The operators that reshape a table. A rule reads its keyword first and
//! takes rank 28; an item (`mv_expand_item` …) takes 25.

use super::*;
use crate::parser::tabular::Item;

verus! {

/// `top_nested_clause ("," top_nested_clause)*`, each clause with its keyword.
#[verifier::opaque]
pub open spec fn top_nested_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    items(t, i, Item::TopNested)
}

// ---- Not stated yet (#5185)
/// One level of `top-nested`.
pub uninterp spec fn top_nested_clause(t: Seq<Tok>, i: int) -> Option<int>;

/// `parse`, `parse-where`.
pub uninterp spec fn parse_(t: Seq<Tok>, i: int) -> Option<int>;

/// `parse-kv`.
pub uninterp spec fn parse_kv_(t: Seq<Tok>, i: int) -> Option<int>;

/// `mv-expand`.
pub uninterp spec fn mv_expand_(t: Seq<Tok>, i: int) -> Option<int>;

/// What `mv-expand` expands.
pub uninterp spec fn mv_expand_item(t: Seq<Tok>, i: int) -> Option<int>;

/// `mv-apply`.
pub uninterp spec fn mv_apply_(t: Seq<Tok>, i: int) -> Option<int>;

/// What `mv-apply` expands.
pub uninterp spec fn mv_apply_item(t: Seq<Tok>, i: int) -> Option<int>;

/// `make-series`.
pub uninterp spec fn make_series_(t: Seq<Tok>, i: int) -> Option<int>;

/// An aggregate of `make-series`.
pub uninterp spec fn series_aggregate(t: Seq<Tok>, i: int) -> Option<int>;

/// `render`.
pub uninterp spec fn render_(t: Seq<Tok>, i: int) -> Option<int>;

/// `fork`.
pub uninterp spec fn fork_(t: Seq<Tok>, i: int) -> Option<int>;

/// `facet`.
pub uninterp spec fn facet_(t: Seq<Tok>, i: int) -> Option<int>;

/// `partition`.
pub uninterp spec fn partition_(t: Seq<Tok>, i: int) -> Option<int>;

/// `scan`.
pub uninterp spec fn scan_(t: Seq<Tok>, i: int) -> Option<int>;

/// `reduce`.
pub uninterp spec fn reduce_(t: Seq<Tok>, i: int) -> Option<int>;

} // verus!

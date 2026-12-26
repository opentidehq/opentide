//! The operators on rows and columns. A rule reads its keyword first and
//! takes rank 28; `distinct_item` takes 25.

use super::*;
use crate::parser::tabular::Item;

verus! {

/// `("where" | "filter") expr`.
#[verifier::opaque]
pub open spec fn where_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::WHERE_KW) || on(t, i, K::FILTER_KW) {
        expr(t, i + 1)
    } else {
        None
    }
}

/// `"project" assignment_or_expr ("," assignment_or_expr)*`.
#[verifier::opaque]
pub open spec fn project_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::PROJECT_KW) {
        items(t, i + 1, Item::AssignmentOrExpr)
    } else {
        None
    }
}

/// `("project-away" | "project-keep") column_ref ("," column_ref)*`.
#[verifier::opaque]
pub open spec fn project_away_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::PROJECT_AWAY_KW) || on(t, i, K::PROJECT_KEEP_KW) {
        items(t, i + 1, Item::ColumnRef)
    } else {
        None
    }
}

/// `"project-reorder" reorder_item ("," reorder_item)*`.
#[verifier::opaque]
pub open spec fn project_reorder_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::PROJECT_REORDER_KW) {
        items(t, i + 1, Item::Reorder)
    } else {
        None
    }
}

/// `"project-rename" rename_item ("," rename_item)*`.
#[verifier::opaque]
pub open spec fn project_rename_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::PROJECT_RENAME_KW) {
        items(t, i + 1, Item::Rename)
    } else {
        None
    }
}

/// The operators that one function reads: `invoke`, `getschema`, `sample` and
/// `consume`. `externaldata` starts a query, and is no operator. Each of the
/// four rules is at this one's position, so it takes rank 27.
#[verifier::opaque]
pub open spec fn keyword_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::INVOKE_KW) {
        invoke_(t, i)
    } else if on(t, i, K::GETSCHEMA_KW) {
        getschema_(t, i)
    } else if on(t, i, K::SAMPLE_KW) {
        sample_(t, i)
    } else if on(t, i, K::CONSUME_KW) {
        consume_(t, i)
    } else {
        None
    }
}

// ---- Not stated yet (#5185)
/// `extend`.
pub uninterp spec fn extend_(t: Seq<Tok>, i: int) -> Option<int>;

/// `summarize`.
pub uninterp spec fn summarize_(t: Seq<Tok>, i: int) -> Option<int>;

/// `take`, `limit`.
pub uninterp spec fn take_(t: Seq<Tok>, i: int) -> Option<int>;

/// `top`.
pub uninterp spec fn top_(t: Seq<Tok>, i: int) -> Option<int>;

/// `count`.
pub uninterp spec fn count_(t: Seq<Tok>, i: int) -> Option<int>;

/// `sort`, `order`.
pub uninterp spec fn sort_(t: Seq<Tok>, i: int) -> Option<int>;

/// `distinct`.
pub uninterp spec fn distinct_(t: Seq<Tok>, i: int) -> Option<int>;

/// A column of `distinct`, or `*`.
pub uninterp spec fn distinct_item(t: Seq<Tok>, i: int) -> Option<int>;

/// `serialize`.
pub uninterp spec fn serialize_(t: Seq<Tok>, i: int) -> Option<int>;

/// `as`.
pub uninterp spec fn as_(t: Seq<Tok>, i: int) -> Option<int>;

/// `sample-distinct`.
pub uninterp spec fn sample_distinct_(t: Seq<Tok>, i: int) -> Option<int>;

/// `top-hitters`.
pub uninterp spec fn top_hitters_(t: Seq<Tok>, i: int) -> Option<int>;

/// `evaluate`.
pub uninterp spec fn evaluate_(t: Seq<Tok>, i: int) -> Option<int>;

/// An operator the grammar does not know, or none at all.
pub uninterp spec fn unknown_(t: Seq<Tok>, i: int) -> Option<int>;

/// `invoke`.
pub uninterp spec fn invoke_(t: Seq<Tok>, i: int) -> Option<int>;

/// `getschema`.
pub uninterp spec fn getschema_(t: Seq<Tok>, i: int) -> Option<int>;

/// `sample`.
pub uninterp spec fn sample_(t: Seq<Tok>, i: int) -> Option<int>;

/// `consume`.
pub uninterp spec fn consume_(t: Seq<Tok>, i: int) -> Option<int>;

} // verus!

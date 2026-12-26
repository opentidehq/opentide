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

/// `"extend" assignment_or_expr ("," assignment_or_expr)*`.
#[verifier::opaque]
pub open spec fn extend_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::EXTEND_KW) {
        items(t, i + 1, Item::AssignmentOrExpr)
    } else {
        None
    }
}

/// `("take" | "limit") hint_option* expr`: the count is any expression (`take -1`,
/// `take toint(n)`).
#[verifier::opaque]
pub open spec fn take_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::TAKE_KW) || on(t, i, K::LIMIT_KW) {
        match hint_options(t, i + 1) {
            Some(e) => if ahead(t, i, e) {
                expr(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// `("sort" | "order") hint_option* "by" sort_item ("," sort_item)*`.
#[verifier::opaque]
pub open spec fn sort_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::SORT_KW) || on(t, i, K::ORDER_KW) {
        match then(t, hint_options(t, i + 1), K::BY_KW) {
            Some(e) => if ahead(t, i, e) {
                items(t, e, Item::Sort)
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// `"distinct" hint_option* distinct_item ("," distinct_item)*`.
#[verifier::opaque]
pub open spec fn distinct_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::DISTINCT_KW) {
        match hint_options(t, i + 1) {
            Some(e) => if ahead(t, i, e) {
                items(t, e, Item::Distinct)
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// `"*" | assignment_or_expr`: every column, or one.
#[verifier::opaque]
pub open spec fn distinct_item(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 25nat,
{
    if on(t, i, K::STAR) {
        Some(i + 1)
    } else {
        assignment_or_expr(t, i)
    }
}

/// `"sample-distinct" hint_option* expr "of" expr`.
#[verifier::opaque]
pub open spec fn sample_distinct_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::SAMPLE_DISTINCT_KW) {
        match hint_options(t, i + 1) {
            Some(e) => if ahead(t, i, e) {
                match then(t, expr(t, e), K::OF_KW) {
                    Some(f) => if ahead(t, i, f) {
                        expr(t, f)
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
    } else {
        None
    }
}

/// `"top-hitters" expr "of" expr ("by" expr)?`: it takes no hint.
#[verifier::opaque]
pub open spec fn top_hitters_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::TOP_HITTERS_KW) {
        match then(t, expr(t, i + 1), K::OF_KW) {
            Some(e) => if ahead(t, i, e) {
                match expr(t, e) {
                    Some(f) => if ahead(t, i, f) && on(t, f, K::BY_KW) {
                        expr(t, f + 1)
                    } else {
                        Some(f)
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
    }
}

/// `"top" hint_option* expr "by" sort_item`: one sort key, and the count is not
/// left out (`top by x`).
#[verifier::opaque]
pub open spec fn top_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::TOP_KW) {
        match hint_options(t, i + 1) {
            Some(e) => if ahead(t, i, e) {
                if on(t, e, K::BY_KW) {
                    None
                } else {
                    match then(t, expr(t, e), K::BY_KW) {
                        Some(f) => if ahead(t, i, f) {
                            sort_item(t, f)
                        } else {
                            None
                        },
                        None => None,
                    }
                }
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

// ---- Not stated yet (#5185)
/// `summarize`.
pub uninterp spec fn summarize_(t: Seq<Tok>, i: int) -> Option<int>;

/// `count`.
pub uninterp spec fn count_(t: Seq<Tok>, i: int) -> Option<int>;

/// `serialize`.
pub uninterp spec fn serialize_(t: Seq<Tok>, i: int) -> Option<int>;

/// `as`.
pub uninterp spec fn as_(t: Seq<Tok>, i: int) -> Option<int>;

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

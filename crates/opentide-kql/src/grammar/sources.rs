//! Where a table comes from, and the operators that bring one in. A rule reads
//! its keyword first. Ranks: an operator 28, `datatable_` and `externaldata_`
//! 2 (an argument holds them), `qualified_table` 8 (a list of `union` holds it
//! at its own position), an item (`union_leg` …) 25.

use super::*;
use crate::parser::tabular::Item;

verus! {

// ---- Table names
/// The two words of operators that Kusto takes for a table where they start a
/// query, though it keeps them elsewhere.
pub open spec fn starting_word(word: Seq<char>) -> bool {
    word == "project"@ || word == "__executeAndCache"@
}

/// `table_name: NAME`, bracketed or not; `starts` when it starts a query, and
/// is no operand (`union T`, `join T`).
pub open spec fn table_name(t: Seq<Tok>, i: int, starts: bool) -> Option<int> {
    if on(t, i, K::QUOTED_IDENT) || open_name(t, i) {
        Some(past_name(t, i))
    } else if name(t, i) && (starts && starting_word(text(t, i)) || !reserved(t, i, Place::Read)) {
        Some(i + 1)
    } else {
        None
    }
}

/// `table_pattern: NAME | (word | "*") (word | NUMBER | TIMESPAN | "*")*`, the
/// parts touching each other, as a union and a search's `in` list take a table
/// (`Sec*`, `*Events`, `*`). A single part is a name.
pub open spec fn table_run(t: Seq<Tok>, i: int) -> Option<int> {
    if (name(t, i) || on(t, i, K::STAR)) && !pattern_refused(t, i, Place::Read) {
        Some(glued(t, i + 1))
    } else {
        None
    }
}

// ---- A first row of one's own
/// `"print" assignment_or_expr ("," assignment_or_expr)*`.
#[verifier::opaque]
pub open spec fn print_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::PRINT_KW) {
        items(t, i + 1, Item::AssignmentOrExpr)
    } else {
        None
    }
}

/// `"range" NAME "from" expr "to" expr "step" expr`.
#[verifier::opaque]
pub open spec fn range_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    let column = if on(t, i, K::RANGE_KW) && named(t, i + 1, Place::Listed) {
        Some(past_name(t, i + 1))
    } else {
        None
    };
    match then(t, column, K::FROM_KW) {
        Some(a) => if ahead(t, i, a) {
            match then(t, expr(t, a), K::TO_KW) {
                Some(b) => if ahead(t, i, b) {
                    match then(t, expr(t, b), K::STEP_KW) {
                        Some(c) => if ahead(t, i, c) {
                            expr(t, c)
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
        },
        None => None,
    }
}

// ---- Not stated yet (#5185)
/// A call, or a table in another scope; a pattern of one only where
/// `patterns`.
pub uninterp spec fn qualified_table(t: Seq<Tok>, i: int, patterns: bool) -> Option<int>;

/// `union`.
pub uninterp spec fn union_(t: Seq<Tok>, i: int) -> Option<int>;

/// A table of `union`.
pub uninterp spec fn union_leg(t: Seq<Tok>, i: int) -> Option<int>;

/// `join`, `lookup`.
pub uninterp spec fn join_(t: Seq<Tok>, i: int) -> Option<int>;

/// `datatable`.
pub uninterp spec fn datatable_(t: Seq<Tok>, i: int) -> Option<int>;

/// `externaldata`.
pub uninterp spec fn externaldata_(t: Seq<Tok>, i: int) -> Option<int>;

/// `search`, at the start of a query and after a pipe.
pub uninterp spec fn search_(t: Seq<Tok>, i: int) -> Option<int>;

/// `find`, at the start of a query and after a pipe.
pub uninterp spec fn find_(t: Seq<Tok>, i: int) -> Option<int>;

/// A table of a search's `in` list.
pub uninterp spec fn search_table(t: Seq<Tok>, i: int) -> Option<int>;

/// A column of `find ... project`.
pub uninterp spec fn find_column(t: Seq<Tok>, i: int) -> Option<int>;

} // verus!

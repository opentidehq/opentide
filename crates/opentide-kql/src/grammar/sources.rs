//! Where a table comes from, and the operators that bring one in. A rule reads
//! its keyword first. Ranks: an operator 28, `datatable_` and `externaldata_`
//! 2 (an argument holds them), `qualified_table` 8 (a list of `union` holds it
//! at its own position), an item (`union_leg` …) 25.

use super::*;

verus! {

// ---- Not stated yet (#5185)
/// A table by name; `starts` when it starts a query, and is no operand.
pub uninterp spec fn table_name(t: Seq<Tok>, i: int, starts: bool) -> Option<int>;

/// A call, or a table in another scope; a pattern of one only where
/// `patterns`.
pub uninterp spec fn qualified_table(t: Seq<Tok>, i: int, patterns: bool) -> Option<int>;

/// `print`.
pub uninterp spec fn print_(t: Seq<Tok>, i: int) -> Option<int>;

/// `range`.
pub uninterp spec fn range_(t: Seq<Tok>, i: int) -> Option<int>;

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

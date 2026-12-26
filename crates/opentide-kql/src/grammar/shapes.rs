//! The operators that reshape a table. A rule reads its keyword first and
//! takes rank 28; an item (`mv_expand_item` …) takes 25.

use super::*;
use crate::parser::reserved::Place;
use crate::parser::tabular::Item;
use crate::syntax::SyntaxKind as K;

verus! {

/// `top_nested_clause ("," top_nested_clause)*`, each clause with its keyword.
#[verifier::opaque]
pub open spec fn top_nested_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    items(t, i, Item::TopNested)
}

// ---- `parse-kv`
/// `"parse-kv" expr "as" "(" columns ")" ("with" "(" option_list? ")")?`, the
/// options those of `parse-kv` alone.
#[verifier::opaque]
pub open spec fn parse_kv_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::PARSE_KV_KW) {
        match expr(t, i + 1) {
            Some(e) => if ahead(t, i, e) && on(t, e, K::AS_KW) {
                match typed_columns(t, e + 1) {
                    Some(c) => with_options(t, c, parse_kv_options()),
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

/// The options of `parse-kv`.
pub open spec fn parse_kv_options() -> Seq<&'static str> {
    seq!["pair_delimiter", "kv_delimiter", "quote", "escape", "greedy", "regex"]
}

// ---- `facet`
/// `"facet" "by" NAME ("," NAME)* ("with" ("(" subquery ")" | stage))?`.
#[verifier::opaque]
pub open spec fn facet_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::FACET_KW) && on(t, i + 1, K::BY_KW) {
        match items(t, i + 2, Item::Ident) {
            Some(e) => if !on(t, e, K::WITH_KW) {
                Some(e)
            } else if !ahead(t, i, e) {
                None
            } else if on(t, e + 1, K::L_PAREN) {
                paren_subquery(t, e + 1)
            } else {
                stage(t, e + 1)
            },
            None => None,
        }
    } else {
        None
    }
}

// ---- `fork`
/// Whether a branch of `fork` has a name at `i`: `name =`.
pub open spec fn branch_named(t: Seq<Tok>, i: int) -> bool {
    any_name(t, i) && on(t, past_name(t, i), K::EQ)
}

/// `fork_branch: (NAME "=")? "(" subquery ")"`.
#[verifier::opaque]
pub open spec fn fork_branch(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 33nat,
{
    if !branch_named(t, i) {
        paren_subquery(t, i)
    } else if reserved(t, i, Place::Listed) || !ahead(t, i, past_name(t, i)) {
        None
    } else {
        paren_subquery(t, past_name(t, i) + 1)
    }
}

/// `fork_branches: fork_branch more_branches`.
#[verifier::opaque]
pub open spec fn fork_branches(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 34nat,
{
    match fork_branch(t, i) {
        Some(e) => if ahead(t, i, e) {
            more_branches(t, e)
        } else {
            None
        },
        None => None,
    }
}

/// `more_branches: fork_branches?`: another comes where a `(` or a name and
/// its `=` do.
pub open spec fn more_branches(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 35nat,
{
    if on(t, i, K::L_PAREN) || branch_named(t, i) {
        fork_branches(t, i)
    } else {
        Some(i)
    }
}

/// `"fork" fork_branch+`.
#[verifier::opaque]
pub open spec fn fork_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::FORK_KW) {
        fork_branches(t, i + 1)
    } else {
        None
    }
}

// ---- `reduce`
/// `"reduce" ("kind" "=" value)* "by" expr ("with" reduce_options?)?`
#[verifier::opaque]
pub open spec fn reduce_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::REDUCE_KW) {
        match then(t, named_options(t, i + 1, seq!["kind"]), K::BY_KW) {
            Some(b) => if ahead(t, i, b) {
                match expr(t, b) {
                    Some(e) => if on(t, e, K::WITH_KW) {
                        reduce_with(t, e + 1)
                    } else {
                        Some(e)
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

/// What follows `with` in `reduce`: a list of its options where a `name =`
/// comes, and else nothing, which Kusto accepts.
pub open spec fn reduce_with(t: Seq<Tok>, i: int) -> Option<int> {
    if name(t, i) && on(t, i + 1, K::EQ) {
        option_list(t, i, reduce_options())
    } else {
        Some(i)
    }
}

/// The options of `reduce ... with`.
pub open spec fn reduce_options() -> Seq<&'static str> {
    seq!["kind", "threshold", "characters"]
}

// ---- Not stated yet (#5185)
/// One level of `top-nested`.
pub uninterp spec fn top_nested_clause(t: Seq<Tok>, i: int) -> Option<int>;

/// `parse`, `parse-where`.
pub uninterp spec fn parse_(t: Seq<Tok>, i: int) -> Option<int>;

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

/// `partition`.
pub uninterp spec fn partition_(t: Seq<Tok>, i: int) -> Option<int>;

/// `scan`.
pub uninterp spec fn scan_(t: Seq<Tok>, i: int) -> Option<int>;

} // verus!

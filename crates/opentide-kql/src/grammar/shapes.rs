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

// ---- `mv-expand` and `mv-apply`
/// `("mv-expand" | "mvexpand") mv_option* mv_expand_item ("," mv_expand_item)* ("limit" expr)?`
#[verifier::opaque]
pub open spec fn mv_expand_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::MV_EXPAND_KW) || on(t, i, K::MVEXPAND_KW) {
        match mv_options(t, i + 1) {
            Some(o) => if ahead(t, i, o) {
                match items(t, o, Item::MvExpand) {
                    Some(e) => if ahead(t, i, e) {
                        mv_limit(t, e)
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

/// `"mv-apply" mv_option* mv_apply_item ("," mv_apply_item)* ("limit" expr)?
/// "on" "(" subquery ")"`. A first item `on` is the clause, its items missing.
#[verifier::opaque]
pub open spec fn mv_apply_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::MV_APPLY_KW) {
        match mv_options(t, i + 1) {
            Some(o) => if !ahead(t, i, o) || !on(t, o + 1, K::EQ) && own_word_refused(
                t,
                o,
                seq![K::ON_KW],
            ) {
                None
            } else {
                match items(t, o, Item::MvApply) {
                    Some(e) => if ahead(t, i, e) {
                        match then(t, mv_limit(t, e), K::ON_KW) {
                            Some(s) => if ahead(t, i, s) {
                                paren_subquery(t, s)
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
            },
            None => None,
        }
    } else {
        None
    }
}

/// `("limit" expr)?`.
pub open spec fn mv_limit(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if on(t, i, K::LIMIT_KW) {
        expr(t, i + 1)
    } else {
        Some(i)
    }
}

/// `mv_expand_item: mv_item`, its first word neither `limit` nor `to`.
#[verifier::opaque]
pub open spec fn mv_expand_item(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 25nat,
{
    if own_word_refused(t, i, seq![K::LIMIT_KW, K::TO_KW]) {
        None
    } else {
        mv_item(t, i)
    }
}

/// The same after `mv-apply`, where `limit = ...` names a column too.
#[verifier::opaque]
pub open spec fn mv_apply_item(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 25nat,
{
    if !(on(t, i, K::LIMIT_KW) && on(t, i + 1, K::EQ)) && own_word_refused(
        t,
        i,
        seq![K::LIMIT_KW, K::TO_KW],
    ) {
        None
    } else {
        mv_item(t, i)
    }
}

/// `mv_item: (assignment | expr) ("to" "typeof" "(" typeof_name ")")?`.
pub open spec fn mv_item(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 24nat, 1nat,
{
    match assignment_or_expr(t, i) {
        Some(e) => if !on(t, e, K::TO_KW) {
            Some(e)
        } else if on(t, e + 1, K::TYPEOF_KW) && on(t, e + 2, K::L_PAREN) {
            then(t, typeof_name(t, e + 3), K::R_PAREN)
        } else {
            None
        },
        None => None,
    }
}

// ---- `partition`
/// `"partition" hint_option* "by" NAME partition_rest`
#[verifier::opaque]
pub open spec fn partition_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::PARTITION_KW) {
        match then(t, hint_options(t, i + 1), K::BY_KW) {
            Some(n) => if ahead(t, i, n) && named(t, n, Place::Read) {
                partition_rest(t, past_name(t, n))
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// `partition_rest: ("in" partition_keys)? partition_body`
#[verifier::opaque]
pub open spec fn partition_rest(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 34nat,
{
    if !on(t, i, K::IN_KW) {
        partition_body(t, i)
    } else {
        match partition_keys(t, i + 1) {
            Some(b) => if ahead(t, i, b) {
                partition_body(t, b)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `partition_keys: dynamic | table_call`, the keys to partition by: a list,
/// or a call that returns them.
pub open spec fn partition_keys(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 8nat,
{
    if on(t, i, K::DYNAMIC_KW) && on(t, i + 1, K::L_PAREN) {
        dynamic(t, i)
    } else if any_name(t, i) && on(t, past_name(t, i), K::L_PAREN) {
        table_call(t, i, false)
    } else {
        None
    }
}

/// `partition_body: "{" tabular "}" | "(" subquery ")"`: a table of its own,
/// or operators alone.
pub open spec fn partition_body(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 33nat,
{
    if on(t, i, K::L_BRACE) {
        then(t, table(t, i + 1), K::R_BRACE)
    } else {
        paren_subquery(t, i)
    }
}

// ---- `parse`, `parse-where`
/// `("parse" | "parse-where") option* expr "with" parse_piece+`
#[verifier::opaque]
pub open spec fn parse_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::PARSE_KW) || on(t, i, K::PARSE_WHERE_KW) {
        match options(t, i + 1) {
            Some(o) => if ahead(t, i, o) {
                match then(t, expr(t, o), K::WITH_KW) {
                    Some(w) => if ahead(t, i, w) {
                        parse_pieces(t, w)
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

/// `parse_pieces: parse_piece parse_pieces?`: another comes where a string,
/// a `*` or a name does.
#[verifier::opaque]
pub open spec fn parse_pieces(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    match parse_piece(t, i) {
        Some(e) => if !ahead(t, i, e) {
            None
        } else if parse_piece_starts(t, e) {
            parse_pieces(t, e)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// Whether a piece of a pattern starts at `i`.
pub open spec fn parse_piece_starts(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::STRING) || on(t, i, K::STAR) || any_name(t, i)
}

/// `parse_piece: STRING | "*" | NAME (":" type)?`: one string, not a run of
/// them, and a name that an assignment may give.
pub open spec fn parse_piece(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if on(t, i, K::STRING) || on(t, i, K::STAR) {
        Some(i + 1)
    } else if !named(t, i, Place::Declared) {
        None
    } else if on(t, past_name(t, i), K::COLON) {
        type_(t, past_name(t, i) + 1)
    } else {
        Some(past_name(t, i))
    }
}

// ---- Not stated yet (#5185)
/// One level of `top-nested`.
pub uninterp spec fn top_nested_clause(t: Seq<Tok>, i: int) -> Option<int>;

/// `make-series`.
pub uninterp spec fn make_series_(t: Seq<Tok>, i: int) -> Option<int>;

/// An aggregate of `make-series`.
pub uninterp spec fn series_aggregate(t: Seq<Tok>, i: int) -> Option<int>;

/// `render`.
pub uninterp spec fn render_(t: Seq<Tok>, i: int) -> Option<int>;

/// `scan`.
pub uninterp spec fn scan_(t: Seq<Tok>, i: int) -> Option<int>;

} // verus!

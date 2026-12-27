//! The operators on rows and columns. A rule reads its keyword first and
//! takes rank 28; `distinct_item` takes 25.

use super::*;
use crate::parser::reserved::Place;
use crate::parser::tabular::{Item, Values};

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

/// `"summarize" hint_option* (assignment_or_expr ("," assignment_or_expr)*)?
/// ("by" assignment_or_expr ("," assignment_or_expr)*)?`: the aggregates are
/// there when an expression starts where they stand, and `by` is no start.
#[verifier::opaque]
pub open spec fn summarize_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::SUMMARIZE_KW) {
        match hint_options(t, i + 1) {
            Some(e) => if ahead(t, i, e) {
                let keys = if !on(t, e, K::BY_KW) && starts_expr(t, e) {
                    items(t, e, Item::AssignmentOrExpr)
                } else {
                    Some(e)
                };
                match keys {
                    Some(f) => if ahead(t, i, f) && on(t, f, K::BY_KW) {
                        items(t, f + 1, Item::AssignmentOrExpr)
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

/// `FIRST(expr)`: whether an expression can start at `i`. A name starts one,
/// whatever word it is. A `*` starts none here: `summarize *` is an error.
pub open spec fn starts_expr(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::BOOLEAN) || on(t, i, K::NULL_KW) || on(t, i, K::DYNAMIC_KW) || on(
        t,
        i,
        K::TOSCALAR_KW,
    ) || on(t, i, K::STRING) || on(t, i, K::NUMBER) || on(t, i, K::TIMESPAN) || on(
        t,
        i,
        K::TYPED_LITERAL,
    ) || on(t, i, K::L_PAREN) || on(t, i, K::MINUS) || on(t, i, K::PLUS) || any_name(t, i)
}

/// `"count" ("as" IDENT)?`: the name a bare word, and no keyword of ours.
/// Kusto takes `matches` and `not` there too: an open difference.
#[verifier::opaque]
pub open spec fn count_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if !on(t, i, K::COUNT_KW) {
        None
    } else if !on(t, i + 1, K::AS_KW) {
        Some(i + 1)
    } else if on(t, i + 2, K::IDENT) && !reserved(t, i + 2, Place::Called) {
        Some(i + 3)
    } else {
        None
    }
}

/// The option words Kusto reads after `serialize`: those of every operator.
pub open spec fn serialize_options() -> Seq<&'static str> {
    seq![
        "__crossCluster",
        "__crossDB",
        "__id",
        "__isFuzzy",
        "__noWithSource",
        "__packedColumn",
        "__sourceColumnIndex",
        "bagexpansion",
        "cycles",
        "decodeblocks",
        "expandoutput",
        "force_remote",
        "isfuzzy",
        "kind",
        "with_itemindex",
        "with_match_id",
        "with_source",
        "with_step_name",
        "withsource",
    ]
}

/// `"serialize" (SERIALIZE_OPTION "=" value)*
/// (assignment_or_expr ("," assignment_or_expr)*)?`: the columns are there
/// when an expression starts where they stand.
#[verifier::opaque]
pub open spec fn serialize_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::SERIALIZE_KW) {
        match named_options(t, i + 1, serialize_options()) {
            Some(e) => if ahead(t, i, e) && starts_expr(t, e) {
                items(t, e, Item::AssignmentOrExpr)
            } else {
                Some(e)
            },
            None => None,
        }
    } else {
        None
    }
}

/// `("hint.materialized" "=" value)*`.
#[verifier::opaque]
pub open spec fn materialized_hints(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if on(t, i, K::HINT_NAME) && text(t, i) == "hint.materialized"@ && on(t, i + 1, K::EQ) {
        match option_after_name(t, i, Values::Free) {
            Some(e) => if ahead(t, i, e) {
                materialized_hints(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `"as" ("hint.materialized" "=" value)* NAME`: the one hint it takes.
#[verifier::opaque]
pub open spec fn as_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::AS_KW) {
        match materialized_hints(t, i + 1) {
            Some(e) => if named(t, e, Place::Listed) {
                Some(past_name(t, e))
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// `"(" ("*" ","?)? column_types? ")"`: the columns a plugin returns, after a
/// `*` for those it is given. Kusto takes `()`, and `(* a: int)` with no comma.
pub open spec fn evaluate_schema(t: Seq<Tok>, i: int) -> Option<int> {
    let columns = if !on(t, i + 1, K::STAR) {
        i + 1
    } else if on(t, i + 2, K::COMMA) {
        i + 3
    } else {
        i + 2
    };
    if !on(t, i, K::L_PAREN) {
        None
    } else if on(t, columns, K::R_PAREN) {
        Some(columns + 1)
    } else {
        then(t, column_types(t, columns), K::R_PAREN)
    }
}

/// `"evaluate" hint_option* NAME "(" arguments ")" (":" evaluate_schema)?`.
#[verifier::opaque]
pub open spec fn evaluate_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::EVALUATE_KW) {
        match hint_options(t, i + 1) {
            Some(e) => if ahead(t, i, e) && call_starts(t, e) && !reserved(t, e, Place::Called) {
                match call(t, e, false) {
                    Some(f) => if on(t, f, K::COLON) {
                        evaluate_schema(t, f + 1)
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

/// `NAME expr?`: a word that names no operator, which a later pass reports.
/// `print` takes its expression.
#[verifier::opaque]
pub open spec fn unknown_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if !name(t, i) {
        None
    } else if on(t, i, K::PRINT_KW) || starts_expr(t, i + 1) {
        expr(t, i + 1)
    } else {
        Some(i + 1)
    }
}

// ---- Calls, as `invoke` and `evaluate` take them
/// Whether a call starts at `i`: a name, bracketed or not, and its `(`.
pub open spec fn call_starts(t: Seq<Tok>, i: int) -> bool {
    any_name(t, i) && on(t, past_name(t, i), K::L_PAREN)
}

/// `("." NAME group)*`: where the calls joined by dots end.
pub open spec fn more_calls(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if !on(t, i, K::DOT) {
        Some(i)
    } else if call_starts(t, i + 1) {
        let e = after_group(t, past_name(t, i + 1));
        if ahead(t, i, e) {
            more_calls(t, e)
        } else {
            None
        }
    } else {
        None
    }
}

/// Whether `NAME group ("." NAME group)*` stands at `i`, and nothing goes on
/// with its value.
pub open spec fn calls_alone(t: Seq<Tok>, i: int) -> bool {
    call_starts(t, i) && match more_calls(t, after_group(t, past_name(t, i))) {
        Some(e) => !goes_on(t, e),
        None => false,
    }
}

/// `"invoke" calls`: calls joined by dots (`f(1)`, `database("d").f()`), and
/// nothing else a value may be. `bool(x)` is one token, a literal, and no call.
#[verifier::opaque]
pub open spec fn invoke_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 27nat,
{
    if on(t, i, K::INVOKE_KW) && calls_alone(t, i + 1) && !(reserved(t, i + 1, Place::Called)
        && !uncallable(text(t, i + 1))) {
        value(t, i + 1)
    } else {
        None
    }
}

/// `"getschema" ("kind" "=" value)?`.
#[verifier::opaque]
pub open spec fn getschema_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 27nat,
{
    if !on(t, i, K::GETSCHEMA_KW) {
        None
    } else if named_option(t, i + 1, seq!["kind"]) {
        option_after_name(t, i + 1, Values::Free)
    } else {
        Some(i + 1)
    }
}

/// `"sample" hint_option* expr`.
#[verifier::opaque]
pub open spec fn sample_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 27nat,
{
    if on(t, i, K::SAMPLE_KW) {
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

/// `("decodeblocks" "=" value | hint_option)*`.
#[verifier::opaque]
pub open spec fn consume_options(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if named_option(t, i, seq!["decodeblocks"]) || known_hint(t, i) {
        match option_after_name(t, i, Values::Free) {
            Some(e) => if ahead(t, i, e) {
                consume_options(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `"consume" ("decodeblocks" "=" value | hint_option)*`.
#[verifier::opaque]
pub open spec fn consume_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 27nat,
{
    if on(t, i, K::CONSUME_KW) {
        consume_options(t, i + 1)
    } else {
        None
    }
}

} // verus!

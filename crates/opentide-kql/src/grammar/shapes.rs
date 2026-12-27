//! The operators that reshape a table. A rule reads its keyword first and
//! takes rank 28; an item (`mv_expand_item` …) takes 25.

use super::*;
use crate::parser::reserved::Place;
use crate::parser::tabular::{Item, Values};
use crate::syntax::SyntaxKind as K;

verus! {

/// `top_nested_clause ("," top_nested_clause)*`, each clause with its keyword.
#[verifier::opaque]
pub open spec fn top_nested_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    items(t, i, Item::TopNested)
}

// ---- `top-nested`
/// `top_nested_clause: "top-nested" expr? "of" assignment_or_expr
/// top_nested_others? top_nested_by`, the `expr` the number of values to keep.
#[verifier::opaque]
pub open spec fn top_nested_clause(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 25nat,
{
    if on(t, i, K::TOP_NESTED_KW) {
        let count = if on(t, i + 1, K::OF_KW) {
            Some(i + 1)
        } else {
            expr(t, i + 1)
        };
        match then(t, count, K::OF_KW) {
            Some(o) => if ahead(t, i, o) {
                match assignment_or_expr(t, o) {
                    Some(e) => if ahead(t, i, e) {
                        match top_nested_others(t, e) {
                            Some(w) => if ahead(t, i, w) {
                                top_nested_by(t, w)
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
    } else {
        None
    }
}

/// `top_nested_others: ("with" "others" "=" expr)?`.
pub open spec fn top_nested_others(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if !on(t, i, K::WITH_KW) {
        Some(i)
    } else if on(t, i + 1, K::OTHERS_KW) && on(t, i + 2, K::EQ) {
        expr(t, i + 3)
    } else {
        None
    }
}

/// `top_nested_by: "by" assignment_or_expr ("asc" | "desc")? nulls`.
pub open spec fn top_nested_by(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if on(t, i, K::BY_KW) {
        match assignment_or_expr(t, i + 1) {
            Some(e) => nulls(
                t,
                if on(t, e, K::ASC_KW) || on(t, e, K::DESC_KW) {
                    e + 1
                } else {
                    e
                },
            ),
            None => None,
        }
    } else {
        None
    }
}

// ---- `make-series`
/// `"make-series" mv_option* series_aggregate ("," series_aggregate)* "on" expr
/// series_axis ("by" assignment_or_expr ("," assignment_or_expr)*)?`.
#[verifier::opaque]
pub open spec fn make_series_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::MAKE_SERIES_KW) {
        match mv_options(t, i + 1) {
            Some(o) => if ahead(t, i, o) {
                match then(t, items(t, o, Item::SeriesAggregate), K::ON_KW) {
                    Some(x) => if ahead(t, i, x) {
                        match expr(t, x) {
                            Some(e) => if ahead(t, i, e) {
                                match series_axis(t, e) {
                                    Some(a) => if !on(t, a, K::BY_KW) {
                                        Some(a)
                                    } else if ahead(t, i, a) {
                                        items(t, a + 1, Item::AssignmentOrExpr)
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
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// `series_axis: "in" "range" "(" arguments ")" | ("from" expr)? ("to" expr)?
/// "step" expr`: the values of the column after `on`.
pub open spec fn series_axis(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 3nat,
{
    if on(t, i, K::IN_KW) {
        if on(t, i + 1, K::RANGE_KW) && on(t, i + 2, K::L_PAREN) {
            call(t, i + 1, false)
        } else {
            None
        }
    } else if on(t, i, K::FROM_KW) {
        match expr(t, i + 1) {
            Some(e) => if ahead(t, i, e) {
                series_to(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        series_to(t, i)
    }
}

/// `("to" expr)? "step" expr`.
pub open spec fn series_to(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    if on(t, i, K::TO_KW) {
        match expr(t, i + 1) {
            Some(e) => if ahead(t, i, e) {
                series_step(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        series_step(t, i)
    }
}

/// `"step" expr`.
pub open spec fn series_step(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if on(t, i, K::STEP_KW) {
        expr(t, i + 1)
    } else {
        None
    }
}

/// `series_aggregate: assignment_or_expr ("default" "=" expr)?`, and no `from`,
/// `in` or `on` of the operator's own where it starts.
#[verifier::opaque]
pub open spec fn series_aggregate(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 25nat,
{
    if own_word_refused(t, i, seq![K::FROM_KW, K::IN_KW, K::ON_KW]) {
        None
    } else {
        match assignment_or_expr(t, i) {
            Some(e) => if !on(t, e, K::DEFAULT_KW) {
                Some(e)
            } else if ahead(t, i, e) && on(t, e + 1, K::EQ) {
                expr(t, e + 2)
            } else {
                None
            },
            None => None,
        }
    }
}

// ---- `scan`
/// `"scan" option* scan_order? scan_partition? scan_declare? scan_with`, the
/// options of any name.
#[verifier::opaque]
pub open spec fn scan_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::SCAN_KW) {
        match options(t, i + 1, Values::Free) {
            Some(o) => if ahead(t, i, o) {
                match scan_order(t, o) {
                    Some(a) => if ahead(t, i, a) {
                        match scan_partition(t, a) {
                            Some(b) => if ahead(t, i, b) {
                                match scan_declare(t, b) {
                                    Some(c) => if ahead(t, i, c) {
                                        scan_with(t, c)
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
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// `scan_order: ("order" "by" sort_item ("," sort_item)*)?`.
pub open spec fn scan_order(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 33nat,
{
    if !on(t, i, K::ORDER_KW) {
        Some(i)
    } else if on(t, i + 1, K::BY_KW) {
        items(t, i + 2, Item::Sort)
    } else {
        None
    }
}

/// `scan_partition: ("partition" "by" expr ("," expr)*)?`.
pub open spec fn scan_partition(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 32nat,
{
    if !on(t, i, K::PARTITION_KW) {
        Some(i)
    } else if on(t, i + 1, K::BY_KW) {
        items(t, i + 2, Item::Expr)
    } else {
        None
    }
}

/// `scan_declare: ("declare" "(" (parameter ("," parameter)*)? ")")?`.
pub open spec fn scan_declare(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 31nat,
{
    if !on(t, i, K::DECLARE_KW) {
        Some(i)
    } else if !on(t, i + 1, K::L_PAREN) {
        None
    } else if on(t, i + 2, K::R_PAREN) {
        Some(i + 3)
    } else {
        then(t, items(t, i + 2, Item::Parameter), K::R_PAREN)
    }
}

/// `scan_with: "with" "(" scan_steps ")"`.
pub open spec fn scan_with(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 30nat,
{
    if on(t, i, K::WITH_KW) && on(t, i + 1, K::L_PAREN) {
        then(t, scan_steps(t, i + 2), K::R_PAREN)
    } else {
        None
    }
}

/// `scan_step scan_step*`: each ends with its own `;`, and no `,` between them.
#[verifier::opaque]
pub open spec fn scan_steps(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 30nat,
{
    match scan_step(t, i) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::STEP_KW) {
            scan_steps(t, e)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `scan_step: "step" NAME "optional"? scan_output? scan_condition`.
#[verifier::opaque]
pub open spec fn scan_step(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 29nat,
{
    if on(t, i, K::STEP_KW) && named(t, i + 1, Place::Declared) {
        let name_end = past_name(t, i + 1);
        match scan_output(
            t,
            if on(t, name_end, K::OPTIONAL_KW) {
                name_end + 1
            } else {
                name_end
            },
        ) {
            Some(c) => if ahead(t, i, c) {
                scan_condition(t, c)
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// `scan_output: ("output" "=" ("all" | "last" | "none"))?`.
pub open spec fn scan_output(t: Seq<Tok>, i: int) -> Option<int> {
    if !on(t, i, K::OUTPUT_KW) {
        Some(i)
    } else if on(t, i + 1, K::EQ) && (on(t, i + 2, K::ALL_KW) || on(t, i + 2, K::LAST_KW) || on(
        t,
        i + 2,
        K::NONE_KW,
    )) {
        Some(i + 3)
    } else {
        None
    }
}

/// `scan_condition: ":" expr ("=>" assignment ("," assignment)*)? ";"`.
pub open spec fn scan_condition(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if on(t, i, K::COLON) {
        match expr(t, i + 1) {
            Some(e) => if !on(t, e, K::FAT_ARROW) {
                then(t, Some(e), K::SEMICOLON)
            } else if ahead(t, i, e) {
                then(t, items(t, e + 1, Item::Assignment), K::SEMICOLON)
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

// ---- `render`
/// `"render" chart render_legacy render_with?`.
#[verifier::opaque]
pub open spec fn render_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::RENDER_KW) && chart_name(t, i + 1) {
        match render_legacy(t, i + 2) {
            Some(e) => if ahead(t, i, e) {
                render_with(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// Whether token `i` is a chart's name: a word that starts with no digit, or
/// `3Dchart`, Kusto's one chart type that does.
pub open spec fn chart_name(t: Seq<Tok>, i: int) -> bool {
    name(t, i) && (!digit_first(text(t, i)) || text(t, i) == "3Dchart"@)
}

/// Whether `text` starts with a digit.
pub open spec fn digit_first(text: Seq<char>) -> bool {
    text.len() > 0 && '0' <= text[0] <= '9'
}

/// The properties that take no `with`: `kind` and `accumulate`, read as an
/// option is.
pub open spec fn legacy_options() -> Seq<&'static str> {
    seq!["kind", "accumulate"]
}

/// The one whose value is a value with its members and indexes.
pub open spec fn legacy_title() -> Seq<&'static str> {
    seq!["title"]
}

/// `render_legacy: (("kind" | "accumulate") "=" option_value | "title" "=" value)*`.
#[verifier::opaque]
pub open spec fn render_legacy(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 27nat,
{
    if named_option(t, i, legacy_options()) {
        match option_after_name(t, i, Values::Free) {
            Some(e) => if ahead(t, i, e) {
                render_legacy(t, e)
            } else {
                None
            },
            None => None,
        }
    } else if named_option(t, i, legacy_title()) {
        match value(t, i + 2) {
            Some(e) => if ahead(t, i, e) {
                render_legacy(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `render_with: "with" "(" (render_property ("," render_property)*)? ")"`, or
/// nothing.
pub open spec fn render_with(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 27nat,
{
    if !on(t, i, K::WITH_KW) {
        Some(i)
    } else if !on(t, i + 1, K::L_PAREN) {
        None
    } else if on(t, i + 2, K::R_PAREN) {
        Some(i + 3)
    } else {
        then(t, render_properties(t, i + 2, false), K::R_PAREN)
    }
}

/// The properties whose value is a column, after which more columns may come.
pub open spec fn column_property(word: Seq<char>) -> bool {
    word == "ycolumns"@ || word == "series"@ || word == "anomalycolumns"@
}

/// The properties of `render`: after a list of columns, one of these names is
/// no column but a property that misses its value.
pub open spec fn render_property_words() -> Seq<&'static str> {
    seq![
        "accumulate",
        "anomalycolumns",
        "legend",
        "series",
        "title",
        "xaxis",
        "xcolumn",
        "xmax",
        "xmin",
        "xtitle",
        "yaxis",
        "ycolumns",
        "ymax",
        "ymin",
        "ysplit",
        "ytitle",
    ]
}

/// The properties whose value is an expression with no operator.
pub open spec fn title_property(word: Seq<char>) -> bool {
    word == "title"@ || word == "xtitle"@ || word == "ytitle"@
}

/// Whether what starts at `i` is no value of a property but a title: a group,
/// a call, or a word that Kusto keeps.
pub open spec fn render_refused(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::L_PAREN) || !on(t, i, K::DYNAMIC_KW) && !on(t, i, K::TYPEOF_KW) && (any_name(t, i)
        && on(t, past_name(t, i), K::L_PAREN) || !on(t, i, K::BOOLEAN) && reserved(
        t,
        i,
        Place::Listed,
    ))
}

/// The properties whose signed value is a number and no timespan.
pub open spec fn bound_property(word: Seq<char>) -> bool {
    word == "ymin"@ || word == "ymax"@
}

/// Whether the sign at `i` stands before a number that a property takes: it
/// touches the number, which is no timespan for a `bound`, and no member or
/// index follows.
pub open spec fn render_signed(t: Seq<Tok>, i: int, bound: bool) -> bool {
    touching(t, i) && (on(t, i + 1, K::NUMBER) || on(t, i + 1, K::TIMESPAN) && !bound) && !(on(
        t,
        i + 2,
        K::DOT,
    ) || on(t, i + 2, K::L_BRACKET) || on(t, i + 2, K::QUOTED_IDENT))
}

/// `render_value: value | ("-" | "+") (NUMBER | TIMESPAN) | primary`: the first
/// for a `title`, the others for any other property.
pub open spec fn render_value(t: Seq<Tok>, i: int, title: bool, bound: bool) -> Option<int>
    decreases left(t, i), 10nat,
{
    if title {
        value(t, i)
    } else if on(t, i, K::MINUS) || on(t, i, K::PLUS) {
        if render_signed(t, i, bound) {
            signed(t, i)
        } else {
            None
        }
    } else if render_refused(t, i) {
        None
    } else {
        primary(t, i)
    }
}

/// `render_property ("," render_property)*`, where
/// `render_property: NAME "=" (column | render_value) | column`: the value is a
/// column for [`column_property`]. A column alone goes on
/// the list of the property before it, so it comes where `listing`: after such a
/// property and its other columns.
#[verifier::opaque]
pub open spec fn render_properties(t: Seq<Tok>, i: int, listing: bool) -> Option<int>
    decreases left(t, i), 26nat,
{
    let property = name(t, i) && on(t, i + 1, K::EQ);
    let columns = if property {
        column_property(text(t, i))
    } else {
        listing
    };
    let end = if property {
        if columns {
            declared_name(t, i + 2)
        } else {
            render_value(t, i + 2, title_property(text(t, i)), bound_property(text(t, i)))
        }
    } else if listing && any_name(t, i) && !among(render_property_words(), text(t, i)) {
        declared_name(t, i)
    } else {
        None
    };
    match end {
        Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
            render_properties(t, e + 1, columns)
        } else {
            Some(e)
        },
        None => None,
    }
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
        match options(t, i + 1, Values::Parse) {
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

/// `parse_piece: STRING | "*" | NAME (":" scalar)?`: one string, not a run of
/// them, and a name that an assignment may give.
pub open spec fn parse_piece(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if on(t, i, K::STRING) || on(t, i, K::STAR) {
        Some(i + 1)
    } else if !named(t, i, Place::Declared) {
        None
    } else if on(t, past_name(t, i), K::COLON) {
        scalar(t, past_name(t, i) + 1)
    } else {
        Some(past_name(t, i))
    }
}

} // verus!

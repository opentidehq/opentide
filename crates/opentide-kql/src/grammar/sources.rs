//! Where a table comes from, and the operators that bring one in. A rule reads
//! its keyword first. Ranks: an operator 28, `datatable_` and `externaldata_`
//! 2 (an argument holds them), `qualified_table` 8 (a list of `union` holds it
//! at its own position), an item (`union_leg` …) 25.

use super::*;
use crate::parser::tabular::{Item, Values};
use opentide_parse::touching;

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

/// `table_pattern: NAME | (word | "*") (word | NUMBER | "*")*`, the
/// parts touching each other, as a union and a search's `in` list take a table
/// (`Sec*`, `*Events`, `*`). A single part is a name.
pub open spec fn table_run(t: Seq<Tok>, i: int) -> Option<int> {
    if (name(t, i) || on(t, i, K::STAR)) && !pattern_refused(t, i, Place::Read) {
        Some(glued(t, i + 1))
    } else {
        None
    }
}

// ---- Tables of another scope
/// Whether `word` is `database`, bracketed or not: what may follow a
/// `cluster(...)`.
pub open spec fn database_name(word: Seq<char>) -> bool {
    unquoted(word) == "database"@
}

/// The table after a scope's `.`: `call | table_run | table_name`, a pattern
/// only where `patterns`.
pub open spec fn scoped_table(t: Seq<Tok>, i: int, patterns: bool) -> Option<int>
    decreases left(t, i), 7nat,
{
    if any_name(t, i) && on(t, past_name(t, i), K::L_PAREN) {
        if reserved(t, i, Place::Called) {
            None
        } else {
            call(t, i, false)
        }
    } else if patterns && (name(t, i) || on(t, i, K::STAR)) {
        table_run(t, i)
    } else {
        table_name(t, i, false)
    }
}

/// `qualified_table: table_call
///   | scope ("." scoped_table)?
///   | "cluster" "(" … ")" "." "database" "(" … ")" "." scoped_table`
///
/// where `scope` is a call of one of Kusto's scope functions, and `table_call`
/// any other call that a table may be. A scope call that no `.` follows is a
/// call, as `cluster("c")` alone is.
#[verifier::opaque]
pub open spec fn qualified_table(t: Seq<Tok>, i: int, patterns: bool) -> Option<int>
    decreases left(t, i), 8nat,
{
    if !scope(t, i) {
        table_call(t, i, on(t, i, K::TYPEOF_KW))
    } else {
        match call(t, i, false) {
            Some(e) => if !on(t, e, K::DOT) {
                Some(e)
            } else if !ahead(t, i, e) {
                None
            } else if !cluster_name(name_text(t, i)) {
                scoped_table(t, e + 1, patterns)
            } else if !(scope(t, e + 1) && database_name(name_text(t, e + 1))) {
                None
            } else {
                match then(t, call(t, e + 1, false), K::DOT) {
                    Some(a) => if ahead(t, i, a) {
                        scoped_table(t, a, patterns)
                    } else {
                        None
                    },
                    None => None,
                }
            },
            None => None,
        }
    }
}

// ---- Many tables
/// `"union" option* union_leg ("," union_leg)*`, the options of any name.
#[verifier::opaque]
pub open spec fn union_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::UNION_KW) {
        match options(t, i + 1, Values::Free) {
            Some(o) => if ahead(t, i, o) {
                items(t, o, Item::UnionLeg)
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// `union_leg: "(" table ")" | qualified_table | table_run | table_name`.
#[verifier::opaque]
pub open spec fn union_leg(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 25nat,
{
    if on(t, i, K::L_PAREN) {
        then(t, table(t, i + 1), K::R_PAREN)
    } else if any_name(t, i) && on(t, past_name(t, i), K::L_PAREN) {
        qualified_table(t, i, true)
    } else if name(t, i) || on(t, i, K::STAR) {
        table_run(t, i)
    } else {
        table_name(t, i, false)
    }
}

/// Whether a source operator starts at `i`: `print`, `union`, `search`, `find`,
/// or a `range` that is no name.
pub open spec fn operator_starts(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::PRINT_KW) || on(t, i, K::UNION_KW) || on(t, i, K::SEARCH_KW) || on(t, i, K::FIND_KW)
        || on(t, i, K::RANGE_KW) && range_starts(t, i)
}

/// `("join" | "lookup") option* source ("where" expr | "on" expr ("," expr)*)`,
/// the `where` of a `join` only. The source is no operator (`print x=1`), which
/// Kusto takes there in parentheses only.
#[verifier::opaque]
pub open spec fn join_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::JOIN_KW) || on(t, i, K::LOOKUP_KW) {
        match options(t, i + 1, Values::Free) {
            Some(o) => if ahead(t, i, o) && !operator_starts(t, o) {
                match source(t, o) {
                    Some(e) => if !ahead(t, i, e) {
                        None
                    } else if on(t, i, K::JOIN_KW) && on(t, e, K::WHERE_KW) {
                        expr(t, e + 1)
                    } else if on(t, e, K::ON_KW) {
                        items(t, e + 1, Item::Expr)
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

// ---- `search` and `find`
/// `("kind" | "withsource" | "with_source" | "bagexpansion" | "isfuzzy") "=" value`,
/// each of a `search`, with no commas: the `kind` one of its three.
#[verifier::opaque]
pub open spec fn search_options(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if !named_option(t, i, seq!["kind", "withsource", "with_source", "bagexpansion", "isfuzzy"]) {
        Some(i)
    } else if text(t, i) == "kind"@ && !(name(t, i + 2) && (text(t, i + 2) == "default"@ || text(
        t,
        i + 2,
    ) == "case_insensitive"@ || text(t, i + 2) == "case_sensitive"@)) {
        None
    } else {
        match option_after_name(t, i, Values::Free) {
            Some(e) => if ahead(t, i, e) {
                search_options(t, e)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `("in" "(" search_table ("," search_table)* ")")?`.
pub open spec fn search_tables(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if !on(t, i, K::IN_KW) {
        Some(i)
    } else if on(t, i + 1, K::L_PAREN) {
        then(t, items(t, i + 2, Item::SearchTable), K::R_PAREN)
    } else {
        None
    }
}

/// `"*" "and" expr | "*" | expr`: a `*` is every row, which stands first or
/// alone, and is no value elsewhere.
pub open spec fn search_predicate(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 24nat,
{
    if on(t, i, K::STAR) && on(t, i + 1, K::AND_KW) {
        expr(t, i + 2)
    } else if on(t, i, K::STAR) && value_ends(t, i + 1) {
        Some(i + 1)
    } else {
        expr(t, i)
    }
}

/// `search_tables search_predicate`: what follows a `search`'s options.
pub open spec fn search_rest(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 25nat,
{
    match search_tables(t, i) {
        Some(e) => if 0 <= i <= e <= t.len() {
            search_predicate(t, e)
        } else {
            None
        },
        None => None,
    }
}

/// `"search" search_options search_tables search_predicate`, at the start of a
/// query and after a pipe.
#[verifier::opaque]
pub open spec fn search_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    if on(t, i, K::SEARCH_KW) {
        match search_options(t, i + 1) {
            Some(o) => if ahead(t, i, o) {
                search_rest(t, o)
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// `"datascope" "=" ("all" | "hotcache")`, or nothing: it stands first.
pub open spec fn find_datascope(t: Seq<Tok>, i: int) -> Option<int> {
    if !named_option(t, i, seq!["datascope"]) {
        Some(i)
    } else if name(t, i + 2) && (text(t, i + 2) == "all"@ || text(t, i + 2) == "hotcache"@) {
        option_after_name(t, i, Values::Checked)
    } else {
        None
    }
}

/// Whether an option of `find` starts at `i`, `datascope` apart: its own, or a
/// hint Kusto knows.
pub open spec fn find_option(t: Seq<Tok>, i: int) -> bool {
    named_option(
        t,
        i,
        seq!["kind", "withsource", "with_source", "isfuzzy", "bagexpansion", "decodeblocks"],
    ) || known_hint(t, i)
}

/// `find_option*`, with no commas.
#[verifier::opaque]
pub open spec fn find_options(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i),
{
    if !find_option(t, i) {
        Some(i)
    } else {
        match option_after_name(t, i, Values::Free) {
            Some(e) => if ahead(t, i, e) {
                find_options(t, e)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `search_tables "where"? expr`: what follows a `find`'s options. The `where`
/// is left out only with no `in` list, and no option before (`required`).
pub open spec fn find_body(t: Seq<Tok>, i: int, required: bool) -> Option<int>
    decreases left(t, i), 25nat,
{
    match search_tables(t, i) {
        Some(e) => if !(0 <= i <= e <= t.len()) {
            None
        } else if on(t, e, K::WHERE_KW) {
            expr(t, e + 1)
        } else if required || e > i {
            None
        } else {
            expr(t, e)
        },
        None => None,
    }
}

/// `("project-smart" | "project" find_column ("," find_column)*)?`. The three
/// tokens of `project-smart` touch.
pub open spec fn find_project(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 0nat,
{
    if !on(t, i, K::PROJECT_KW) {
        Some(i)
    } else if on(t, i + 1, K::MINUS) && on(t, i + 2, K::IDENT) && text(t, i + 2) == "smart"@
        && touching(t, i) && touching(t, i + 1) {
        Some(i + 3)
    } else {
        items(t, i + 1, Item::FindColumn)
    }
}

/// `"find" find_datascope find_options find_body find_project`, at the start of
/// a query and after a pipe.
#[verifier::opaque]
pub open spec fn find_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    let options = if on(t, i, K::FIND_KW) {
        match find_datascope(t, i + 1) {
            Some(d) => find_options(t, d),
            None => None,
        }
    } else {
        None
    };
    match options {
        Some(o) => if ahead(t, i, o) {
            match find_body(t, o, o > i + 1) {
                Some(e) => if ahead(t, i, e) {
                    find_project(t, e)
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

// ---- The tables and columns of a search
/// `search_table: qualified_table | table_run | NAME`. A scope's table is one
/// with its `.`: `database("d").T`.
#[verifier::opaque]
pub open spec fn search_table(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 25nat,
{
    if scope(t, i) && on(t, after_group(t, past_name(t, i)), K::DOT) {
        qualified_table(t, i, true)
    } else if name(t, i) || on(t, i, K::STAR) {
        table_run(t, i)
    } else {
        name_ref(t, i)
    }
}

/// The words Kusto refuses as a column of `find ... project`: its own of an
/// expression, the operator's option names and the booleans.
pub open spec fn find_refused(word: Seq<char>) -> bool {
    kept(word) || word == "false"@ || word == "kind"@ || word == "pack"@ || word == "true"@ || word
        == "with_source"@ || word == "withsource"@
}

/// `find_column: NAME (":" ("dynamic" | SCALAR))?`, with a few more scalar
/// types than elsewhere.
#[verifier::opaque]
pub open spec fn find_column(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 25nat,
{
    if name(t, i) && (on(t, i, K::BOOLEAN) || find_refused(text(t, i))) {
        None
    } else {
        match name_ref(t, i) {
            Some(e) => if !on(t, e, K::COLON) {
                Some(e)
            } else if on(t, e + 1, K::DYNAMIC_KW) || name(t, e + 1) && scalar_type(
                text(t, e + 1),
                true,
            ) {
                Some(e + 2)
            } else {
                None
            },
            None => None,
        }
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

// ---- Tables written out
/// `"datatable" typed_columns "[" (literal ("," literal)* ","?)? "]"`.
#[verifier::opaque]
pub open spec fn datatable_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    let columns = if on(t, i, K::DATATABLE_KW) {
        typed_columns(t, i + 1)
    } else {
        None
    };
    match then(t, columns, K::L_BRACKET) {
        Some(e) => if !ahead(t, i, e) {
            None
        } else if on(t, e, K::R_BRACKET) {
            Some(e + 1)
        } else {
            then(t, items_until(t, e, K::R_BRACKET, Item::DatatableValue), K::R_BRACKET)
        },
        None => None,
    }
}

/// `("externaldata" | "external_data") option* typed_columns
///  "[" expr ("," expr)* ","? "]" with_options?`, the options of any name, those
/// of the `with` any property.
#[verifier::opaque]
pub open spec fn externaldata_(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 2nat,
{
    let columns = if on(t, i, K::EXTERNALDATA_KW) || on(t, i, K::EXTERNAL_DATA_KW) {
        match options(t, i + 1, Values::Free) {
            Some(o) => typed_columns(t, o),
            None => None,
        }
    } else {
        None
    };
    match then(t, columns, K::L_BRACKET) {
        Some(e) => if ahead(t, i, e) {
            match then(t, items_until(t, e, K::R_BRACKET, Item::Expr), K::R_BRACKET) {
                Some(f) => with_options(t, f, Seq::empty()),
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

} // verus!

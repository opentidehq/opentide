//! `join`, the lookups, `foreach`, `spath`, `tojson`, the commands the catalog knows and this grammar
//! has no rule of their own for, and the words that are no command. What these share with other
//! commands is in [`super::words`].
//!
//! A command of the catalog takes any of the loose forms its arguments can have: that one is not
//! modelled is no syntax error. What a command refuses beside that, `crate::arguments` says.

use super::stats::{glued_rest, named_field};
use super::words::{
    call, command_option, field, keyword, name, name_end, option, option_name_end, option_value,
    quoted_name, stage_end,
};
use super::{
    ahead, assignable, expr, filter, filters, item, left, name_or_call, on, onward, search, spells,
    starts_search, subsearch, then, word,
};
use crate::parser::expr::OR;
use crate::syntax::SyntaxKind as K;
use opentide_parse::{Tok, touching};
use vstd::prelude::*;

verus! {

// ---- The names
/// Whether `text` is a command with a rule of its own here, in any case.
pub open spec fn named(text: Seq<char>) -> bool {
    spells(text, "join"@) || spells(text, "lookup"@) || spells(text, "inputlookup"@) || spells(
        text,
        "outputlookup"@,
    ) || spells(text, "foreach"@) || spells(text, "spath"@) || spells(text, "tojson"@)
}

/// Whether `text` is a command of the catalog that has no rule of its own, in any case.
pub open spec fn catalogued(text: Seq<char>) -> bool {
    optional(text) || needy(text)
}

/// Whether `text` is one of those commands that run with no argument.
pub open spec fn optional(text: Seq<char>) -> bool {
    spells(text, "makeresults"@) || spells(text, "datamodel"@) || spells(text, "loadjob"@)
        || spells(text, "metasearch"@) || spells(text, "mpreview"@) || spells(text, "pivot"@)
        || spells(text, "eventcount"@) || spells(text, "dbinspect"@) || spells(text, "walklex"@)
        || spells(text, "searchtxn"@) || spells(text, "addtotals"@) || spells(
        text,
        "anomalydetection"@,
    ) || spells(text, "filldown"@) || spells(text, "convert"@) || spells(text, "reltime"@)
        || spells(text, "addinfo"@) || spells(text, "xmlkv"@) || spells(text, "extract"@) || spells(
        text,
        "kv"@,
    ) || spells(text, "erex"@) || spells(text, "kvform"@) || spells(text, "multikv"@) || spells(
        text,
        "untable"@,
    ) || spells(text, "tags"@) || spells(text, "xpath"@) || spells(text, "xmlunescape"@) || spells(
        text,
        "format"@,
    ) || spells(text, "union"@) || spells(text, "reverse"@) || spells(text, "cluster"@) || spells(
        text,
        "outlier"@,
    ) || spells(text, "fieldsummary"@) || spells(text, "transpose"@) || spells(text, "uniq"@)
        || spells(text, "localop"@) || spells(text, "noop"@) || spells(text, "redistribute"@)
        || spells(text, "require"@) || spells(text, "collect"@) || spells(text, "delete"@)
        || spells(text, "sendemail"@) || spells(text, "outputcsv"@) || spells(text, "kmeans"@)
        || spells(text, "highlight"@) || spells(text, "history"@) || spells(text, "geom"@)
        || spells(text, "makecontinuous"@) || spells(text, "localize"@) || spells(text, "scrub"@)
        || spells(text, "abstract"@) || spells(text, "addcoltotals"@) || spells(text, "anomalies"@)
        || spells(text, "anomalousvalue"@) || spells(text, "associate"@) || spells(
        text,
        "bucketdir"@,
    ) || spells(text, "correlate"@) || spells(text, "diff"@) || spells(text, "findtypes"@)
        || spells(text, "folderize"@) || spells(text, "geomfilter"@) || spells(text, "iconify"@)
        || spells(text, "meventcollect"@) || spells(text, "msearch"@) || spells(text, "outputtext"@)
        || spells(text, "overlap"@) || spells(text, "predict"@) || spells(text, "rtorder"@)
        || spells(text, "sendalert"@) || spells(text, "tscollect"@) || spells(text, "typelearner"@)
        || spells(text, "typer"@)
}

/// Whether `text` is one of those that need an argument.
pub open spec fn needy(text: Seq<char>) -> bool {
    spells(text, "metadata"@) || spells(text, "from"@) || spells(text, "rest"@) || spells(
        text,
        "inputcsv"@,
    ) || spells(text, "gentimes"@) || spells(text, "savedsearch"@) || spells(text, "multisearch"@)
        || spells(text, "set"@) || spells(text, "top"@) || spells(text, "rare"@) || spells(
        text,
        "transaction"@,
    ) || spells(text, "xyseries"@) || spells(text, "contingency"@) || spells(text, "mvcombine"@)
        || spells(text, "sitop"@) || spells(text, "sirare"@) || spells(text, "timewrap"@) || spells(
        text,
        "regex"@,
    ) || spells(text, "replace"@) || spells(text, "setfields"@) || spells(text, "fieldformat"@)
        || spells(text, "nomv"@) || spells(text, "strcat"@) || spells(text, "bin"@) || spells(
        text,
        "bucket"@,
    ) || spells(text, "rangemap"@) || spells(text, "iplocation"@) || spells(text, "fromjson"@)
        || spells(text, "append"@) || spells(text, "appendcols"@) || spells(text, "appendpipe"@)
        || spells(text, "selfjoin"@) || spells(text, "return"@) || spells(text, "map"@) || spells(
        text,
        "concurrency"@,
    ) || spells(text, "script"@) || spells(text, "mcollect"@) || spells(text, "accum"@) || spells(
        text,
        "analyzefields"@,
    ) || spells(text, "arules"@) || spells(text, "autoregress"@) || spells(text, "cofilter"@)
        || spells(text, "delta"@) || spells(text, "gauge"@) || spells(text, "trendline"@) || spells(
        text,
        "typeahead"@,
    )
}

/// Whether `text` is one whose arguments are fields, which may have a wildcard in a call's name:
/// `addtotals sum(*)`, `convert ctime(*time)`.
pub open spec fn of_fields(text: Seq<char>) -> bool {
    spells(text, "convert"@) || spells(text, "addtotals"@) || spells(text, "addcoltotals"@)
        || spells(text, "filldown"@) || spells(text, "fieldsummary"@)
}

// ---- What the rules share
/// `(option | ",")*`.
pub open spec fn options(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 30nat,
{
    if option(t, i) {
        match command_option(t, i) {
            Some(e) => if ahead(t, i, e) {
                options(t, e)
            } else {
                None
            },
            None => None,
        }
    } else if on(t, i, K::COMMA) {
        options(t, i + 1)
    } else {
        Some(i)
    }
}

/// Whether token `i` may stand for more than one argument, or for the rest of the command: a macro,
/// or a subsearch, whose result Splunk puts in its place.
pub open spec fn stands(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::MACRO_TOKEN) || on(t, i, K::L_BRACKET)
}

/// Whether a table or a path starts at token `i`.
pub open spec fn table_at(t: Seq<Tok>, i: int) -> bool {
    field(t, i) || on(t, i, K::STRING_TOKEN) || stands(t, i)
}

/// `table: FIELD | STRING | MACRO | subsearch`.
pub open spec fn table(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 20nat,
{
    if field(t, i) {
        Some(name_end(t, i))
    } else if on(t, i, K::STRING_TOKEN) || on(t, i, K::MACRO_TOKEN) {
        Some(i + 1)
    } else if on(t, i, K::L_BRACKET) {
        subsearch(t, i)
    } else {
        None
    }
}

/// `options table`.
pub open spec fn led_table(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 35nat,
{
    match options(t, i) {
        Some(o) => if i <= o {
            table(t, o)
        } else {
            None
        },
        None => None,
    }
}

// ---- join
/// Whether `text`, a word or a string with its quote, names a dataset: its type in lower case, then
/// `:`.
pub open spec fn names_dataset(text: Seq<char>) -> bool {
    let name = if text.len() > 0 && text[0] == '"' {
        text.skip(1)
    } else {
        text
    };
    "datamodel:"@.is_prefix_of(name) || "lookup:"@.is_prefix_of(name)
        || "inputlookup:"@.is_prefix_of(name) || "savedsearch:"@.is_prefix_of(name)
}

/// Whether the dataset of a `join` starts at token `i`: `lookup:users`, `datamodel:"A.B"`,
/// `"savedsearch:x"`.
pub open spec fn dataset_at(t: Seq<Tok>, i: int) -> bool {
    (name(t, i) || on(t, i, K::STRING_TOKEN)) && names_dataset(t[i].text)
}

/// Where that dataset ends: a string that touches the word is its name.
pub open spec fn dataset_end(t: Seq<Tok>, i: int) -> int {
    let e = option_name_end(t, i);
    if !on(t, i, K::STRING_TOKEN) && on(t, e, K::STRING_TOKEN) && touching(t, e - 1) {
        e + 1
    } else {
        e
    }
}

/// `source: dataset | subsearch`, the last argument of a `join`; it may be absent when what stands
/// for it was read (`open`).
pub open spec fn source(t: Seq<Tok>, i: int, open: bool) -> Option<int>
    decreases left(t, i), 20nat,
{
    if dataset_at(t, i) {
        Some(dataset_end(t, i))
    } else if on(t, i, K::L_BRACKET) {
        subsearch(t, i)
    } else if open {
        Some(i)
    } else {
        None
    }
}

/// `(option | "," | FIELD glued? | NAME_IN_DOUBLE_QUOTES | MACRO)* source`, after `join`; `open` once a macro was
/// read, which may stand for the source too.
pub open spec fn joined(t: Seq<Tok>, i: int, open: bool) -> Option<int>
    decreases left(t, i), 30nat,
{
    if option(t, i) {
        match command_option(t, i) {
            Some(e) => if ahead(t, i, e) {
                joined(t, e, open)
            } else {
                None
            },
            None => None,
        }
    } else if on(t, i, K::COMMA) {
        joined(t, i + 1, open)
    } else if dataset_at(t, i) {
        source(t, i, open)
    } else if on(t, i, K::MACRO_TOKEN) {
        joined(t, i + 1, true)
    } else if field(t, i) {
        match named_field(t, i) {
            Some(e) => if ahead(t, i, e) {
                joined(t, e, open)
            } else {
                None
            },
            None => None,
        }
    } else if quoted_name(t, i) {
        joined(t, i + 1, open)
    } else {
        source(t, i, open)
    }
}

// ---- lookup
/// Whether token `i` is the `output` or `outputnew` of a `lookup`, in any case.
pub open spec fn output_at(t: Seq<Tok>, i: int) -> bool {
    keyword(t, i, "output"@) || keyword(t, i, "outputnew"@)
}

/// Whether a field of a `lookup` has a name at token `i`: a string, or a field.
pub open spec fn column_at(t: Seq<Tok>, i: int) -> bool {
    field(t, i) || on(t, i, K::STRING_TOKEN)
}

/// `column: FIELD glued? | STRING`: a parenthesis that touches the name is part of it, `sum(x)`.
pub open spec fn column(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 20nat,
{
    if field(t, i) {
        named_field(t, i)
    } else if on(t, i, K::STRING_TOKEN) {
        Some(i + 1)
    } else {
        None
    }
}

/// `("as" (column | MACRO))?`.
pub open spec fn renamed(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 20nat,
{
    if !keyword(t, i, "as"@) {
        Some(i)
    } else if on(t, i + 1, K::MACRO_TOKEN) {
        Some(i + 2)
    } else {
        column(t, i + 1)
    }
}

/// `matched: column ("as" ...)?`.
pub open spec fn matched(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 21nat,
{
    match column(t, i) {
        Some(e) => if ahead(t, i, e) {
            renamed(t, e)
        } else {
            None
        },
        None => None,
    }
}

/// `(option | "," | MACRO | subsearch | matched)*`: the fields a `lookup` matches, up to its
/// `output`, and there must be `any`; or after it (`outputs`), where `output` is a field and there
/// may be none.
pub open spec fn columns(t: Seq<Tok>, i: int, outputs: bool, any: bool) -> Option<int>
    decreases left(t, i), 30nat,
{
    if !outputs && output_at(t, i) {
        if any {
            Some(i)
        } else {
            None
        }
    } else if on(t, i, K::COMMA) {
        columns(t, i + 1, outputs, any)
    } else if option(t, i) {
        match command_option(t, i) {
            Some(e) => if ahead(t, i, e) {
                columns(t, e, outputs, any)
            } else {
                None
            },
            None => None,
        }
    } else if on(t, i, K::MACRO_TOKEN) {
        columns(t, i + 1, outputs, true)
    } else if on(t, i, K::L_BRACKET) {
        match subsearch(t, i) {
            Some(e) => if ahead(t, i, e) {
                columns(t, e, outputs, true)
            } else {
                None
            },
            None => None,
        }
    } else if column_at(t, i) {
        match matched(t, i) {
            Some(e) => if ahead(t, i, e) {
                columns(t, e, outputs, true)
            } else {
                None
            },
            None => None,
        }
    } else if any || outputs {
        Some(i)
    } else {
        None
    }
}

/// `(("output" | "outputnew") columns)?`.
pub open spec fn outputs(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 31nat,
{
    if output_at(t, i) {
        columns(t, i + 1, true, false)
    } else {
        Some(i)
    }
}

/// `"lookup" (options table columns outputs)?`, at the command: with no argument it keeps every
/// row. What stands for the table may stand for the fields too.
pub open spec fn lookup(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 40nat,
{
    if stage_end(t, i + 1) {
        Some(i + 1)
    } else {
        match options(t, i + 1) {
            Some(o) => if ahead(t, i, o) {
                looked_up(t, o)
            } else {
                None
            },
            None => None,
        }
    }
}

/// A lookup's table, its fields and what it gives back, at the table.
pub open spec fn looked_up(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 39nat,
{
    match table(t, i) {
        Some(n) => if ahead(t, i, n) {
            match columns(t, n, false, stands(t, i)) {
                Some(e) => if ahead(t, i, e) {
                    outputs(t, e)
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

// ---- inputlookup and outputlookup
/// `(option | "," | subsearch)*`, after the table of an `inputlookup`; `where` is no option.
pub open spec fn limits(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 30nat,
{
    if option(t, i) && !keyword(t, i, "where"@) {
        match command_option(t, i) {
            Some(e) => if ahead(t, i, e) {
                limits(t, e)
            } else {
                None
            },
            None => None,
        }
    } else if on(t, i, K::COMMA) {
        limits(t, i + 1)
    } else if on(t, i, K::L_BRACKET) {
        match subsearch(t, i) {
            Some(e) => if ahead(t, i, e) {
                limits(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `("where" terms)?`: the terms of a search, in which a comma may touch what it separates.
pub open spec fn filtered(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 30nat,
{
    if !keyword(t, i, "where"@) {
        Some(i)
    } else {
        lookup_terms(t, i + 1)
    }
}

/// The terms after that `where`.
pub open spec fn lookup_terms(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 29nat,
{
    if starts_search(t, i) {
        search(t, i, false, true)
    } else {
        None
    }
}

/// The options and subsearches after the table of an `inputlookup`, and its `where`.
pub open spec fn limited(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 31nat,
{
    match onward(i, limits(t, i)) {
        Some(e) => filtered(t, e),
        None => None,
    }
}

/// The table of an `inputlookup` and what follows it.
pub open spec fn led_limited(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 36nat,
{
    match led_table(t, i) {
        Some(n) => if ahead(t, i, n) {
            limited(t, n)
        } else {
            None
        },
        None => None,
    }
}

/// `"inputlookup" options table limits filtered`, at the command; alone it is taken only as the
/// `first` command of a search.
pub open spec fn inputlookup(t: Seq<Tok>, i: int, first: bool) -> Option<int>
    decreases left(t, i), 40nat,
{
    if first && stage_end(t, i + 1) {
        Some(i + 1)
    } else {
        led_limited(t, i + 1)
    }
}

/// `"outputlookup" options table options`, at the command.
pub open spec fn outputlookup(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 40nat,
{
    match led_table(t, i + 1) {
        Some(n) => if ahead(t, i, n) {
            options(t, n)
        } else {
            None
        },
        None => None,
    }
}

// ---- foreach, spath, tojson
/// `body: subsearch`, the last argument of a `foreach`, after `any` field; it may be absent when
/// what stands for it was read (`open`).
pub open spec fn body(t: Seq<Tok>, i: int, any: bool, open: bool) -> Option<int>
    decreases left(t, i), 20nat,
{
    if !any {
        None
    } else if on(t, i, K::L_BRACKET) {
        subsearch(t, i)
    } else if open {
        Some(i)
    } else {
        None
    }
}

/// `(option | "," | MACRO | column | GLOB)+ body`, after `foreach`: there must be `any` field,
/// and `open` is as in [`joined`].
pub open spec fn templated(t: Seq<Tok>, i: int, any: bool, open: bool) -> Option<int>
    decreases left(t, i), 30nat,
{
    if option(t, i) {
        match command_option(t, i) {
            Some(e) => if ahead(t, i, e) {
                templated(t, e, any, open)
            } else {
                None
            },
            None => None,
        }
    } else if on(t, i, K::COMMA) {
        templated(t, i + 1, any, open)
    } else if on(t, i, K::MACRO_TOKEN) {
        templated(t, i + 1, true, true)
    } else if on(t, i, K::GLOB_TOKEN) {
        templated(t, i + 1, true, open)
    } else if column_at(t, i) {
        match column(t, i) {
            Some(e) => if ahead(t, i, e) {
                templated(t, e, true, open)
            } else {
                None
            },
            None => None,
        }
    } else {
        body(t, i, any, open)
    }
}

/// `(option | "," | table)*`, after `spath`: that it takes one path `crate::arguments` says.
pub open spec fn paths(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 30nat,
{
    if option(t, i) {
        match command_option(t, i) {
            Some(e) => if ahead(t, i, e) {
                paths(t, e)
            } else {
                None
            },
            None => None,
        }
    } else if on(t, i, K::COMMA) {
        paths(t, i + 1)
    } else if table_at(t, i) {
        match table(t, i) {
            Some(e) => if ahead(t, i, e) {
                paths(t, e)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `TYPE "(" (column | GLOB | MACRO)? ")"`, at the type: `auto(user*)`, `num(count)`.
pub open spec fn typed(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 25nat,
{
    if on(t, i + 2, K::GLOB_TOKEN) || on(t, i + 2, K::MACRO_TOKEN) {
        then(t, Some(i + 3), K::R_PAREN)
    } else if column_at(t, i + 2) {
        then(t, column(t, i + 2), K::R_PAREN)
    } else {
        then(t, Some(i + 2), K::R_PAREN)
    }
}

/// `(option | "," | typed | FIELD | GLOB | STRING | MACRO)*`, after `tojson`.
pub open spec fn members(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 30nat,
{
    if option(t, i) {
        match command_option(t, i) {
            Some(e) => if ahead(t, i, e) {
                members(t, e)
            } else {
                None
            },
            None => None,
        }
    } else if call(t, i) {
        match typed(t, i) {
            Some(e) => if ahead(t, i, e) {
                members(t, e)
            } else {
                None
            },
            None => None,
        }
    } else if field(t, i) {
        if ahead(t, i, name_end(t, i)) {
            members(t, name_end(t, i))
        } else {
            None
        }
    } else if on(t, i, K::COMMA) || on(t, i, K::GLOB_TOKEN) || on(t, i, K::STRING_TOKEN) || on(
        t,
        i,
        K::MACRO_TOKEN,
    ) {
        members(t, i + 1)
    } else {
        Some(i)
    }
}

// ---- The commands of the catalog
/// Whether an argument of a command with no rule of its own starts at token `i`.
pub open spec fn argument_at(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::IDENT) || on(t, i, K::FIELD_WORD) || on(t, i, K::NUMBER_TOKEN) || on(
        t,
        i,
        K::STRING_TOKEN,
    ) || on(t, i, K::GLOB_TOKEN) || on(t, i, K::SEARCH_WORD_TOKEN) || on(t, i, K::CALL_WORD) || on(
        t,
        i,
        K::MACRO_TOKEN,
    ) || on(t, i, K::L_BRACKET) || on(t, i, K::COMMA)
}

/// Whether token `i` is `"!=" | "<" | ">" | "<=" | ">="`.
pub open spec fn unequal(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::NE) || on(t, i, K::LT) || on(t, i, K::GT) || on(t, i, K::LE) || on(t, i, K::GE)
}

/// Whether an option of `transaction` that takes a search filter starts at token `i`.
pub open spec fn filter_option_at(t: Seq<Tok>, i: int) -> bool {
    option(t, i) && (word(t, i, "startswith"@) || word(t, i, "endswith"@))
}

/// `name "=" (filter | value)`: `startswith=(EventCode=4781)`, `endswith=event="x"`.
pub open spec fn filter_option(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 20nat,
{
    let v = name_end(t, i) + 1;
    if v <= i {
        None
    } else if on(t, v, K::L_PAREN) || filters(t, v) {
        filter(t, v)
    } else {
        option_value(t, v)
    }
}

/// What is in the parentheses of a command `of_fields`, and the `)`: a macro, a name with a
/// `<<FIELD>>` of `foreach`, or what a parenthesis that touches a field's name holds.
pub open spec fn key(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 20nat,
{
    if on(t, i, K::MACRO_TOKEN) || on(t, i, K::TEMPLATE_NAME) {
        then(t, Some(i + 1), K::R_PAREN)
    } else {
        glued_rest(t, i)
    }
}

/// Where an argument that is one word, a macro or a comma ends.
pub open spec fn word_argument_end(t: Seq<Tok>, i: int) -> int {
    if name(t, i) && !on(t, i, K::SEARCH_WORD_TOKEN) {
        name_end(t, i)
    } else {
        i + 1
    }
}

/// An argument that is a call.
pub open spec fn called(t: Seq<Tok>, i: int, fields: bool) -> Option<int>
    decreases left(t, i), 24nat,
{
    if fields {
        key(t, i + 2)
    } else {
        name_or_call(t, i)
    }
}

/// `argument: subsearch | MACRO | "," | filter_option | NAME ("=" | "!=" | "<" | ...) value | call |
/// FIELD | NUMBER | STRING | GLOB | WORD`, at an [`argument_at`]. The name before an operator may be
/// in double quotes. `filters` are `transaction`'s; to a command of `fields` a call is a field's name.
pub open spec fn argument(t: Seq<Tok>, i: int, filters: bool, fields: bool) -> Option<int>
    decreases left(t, i), 25nat,
{
    if on(t, i, K::L_BRACKET) {
        subsearch(t, i)
    } else if filters && filter_option_at(t, i) {
        filter_option(t, i)
    } else if option(t, i) || quoted_name(t, i) && on(t, i + 1, K::EQ) {
        command_option(t, i)
    } else if (name(t, i) || quoted_name(t, i)) && unequal(t, i + 1) {
        command_option(t, i)
    } else if call(t, i) {
        called(t, i, fields)
    } else {
        Some(word_argument_end(t, i))
    }
}

/// `argument*`; with `clause` a `where` ends them.
pub open spec fn arguments(
    t: Seq<Tok>,
    i: int,
    filters: bool,
    fields: bool,
    clause: bool,
) -> Option<int>
    decreases left(t, i), 30nat,
{
    if !argument_at(t, i) || clause && keyword(t, i, "where"@) {
        Some(i)
    } else {
        match argument(t, i, filters, fields) {
            Some(e) => if ahead(t, i, e) {
                arguments(t, e, filters, fields, clause)
            } else {
                None
            },
            None => None,
        }
    }
}

/// Whether the name of the field that `fieldformat` sets ends at token `i`.
pub open spec fn ends_format_name(t: Seq<Tok>, i: int) -> bool {
    i >= t.len() || on(t, i, K::EQ) || on(t, i, K::PIPE) || on(t, i, K::L_BRACKET) || on(
        t,
        i,
        K::R_BRACKET,
    )
}

/// Where that name ends: all that is before the `=` is one name, `sum(bytes)`, `a-b`, `my field`.
pub open spec fn format_name_end(t: Seq<Tok>, i: int) -> int
    decreases t.len() - i,
{
    if ends_format_name(t, i) {
        i
    } else {
        format_name_end(t, i + 1)
    }
}

/// `NAME "=" expr`, after `fieldformat`, or an expression where a macro leads it: the macro may
/// stand for the assignment, its name or its start.
pub open spec fn formatted(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 35nat,
{
    let e = format_name_end(t, i);
    if on(t, i, K::MACRO_TOKEN) {
        expr(t, i, OR as int)
    } else if i < e && on(t, e, K::EQ) {
        expr(t, e + 1, OR as int)
    } else {
        None
    }
}

/// `argument+` of the command `name`, or none for one that needs none, and for `inputcsv` a
/// `where` with the terms of a search after them.
pub open spec fn argument_list(t: Seq<Tok>, i: int, name: Seq<char>) -> Option<int>
    decreases left(t, i), 35nat,
{
    let clause = spells(name, "inputcsv"@);
    if argument_at(t, i) && !(clause && keyword(t, i, "where"@)) {
        match arguments(t, i, spells(name, "transaction"@), of_fields(name), clause) {
            Some(e) => if !clause {
                Some(e)
            } else if i <= e {
                filtered(t, e)
            } else {
                None
            },
            None => None,
        }
    } else if needy(name) {
        None
    } else {
        Some(i)
    }
}

/// A command with no rule of its own, or a word that is no command, at its name:
///
/// - `metasearch`: `search`;
/// - `fieldformat`: `formatted`, one assignment;
/// - any other: `argument_list`.
pub open spec fn catalog(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 40nat,
{
    if word(t, i, "metasearch"@) {
        search(t, i + 1, false, false)
    } else if word(t, i, "fieldformat"@) {
        formatted(t, i + 1)
    } else {
        argument_list(t, i + 1, t[i].text)
    }
}

/// A command with a rule of its own here, at its name; `first` in its search or not.
pub open spec fn command(t: Seq<Tok>, i: int, first: bool) -> Option<int>
    decreases left(t, i), 41nat,
{
    if word(t, i, "join"@) {
        joined(t, i + 1, false)
    } else if word(t, i, "lookup"@) {
        lookup(t, i)
    } else if word(t, i, "inputlookup"@) {
        inputlookup(t, i, first)
    } else if word(t, i, "outputlookup"@) {
        outputlookup(t, i)
    } else if word(t, i, "foreach"@) {
        templated(t, i + 1, false, false)
    } else if word(t, i, "spath"@) {
        paths(t, i + 1)
    } else {
        members(t, i + 1)
    }
}

// ---- What the parser needs
/// Where `eval` can read an assignment, the name before its `=` is one token.
pub proof fn lemma_one_word_name(t: Seq<Tok>, i: int)
    requires
        assignable(t, i),
        on(t, i + 1, K::EQ),
    ensures
        format_name_end(t, i) == i + 1,
        formatted(t, i) == item(t, i),
{
    reveal_with_fuel(format_name_end, 2);
}

} // verus!

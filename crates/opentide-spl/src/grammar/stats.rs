//! The stats family (`stats`, `chart`, `geostats` and their like) and `tstats`, which `mstats` is
//! read as. What these commands share with others is in [`super::words`].
//!
//! Which option a command takes, which function an aggregate calls and what a condition is of,
//! the grammar does not say: `crate::arguments` and `crate::types` do.

use super::words::{
    call, comma_run, command_option, field, identifier, keyword, name_end, option, option_name_end,
    option_value, prefix_clause, stage_end,
};
use super::{
    ahead, exactly, expr, left, name_or_call, on, onward, search, starts_search, subsearch, then,
    word,
};
use crate::parser::expr::OR;
use crate::syntax::SyntaxKind as K;
use opentide_parse::{Tok, touching};
use vstd::prelude::*;

verus! {

// ---- Options
/// Whether an option of a stats command starts at token `i`. `by`, `over`, `from` and `where` are
/// keywords there: `by=1` is no option.
pub open spec fn stats_option_at(t: Seq<Tok>, i: int) -> bool {
    option(t, i) && !(keyword(t, i, "by"@) || keyword(t, i, "over"@) || keyword(t, i, "from"@)
        || keyword(t, i, "where"@))
}

/// Whether the option at `i` is `reset_before` or `reset_after`, in any case.
pub open spec fn reset_at(t: Seq<Tok>, i: int) -> bool {
    word(t, i, "reset_before"@) || word(t, i, "reset_after"@)
}

/// `name "=" value`, and for a reset `name "=" or`: a condition in the language of `eval`.
pub open spec fn stats_option(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 21nat,
{
    if reset_at(t, i) && i <= option_name_end(t, i) {
        expr(t, option_name_end(t, i) + 1, OR as int)
    } else {
        command_option(t, i)
    }
}

/// `option | ","+`, where one of them starts.
pub open spec fn option_or_commas(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 22nat,
{
    if stats_option_at(t, i) {
        stats_option(t, i)
    } else {
        Some(comma_run(t, i))
    }
}

/// `(option | ",")*`: where they end, and whether there was an option, `any` of them before.
pub open spec fn options(t: Seq<Tok>, i: int, any: bool) -> Option<(int, bool)>
    decreases left(t, i), 23nat,
{
    if stats_option_at(t, i) || on(t, i, K::COMMA) {
        match option_or_commas(t, i) {
            Some(e) => if ahead(t, i, e) {
                options(t, e, any || stats_option_at(t, i))
            } else {
                None
            },
            None => None,
        }
    } else {
        Some((i, any))
    }
}

// ---- Aggregates
/// Whether `PREFIX` starts at token `i`: in upper case anywhere, in another with its `(` and the
/// raw text that only `tstats` has the lexer read.
pub open spec fn prefix_at(t: Seq<Tok>, i: int) -> bool {
    exactly(t, i, "PREFIX"@) || call(t, i) && word(t, i, "PREFIX"@) && on(
        t,
        i + 2,
        K::TERM_TEXT_TOKEN,
    )
}

/// `PREFIX`, in any case, is none of `AND`, `OR` and `NOT`: a field.
pub proof fn lemma_prefix_is_a_field(t: Seq<Tok>, i: int)
    requires
        prefix_at(t, i),
    ensures
        field(t, i),
{
    reveal(super::spells);
    reveal_strlit("PREFIX");
    reveal_strlit("AND");
    reveal_strlit("OR");
    reveal_strlit("NOT");
    let low = |c: char| super::lower(c);
    assert(t[i].text.map_values(low).len() == t[i].text.len());
    assert("PREFIX"@.map_values(low).len() == 6);
    assert(t[i].text.len() == 6);
}

/// Whether an argument of an aggregate starts at token `i`.
pub open spec fn argument_at(t: Seq<Tok>, i: int) -> bool {
    call(t, i) || field(t, i) || on(t, i, K::GLOB_TOKEN) || on(t, i, K::STRING_TOKEN)
}

/// `argument: prefix | name "(" list? ")" | FIELD | GLOB | STRING`, a call's arguments being
/// `eval`'s.
pub open spec fn argument(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 3nat,
{
    if prefix_at(t, i) {
        prefix_clause(t, i)
    } else if call(t, i) {
        name_or_call(t, i)
    } else if field(t, i) {
        Some(name_end(t, i))
    } else if on(t, i, K::GLOB_TOKEN) || on(t, i, K::STRING_TOKEN) {
        Some(i + 1)
    } else {
        None
    }
}

/// `argument ("," argument)*`.
pub open spec fn arguments(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 4nat,
{
    match argument(t, i) {
        Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
            arguments(t, e + 1)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `arguments? ")"`, after the parenthesis of an aggregate.
pub open spec fn call_rest(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 5nat,
{
    if on(t, i, K::R_PAREN) {
        Some(i + 1)
    } else {
        then(t, arguments(t, i), K::R_PAREN)
    }
}

/// `(argument ("," argument)* ","?)? ")"`, after a parenthesis glued to an alias.
pub open spec fn glued_rest(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 4nat,
{
    if on(t, i, K::R_PAREN) {
        Some(i + 1)
    } else {
        match argument(t, i) {
            Some(e) => if ahead(t, i, e) && on(t, e, K::COMMA) {
                glued_rest(t, e + 1)
            } else {
                then(t, Some(e), K::R_PAREN)
            },
            None => None,
        }
    }
}

/// The name after `as`.
pub open spec fn aliased(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 4nat,
{
    if field(t, i) {
        if on(t, i + 1, K::L_PAREN) && touching(t, i) {
            glued_rest(t, i + 2)
        } else {
            Some(i + 1)
        }
    } else if on(t, i, K::GLOB_TOKEN) || on(t, i, K::STRING_TOKEN) {
        Some(i + 1)
    } else {
        None
    }
}

/// `("as" (FIELD glued? | GLOB | STRING))?`, after an aggregate. A parenthesis that touches the
/// alias is part of it.
pub open spec fn alias(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 5nat,
{
    if !keyword(t, i, "as"@) {
        Some(i)
    } else {
        aliased(t, i + 1)
    }
}

/// Whether an aggregate starts at token `i`: a call or a plain name.
pub open spec fn item_at(t: Seq<Tok>, i: int) -> bool {
    call(t, i) || identifier(t, i)
}

/// What an aggregate starts with, before its alias: a call, or a name.
pub open spec fn item_head(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 6nat,
{
    if call(t, i) && word(t, i, "eval"@) {
        name_or_call(t, i)
    } else if call(t, i) {
        call_rest(t, i + 2)
    } else if identifier(t, i) {
        Some(name_end(t, i))
    } else {
        None
    }
}

/// `item: ("eval" "(" list? ")" | name "(" arguments? ")" | IDENT) alias`, at an [`item_at`].
pub open spec fn item(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 7nat,
{
    match onward(i, item_head(t, i)) {
        Some(e) => alias(t, e),
        None => None,
    }
}

// ---- Clauses
/// Whether a field of `by` or `over` starts at token `i`.
pub open spec fn by_field_at(t: Seq<Tok>, i: int) -> bool {
    field(t, i) || on(t, i, K::STRING_TOKEN) || on(t, i, K::MACRO_TOKEN) || on(t, i, K::L_BRACKET)
}

/// `FIELD ("(" glued_rest)?`: a parenthesis that touches a field's name is part of it, as of an
/// alias: `by sum(b)` groups by the field of that name. Not of `prefix(`: in lower case outside
/// `tstats` it is no `PREFIX`, and a field of that name is not what its author meant.
pub open spec fn named_field(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 5nat,
{
    let e = name_end(t, i);
    if !word(t, i, "prefix"@) && i <= e && on(t, e, K::L_PAREN) && touching(t, e - 1) {
        glued_rest(t, e + 1)
    } else {
        Some(e)
    }
}

/// `by_field: prefix | named_field | STRING | MACRO | subsearch`.
pub open spec fn by_field(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 6nat,
{
    if prefix_at(t, i) {
        prefix_clause(t, i)
    } else if field(t, i) {
        named_field(t, i)
    } else if on(t, i, K::STRING_TOKEN) || on(t, i, K::MACRO_TOKEN) {
        Some(i + 1)
    } else if on(t, i, K::L_BRACKET) {
        subsearch(t, i)
    } else {
        None
    }
}

/// Whether `by` goes on with a field at token `i`: in a chart, not with its `where`.
pub open spec fn more_field_at(t: Seq<Tok>, i: int, chart: bool) -> bool {
    by_field_at(t, i) && !(chart && keyword(t, i, "where"@))
}

/// Whether something more of `by` starts at token `i`: an option, a comma or a field.
pub open spec fn by_goes_on(t: Seq<Tok>, i: int, chart: bool) -> bool {
    stats_option_at(t, i) || on(t, i, K::COMMA) || more_field_at(t, i, chart)
}

/// `","+ by_field?`, at the first comma. An option is one after a comma too: `by _time, span=1h`.
pub open spec fn by_after_commas(t: Seq<Tok>, i: int, chart: bool) -> Option<int>
    decreases left(t, i), 21nat,
{
    let c = comma_run(t, i);
    if i <= c && more_field_at(t, c, chart) && !stats_option_at(t, c) {
        by_field(t, c)
    } else {
        Some(c)
    }
}

/// `option | by_after_commas | by_field`.
pub open spec fn by_next(t: Seq<Tok>, i: int, chart: bool) -> Option<int>
    decreases left(t, i), 22nat,
{
    if stats_option_at(t, i) {
        stats_option(t, i)
    } else if on(t, i, K::COMMA) {
        by_after_commas(t, i, chart)
    } else {
        by_field(t, i)
    }
}

/// `(option | "," | by_field)*`, after the first field of `by`.
pub open spec fn by_rest(t: Seq<Tok>, i: int, chart: bool) -> Option<int>
    decreases left(t, i), 23nat,
{
    if !by_goes_on(t, i, chart) {
        Some(i)
    } else {
        match by_next(t, i, chart) {
            Some(e) => if ahead(t, i, e) {
                by_rest(t, e, chart)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `(option ","?)*`, what `tstats` takes before the first field of `by`.
pub open spec fn leading(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 22nat,
{
    if stats_option_at(t, i) {
        match command_option(t, i) {
            Some(e) => if ahead(t, i, e) {
                leading(
                    t,
                    if on(t, e, K::COMMA) {
                        e + 1
                    } else {
                        e
                    },
                )
            } else {
                None
            },
            None => None,
        }
    } else {
        Some(i)
    }
}

/// `","* by_field by_rest`, what `by` groups by.
pub open spec fn by_fields(t: Seq<Tok>, i: int, chart: bool) -> Option<int>
    decreases left(t, i), 24nat,
{
    let c = comma_run(t, i);
    if c < i {
        None
    } else {
        match onward(i, by_field(t, c)) {
            Some(e) => by_rest(t, e, chart),
            None => None,
        }
    }
}

/// `"by" leading? by_fields`, at the `by`; `tstats` has the options that lead.
pub open spec fn by_clause(t: Seq<Tok>, i: int, chart: bool, options_lead: bool) -> Option<int>
    decreases left(t, i), 25nat,
{
    let start = if options_lead {
        leading(t, i + 1)
    } else {
        Some(i + 1)
    };
    match onward(i, start) {
        Some(j) => by_fields(t, j, chart),
        None => None,
    }
}

/// `("by" ...)?`.
pub open spec fn grouped(t: Seq<Tok>, i: int, chart: bool) -> Option<int>
    decreases left(t, i), 26nat,
{
    if keyword(t, i, "by"@) {
        by_clause(t, i, chart, false)
    } else {
        Some(i)
    }
}

/// `"over" ","* by_field options`, at the `over`, whose field is no `by`.
pub open spec fn over_clause(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 25nat,
{
        let j = comma_run(t, i + 1);
        if keyword(t, j, "by"@) || j < i {
            None
        } else {
            match onward(i, by_field(t, j)) {
                Some(e) => match options(t, e, false) {
                    Some((o, _)) => Some(o),
                    None => None,
                },
                None => None,
            }
        }
}

/// `over_clause? ("by" ...)?`.
pub open spec fn clauses(t: Seq<Tok>, i: int, chart: bool) -> Option<int>
    decreases left(t, i), 27nat,
{
    if keyword(t, i, "over"@) {
        match onward(i, over_clause(t, i)) {
            Some(e) => grouped(t, e, chart),
            None => None,
        }
    } else {
        grouped(t, i, chart)
    }
}

// ---- A chart's `where`
/// `aggregate: name "(" list? ")" | STRING | FIELD`, what a chart's `where` picks by.
pub open spec fn subject(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 1nat,
{
    if call(t, i) {
        name_or_call(t, i)
    } else if on(t, i, K::STRING_TOKEN) {
        Some(i + 1)
    } else if field(t, i) {
        Some(name_end(t, i))
    } else {
        None
    }
}

/// `("in" | "notin") FIELD | ("<" | ">") threshold`.
pub open spec fn limit(t: Seq<Tok>, i: int) -> Option<int> {
    if keyword(t, i, "in"@) || keyword(t, i, "notin"@) {
        if field(t, i + 1) {
            Some(name_end(t, i + 1))
        } else {
            None
        }
    } else if on(t, i, K::LT) || on(t, i, K::GT) {
        threshold(t, i + 1)
    } else {
        None
    }
}

/// `NUMBER | STRING | WORD | IDENT`, what a chart's `where` compares with. A plain name is read
/// as a name is: with several aggregates Splunk does not read the `where`.
pub open spec fn threshold(t: Seq<Tok>, i: int) -> Option<int> {
    if identifier(t, i) {
        Some(name_end(t, i))
    } else if on(t, i, K::NUMBER_TOKEN) || on(t, i, K::STRING_TOKEN) || on(t, i, K::FIELD_WORD)
        || on(t, i, K::SEARCH_WORD_TOKEN) {
        Some(i + 1)
    } else {
        None
    }
}

/// The comparison after an aggregate and the options after it.
pub open spec fn bounded(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 24nat,
{
    match onward(i, limit(t, i)) {
        Some(l) => match options(t, l, false) {
            Some((e, _)) => Some(e),
            None => None,
        },
        None => None,
    }
}

/// `aggregate limit options`.
pub open spec fn picked(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 25nat,
{
    match onward(i, subject(t, i)) {
        Some(s) => bounded(t, s),
        None => None,
    }
}

/// `"where" options picked?`, at the `where`: options alone will do.
pub open spec fn chart_where(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 26nat,
{
    match options(t, i + 1, false) {
        Some((j, any)) => if j < i {
            None
        } else if any && stage_end(t, j) {
            Some(j)
        } else {
            picked(t, j)
        },
        None => None,
    }
}

/// Whether an option, a macro or an aggregate starts at token `i`.
pub open spec fn aggregate_at(t: Seq<Tok>, i: int) -> bool {
    stats_option_at(t, i) || on(t, i, K::MACRO_TOKEN) || item_at(t, i)
}

/// `option | MACRO | item`.
pub open spec fn aggregate(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 22nat,
{
    if stats_option_at(t, i) {
        stats_option(t, i)
    } else if on(t, i, K::MACRO_TOKEN) {
        Some(i + 1)
    } else {
        item(t, i)
    }
}

// ---- The commands
/// `(","* (option | MACRO | item))* ","*`, up to the clauses: where it ends, and whether it read an
/// aggregate and an option, `any` and `some` of which were before. A `chart` needs an aggregate
/// before its `by`; to `stats` (`groups`) a `by` is the clause from the first.
pub open spec fn aggregates(
    t: Seq<Tok>,
    i: int,
    chart: bool,
    groups: bool,
    any: bool,
    some: bool,
) -> Option<(int, bool, bool)>
    decreases left(t, i), 26nat,
{
    let j = comma_run(t, i);
    if j < i {
        None
    } else if stage_end(t, j) || any && keyword(t, j, "over"@) || (any || groups) && keyword(t, j, "by"@)
        || any && chart && keyword(t, j, "where"@) {
        Some((j, any, some))
    } else if aggregate_at(t, j) {
        match aggregate(t, j) {
            Some(e) => if ahead(t, i, e) {
                let option = stats_option_at(t, j);
                aggregates(t, e, chart, groups, any || !option, some || option)
            } else {
                None
            },
            None => None,
        }
    } else {
        Some((j, any, some))
    }
}

/// `aggregates clauses where?`.
pub open spec fn stats_arguments(t: Seq<Tok>, i: int, chart: bool, geo: bool) -> Option<int>
    decreases left(t, i), 29nat,
{
    let groups = !chart && !geo;
    match aggregates(t, i, chart, groups, false, false) {
        Some((a, any, some)) => if a < i || !(any || groups && keyword(t, a, "by"@) || geo && some) {
            None
        } else {
            arguments_end(t, a, chart)
        },
        None => None,
    }
}

/// What follows the aggregates: the clauses, and a chart's `where`.
pub open spec fn arguments_end(t: Seq<Tok>, i: int, chart: bool) -> Option<int>
    decreases left(t, i), 28nat,
{
    match onward(i, clauses(t, i, chart)) {
        Some(e) => if chart && keyword(t, e, "where"@) {
            chart_where(t, e)
        } else {
            Some(e)
        },
        None => None,
    }
}

/// `"stats" arguments?`, at the command: of the chart family (`chart`, `timechart`), `geostats`, or
/// neither (`stats`, which alone takes no arguments at all).
pub open spec fn stats_command(t: Seq<Tok>, i: int, chart: bool, geo: bool) -> Option<int>
    decreases left(t, i), 30nat,
{
    if !chart && !geo && stage_end(t, i + 1) {
        Some(i + 1)
    } else {
        stats_arguments(t, i + 1, chart, geo)
    }
}

// ---- tstats
/// Whether token `i` starts the clause of `tstats`: `by`, or `groupby`, which only `tstats` (and
/// `mstats`) read so.
pub open spec fn tstats_grouping(t: Seq<Tok>, i: int) -> bool {
    keyword(t, i, "by"@) || keyword(t, i, "groupby"@)
}

/// Whether token `i` is one of the options that are keywords of `tstats`: in lower case, or in any
/// with its `=`.
pub open spec fn tstats_keyword_at(t: Seq<Tok>, i: int) -> bool {
    on(t, i, K::IDENT) && (t[i].text == "summariesonly"@ || t[i].text == "prestats"@ || t[i].text
        == "allow_old_summaries"@ || t[i].text == "fillnull_value"@ || on(t, i + 1, K::EQ) && (word(
        t,
        i,
        "summariesonly"@,
    ) || word(t, i, "prestats"@) || word(t, i, "allow_old_summaries"@) || word(
        t,
        i,
        "fillnull_value"@,
    )))
}

/// `(MACRO | KEYWORD "=" value | option)*`, before and after the aggregates of `tstats`.
pub open spec fn preamble(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 22nat,
{
    let next = if on(t, i, K::MACRO_TOKEN) {
        Some(i + 1)
    } else if tstats_keyword_at(t, i) {
        if on(t, i + 1, K::EQ) {
            option_value(t, i + 2)
        } else {
            None
        }
    } else {
        command_option(t, i)
    };
    if !on(t, i, K::MACRO_TOKEN) && !tstats_keyword_at(t, i) && !stats_option_at(t, i) {
        Some(i)
    } else {
        match next {
            Some(e) => if ahead(t, i, e) {
                preamble(t, e)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `item (","? item)*`, the aggregates of `tstats`, `any` of which were before: one comma at most
/// between two, none that ends them.
pub open spec fn measures(t: Seq<Tok>, i: int, any: bool) -> Option<int>
    decreases left(t, i), 22nat,
{
    let comma = any && on(t, i, K::COMMA);
    let j = if comma {
        i + 1
    } else {
        i
    };
    if tstats_grouping(t, j) {
        if any {
            Some(j)
        } else {
            None
        }
    } else if stage_end(t, j) || stats_option_at(t, j) || tstats_keyword_at(t, j) || !comma && (
    keyword(t, j, "from"@) || keyword(t, j, "where"@)) || on(t, j, K::MACRO_TOKEN) || !item_at(
        t,
        j,
    ) {
        if any && !comma {
            Some(j)
        } else {
            None
        }
    } else {
        match item(t, j) {
            Some(e) => if ahead(t, i, e) {
                measures(t, e, true)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `("from" ("datamodel" "=")? (FIELD | STRING))?`.
pub open spec fn model(t: Seq<Tok>, i: int) -> Option<int> {
    if !keyword(t, i, "from"@) {
        Some(i)
    } else {
        let named = if !word(t, i + 1, "datamodel"@) {
            Some(i + 1)
        } else if on(t, i + 2, K::EQ) {
            Some(i + 3)
        } else {
            None
        };
        match named {
            Some(n) => if field(t, n) {
                Some(name_end(t, n))
            } else if on(t, n, K::STRING_TOKEN) {
                Some(n + 1)
            } else {
                None
            },
            None => None,
        }
    }
}

/// The terms after the `where` of a `tstats`.
pub open spec fn where_terms(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 11nat,
{
    if starts_search(t, i) {
        search(t, i, true, true)
    } else {
        None
    }
}

/// `("where" search)?`, the search not empty, and ended by a `by`.
pub open spec fn filtered(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 12nat,
{
    if !keyword(t, i, "where"@) {
        Some(i)
    } else {
        where_terms(t, i + 1)
    }
}

/// `(("by" | "groupby") ...)?`, with the options that may lead in `tstats`.
pub open spec fn tstats_by(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 26nat,
{
    if tstats_grouping(t, i) {
        by_clause(t, i, false, true)
    } else {
        Some(i)
    }
}

/// `preamble measures preamble`, what a `tstats` counts.
pub open spec fn counted(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 27nat,
{
    match onward(i, preamble(t, i)) {
        Some(a) => match onward(i, measures(t, a, false)) {
            Some(b) => preamble(t, b),
            None => None,
        },
        None => None,
    }
}

/// The `where` and the `by` after what a `tstats` counts in.
pub open spec fn restricted(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 27nat,
{
    match onward(i, filtered(t, i)) {
        Some(e) => tstats_by(t, e),
        None => None,
    }
}

/// `model filtered by?`, where a `tstats` counts.
pub open spec fn narrowed(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 28nat,
{
    match onward(i, model(t, i)) {
        Some(d) => restricted(t, d),
        None => None,
    }
}

/// `"tstats" counted narrowed`, at the command.
pub open spec fn tstats_command(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 29nat,
{
    match onward(i, counted(t, i + 1)) {
        Some(c) => narrowed(t, c),
        None => None,
    }
}

} // verus!

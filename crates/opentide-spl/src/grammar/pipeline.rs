//! The pipeline: stages between pipes, in a query and in a subsearch.

use super::stats::{stats_command, tstats_command};
use super::words::keyword;
use super::{
    assignments, condition, directive, exactly, compares, left, loose, on, onward, reserved, search,
    spells, starts_term, word,
};
use crate::syntax::SyntaxKind as K;
use opentide_parse::Tok;
use vstd::prelude::*;

verus! {

pub uninterp spec fn table_named(text: Seq<char>) -> bool;
pub uninterp spec fn table_command(t: Seq<Tok>, i: int) -> Option<int>;
pub uninterp spec fn rest_named(text: Seq<char>) -> bool;
pub uninterp spec fn rest_catalogued(text: Seq<char>) -> bool;
pub uninterp spec fn rest_command(t: Seq<Tok>, i: int, first: bool) -> Option<int>;
pub uninterp spec fn rest_catalog(t: Seq<Tok>, i: int) -> Option<int>;

/// Whether `text` is a command of the chart family, whose series a `where` may cut.
pub open spec fn charts(text: Seq<char>) -> bool {
    spells(text, "chart"@) || spells(text, "timechart"@) || spells(text, "sichart"@) || spells(
        text,
        "sitimechart"@,
    )
}

/// Whether `text` is a command of the stats family.
pub open spec fn aggregates(text: Seq<char>) -> bool {
    charts(text) || spells(text, "stats"@) || spells(text, "eventstats"@) || spells(
        text,
        "streamstats"@,
    ) || spells(text, "sistats"@) || spells(text, "geostats"@)
}

/// Whether `text` is a command that has a rule, or one of the catalogue's.
pub open spec fn known(text: Seq<char>) -> bool {
    spells(text, "search"@) || spells(text, "where"@) || spells(text, "eval"@) || spells(
        text,
        "tstats"@,
    ) || spells(text, "mstats"@) || aggregates(text) || table_named(text) || rest_named(text)
        || rest_catalogued(text)
}

/// Whether the body of a subsearch, or a query's, ends at token `i`.
pub open spec fn ends(t: Seq<Tok>, i: int, sub: bool) -> bool {
    i >= t.len() || sub && on(t, i, K::R_BRACKET)
}

/// Whether more of a stage follows the macro at token `i`: a term, or a comma.
pub open spec fn goes_on(t: Seq<Tok>, i: int) -> bool {
    starts_term(t, i + 1) || reserved(t, i + 1) || on(t, i + 1, K::COMMA)
}

/// `stage: MACRO | terms | name arguments`, where a command stands: a macro may be the whole stage,
/// or its start. What follows a macro is read as terms, whatever it stands for.
pub open spec fn command(t: Seq<Tok>, i: int, first: bool) -> Option<int>
    decreases left(t, i), 30nat,
{
    if on(t, i, K::MACRO_TOKEN) {
        if goes_on(t, i) {
            search(t, i, false, false)
        } else {
            Some(i + 1)
        }
    } else if !on(t, i, K::IDENT) || reserved(t, i) {
        None
    } else {
        named(t, i, first)
    }
}

/// The command whose name is token `i`, in any case.
pub open spec fn named(t: Seq<Tok>, i: int, first: bool) -> Option<int>
    decreases left(t, i), 29nat,
{
    let name = t[i].text;
    if !on(t, i, K::IDENT) {
        None
    } else if spells(name, "search"@) {
        search(t, i + 1, false, false)
    } else if spells(name, "where"@) {
        condition(t, i + 1)
    } else if spells(name, "eval"@) {
        assignments(t, i + 1)
    } else if spells(name, "tstats"@) || spells(name, "mstats"@) {
        tstats_command(t, i)
    } else if aggregates(name) {
        stats_command(t, i, charts(name), spells(name, "geostats"@))
    } else if table_named(name) {
        table_command(t, i)
    } else if rest_named(name) {
        rest_command(t, i, first)
    } else {
        rest_catalog(t, i)
    }
}

/// Whether token `i` makes the word before it a field, at the head of a stage.
pub open spec fn heads_comparison(t: Seq<Tok>, i: int) -> bool {
    compares(t, i) || loose(t, i) || exactly(t, i, "IN"@) && on(t, i + 1, K::L_PAREN)
}

/// Whether the first stage of a subsearch is terms: whatever is no name, and a name that is no
/// command and is compared. Splunk runs a command there and nothing else, and `crate::check` says
/// so of the terms.
pub open spec fn bare(t: Seq<Tok>, i: int) -> bool {
    if on(t, i, K::IDENT) {
        exactly(t, i, "NOT"@) || directive(t, i) || !known(t[i].text) && heads_comparison(t, i + 1)
    } else {
        starts_term(t, i) && !on(t, i, K::MACRO_TOKEN)
    }
}

/// The first stage, `piped` when a pipe is before it. A query that starts with none starts with
/// terms, also after `search`; a field of that name is one: `search=5`.
pub open spec fn first_stage(t: Seq<Tok>, i: int, sub: bool, piped: bool) -> Option<int>
    decreases left(t, i), 31nat,
{
    if ends(t, i, sub) {
        None
    } else if sub && bare(t, i) {
        search(t, i, false, false)
    } else if sub || piped {
        command(t, i, true)
    } else if word(t, i, "search"@) && !heads_comparison(t, i + 1) {
        search(t, i + 1, false, false)
    } else {
        search(t, i, false, false)
    }
}

/// `("|" stage)* "|"?`, after a stage. Splunk skips an empty last stage, but in a subsearch.
pub open spec fn stages(t: Seq<Tok>, i: int, sub: bool) -> Option<int>
    decreases left(t, i), 0nat,
{
    if ends(t, i, sub) {
        Some(i)
    } else if !on(t, i, K::PIPE) {
        None
    } else if ends(t, i + 1, sub) {
        if sub {
            None
        } else {
            Some(i + 1)
        }
    } else {
        match onward(i + 1, command(t, i + 1, false)) {
            Some(e) => stages(t, e, sub),
            None => None,
        }
    }
}

/// `pipeline: "|"? first_stage ("|" stage)* "|"?`.
pub open spec fn pipeline(t: Seq<Tok>, i: int, sub: bool) -> Option<int>
    decreases left(t, i), 32nat,
{
    let start = if on(t, i, K::PIPE) {
        i + 1
    } else {
        i
    };
    match onward(i, first_stage(t, start, sub, on(t, i, K::PIPE))) {
        Some(e) => stages(t, e, sub),
        None => None,
    }
}

/// Whether the grammar accepts the tokens `t` as a query.
pub open spec fn accepts(t: Seq<Tok>) -> bool {
    pipeline(t, 0, false) is Some
}

} // verus!

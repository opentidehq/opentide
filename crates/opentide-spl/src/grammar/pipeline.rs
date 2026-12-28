//! The pipeline: stages between pipes, in a query and in a subsearch.

use super::stats::{stats_command, tstats_command};
use super::{
    ahead, assignments, compares, condition, directive, exactly, left, loose, on, onward, reserved,
    rest, search, spells, starts_term, table, word,
};
use crate::syntax::SyntaxKind as K;
use opentide_parse::Tok;
use vstd::prelude::*;

verus! {

/// Whether `text` is a command of the chart family, whose series a `where` may cut.
pub open spec fn charts(text: Seq<char>) -> bool {
    spells(text, "chart"@) || spells(text, "timechart"@) || spells(text, "sichart"@) || spells(
        text,
        "sitimechart"@,
    )
}

/// Whether `text` is `geostats`.
pub open spec fn geo(text: Seq<char>) -> bool {
    !charts(text) && spells(text, "geostats"@)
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
    filters(text) || aggregates(text) || table::named(text) || rest::named(text)
        || rest::catalogued(text)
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
    decreases left(t, i), 43nat,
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
    decreases left(t, i), 42nat,
{
    let name = t[i].text;
    if !on(t, i, K::IDENT) {
        None
    } else if table::named(name) {
        table::command(t, i)
    } else if rest::named(name) {
        rest::command(t, i, first)
    } else if filters(name) {
        filter(t, i)
    } else if aggregates(name) {
        stats_command(t, i, charts(name), geo(name))
    } else {
        rest::catalog(t, i)
    }
}

/// `search`, `where`, `eval`, `tstats` or `mstats`.
pub open spec fn filters(text: Seq<char>) -> bool {
    spells(text, "search"@) || spells(text, "where"@) || spells(text, "eval"@) || spells(
        text,
        "tstats"@,
    ) || spells(text, "mstats"@)
}

/// One of the commands that `filters` names.
pub open spec fn filter(t: Seq<Tok>, i: int) -> Option<int>
    decreases left(t, i), 41nat,
{
    let name = t[i].text;
    if spells(name, "search"@) {
        search(t, i + 1, false, false)
    } else if spells(name, "where"@) {
        condition(t, i + 1)
    } else if spells(name, "eval"@) {
        assignments(t, i + 1)
    } else {
        tstats_command(t, i)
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
    decreases left(t, i), 44nat,
{
    if ends(t, i, sub) {
        None
    } else if sub && bare(t, i) {
        search(t, i, false, false)
    } else if sub || piped {
        command(t, i, true)
    } else if word(t, i, "search"@) && !heads_comparison(t, i + 1) {
        search(t, i + 1, false, false)
    } else if on(t, i, K::MACRO_TOKEN) && !goes_on(t, i) {
        Some(i + 1)
    } else {
        search(t, i, false, false)
    }
}

/// `"|" command?`, after a stage that ended before the pipeline does. Splunk skips an empty last
/// stage, but in a subsearch.
pub open spec fn stage(t: Seq<Tok>, i: int, sub: bool) -> Option<int>
    decreases left(t, i), 43nat,
{
    if !on(t, i, K::PIPE) {
        None
    } else if !ends(t, i + 1, sub) {
        command(t, i + 1, false)
    } else if sub {
        None
    } else {
        Some(i + 1)
    }
}

/// `stage*`, to the end of the pipeline.
pub open spec fn stages(t: Seq<Tok>, i: int, sub: bool) -> Option<int>
    decreases left(t, i), 44nat,
{
    if ends(t, i, sub) {
        Some(i)
    } else {
        match stage(t, i, sub) {
            Some(e) => if ahead(t, i, e) {
                stages(t, e, sub)
            } else {
                None
            },
            None => None,
        }
    }
}

/// `pipeline: "|"? first_stage ("|" stage)* "|"?`.
pub open spec fn pipeline(t: Seq<Tok>, i: int, sub: bool) -> Option<int>
    decreases left(t, i), 45nat,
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

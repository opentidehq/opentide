//! The arguments of a command that Splunk refuses before the search runs: `spl_command_arguments`.
//!
//! The grammar reads the shape of a command. What is wrong here has the right shape: a field listed
//! twice (`dedup a a`), an aggregate that is none (`stats count a`), two results of one name
//! (`stats sum(a) as x avg(a) as x`), a wildcard renamed to a plain name (`rename x* as a`). The
//! rules are measured on Splunk 10.6.1 (#5109), which stops at a command's first mistake, and so
//! does this.
//!
//! What is not known is never reported: a macro may stand for any argument, and a `$token$` or a
//! `<<FIELD>>` for any part of a name.
//!
//! Verus: out of scope (rule 4): it reads a `rowan` tree, and a wrong rule is a wrong belief about
//! Splunk, which `scripts/engine/oracles/short.py` finds

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use opentide_core::{Diagnostic, LineIndex, codes};
use opentide_parse::rowan::{GreenNodeData, GreenTokenData, Language as _, NodeOrToken, TextRange};

use crate::check::{quoted, shown};
use crate::syntax::{Lang, SyntaxKind as K, SyntaxNode};

mod rest;

/// What is wrong with a command, and where.
struct Finding {
    code: &'static str,
    message: String,
    range: TextRange,
}

impl Finding {
    fn new(message: String, range: TextRange) -> Self {
        Self {
            code: codes::SPL_COMMAND_ARGUMENTS,
            message: format!("Splunk refuses this: {message}"),
            range,
        }
    }
}

/// Reports the first argument Splunk refuses of each command of `nodes`. `broken` are the ranges a
/// syntax error spoils: it is reported already, and Splunk stops there.
// unproved(pending #5394)
pub(crate) fn collect(
    nodes: &[SyntaxNode],
    broken: &[(usize, usize)],
    lines: &LineIndex<'_>,
    out: &mut Vec<Diagnostic>,
) {
    // Sorted, each with the furthest end so far: the last that starts before a command's end says
    // whether one reaches the command.
    let mut broken = broken.to_vec();
    broken.sort_unstable();
    let mut furthest = 0;
    for (_, to) in &mut broken {
        furthest = furthest.max(*to);
        *to = furthest;
    }
    let is_broken = |node: &SyntaxNode| {
        let range = node.text_range();
        let before = broken.partition_point(|(from, _)| *from <= usize::from(range.end()));
        before > 0 && usize::from(range.start()) <= broken[before - 1].1
    };
    let mut term = None;
    for node in nodes {
        let found = match node.kind() {
            K::STATS_COMMAND | K::TSTATS_COMMAND => stats(node),
            K::DEDUP_COMMAND => dedup(node),
            K::RENAME_COMMAND => rename(node),
            K::SORT_COMMAND => sort(node),
            K::HEAD_COMMAND | K::TAIL_COMMAND => head(node),
            K::CATALOG_COMMAND => catalog(node),
            K::REX_COMMAND => rex(node),
            K::JOIN_COMMAND
            | K::LOOKUP_COMMAND
            | K::INPUTLOOKUP_COMMAND
            | K::OUTPUTLOOKUP_COMMAND
            | K::FOREACH_COMMAND
            | K::SPATH_COMMAND
            | K::TOJSON_COMMAND => rest::check(node),
            K::FILLNULL_COMMAND => fillnull(node),
            K::MVEXPAND_COMMAND => mvexpand(node),
            K::MAKEMV_COMMAND => makemv(node),
            K::FIELD_VALUE | K::IN_CLAUSE => {
                let before = term.replace(node);
                before.and_then(|before| joined_by_a_blank(before, node))
            }
            _ => None,
        };
        if let Some(found) = found
            && !is_broken(node)
        {
            out.push(Diagnostic::error(
                found.code,
                found.message,
                lines.range(shown(found.range)),
            ));
        }
    }
}

/// `text` in lower case, which allocates only where it is not.
fn lowercase(text: &str) -> Cow<'_, str> {
    if text.bytes().any(|b| b.is_ascii_uppercase()) {
        Cow::Owned(text.to_ascii_lowercase())
    } else {
        Cow::Borrowed(text)
    }
}

/// The command's own word, in lower case.
pub(crate) fn command_word(node: &SyntaxNode) -> Cow<'_, str> {
    let green = node.green();
    let mut first = green.children().next();
    // A command the grammar has no rule of its own for has its word in a node.
    while let Some(NodeOrToken::Node(inner)) = first {
        first = inner.children().next();
    }
    first
        .and_then(NodeOrToken::into_token)
        .map(|t| lowercase(t.text()))
        .unwrap_or_default()
}

/// A node's text as Splunk names it: without spaces and comments between its tokens, and without
/// the double quotes of a string. Single quotes are part of a name.
///
/// Read from the green tree, which makes no cursor for a node or a token.
fn plain(node: &SyntaxNode) -> Cow<'_, str> {
    plain_text(node.green())
}

/// [`plain`] in the green tree.
// unproved(pending #5394)
fn plain_text(green: &GreenNodeData) -> Cow<'_, str> {
    let mut children = green.children();
    if let (Some(NodeOrToken::Token(only)), None) = (children.next(), children.next()) {
        return Cow::Borrowed(shown_part(only));
    }
    let mut out = String::with_capacity(usize::from(green.text_len()));
    // Not a recursion: a call may be nested deep.
    let mut open = vec![green.children()];
    while let Some(children) = open.last_mut() {
        match children.next() {
            Some(NodeOrToken::Node(inner)) => open.push(inner.children()),
            Some(NodeOrToken::Token(token)) => out.push_str(shown_part(token)),
            None => {
                open.pop();
            }
        }
    }
    Cow::Owned(out)
}

/// What a token adds to its node's name.
fn shown_part(token: &GreenTokenData) -> &str {
    match Lang::kind_from_raw(token.kind()) {
        K::WHITESPACE | K::COMMENT => "",
        K::STRING_TOKEN => token.text().trim_matches('"'),
        _ => token.text(),
    }
}

/// Whether a name is not all there: it holds a `$token$` or a `<<FIELD>>`.
fn templated(name: &str) -> bool {
    name.contains('$') || name.contains("<<")
}

fn stars(name: &str) -> usize {
    name.bytes().filter(|b| *b == b'*').count()
}

// ------------------------------------------------------- the stats family

#[derive(Clone, Copy, PartialEq, Eq)]
enum Family {
    /// `stats`, `eventstats`, `streamstats`, `sistats` and `geostats`.
    Stats,
    /// `chart` and `sichart`.
    Chart,
    /// `timechart` and `sitimechart`, which group by `_time` too.
    Time,
    Tstats,
}

/// The aggregates of `stats`. Percentiles ([`percentile`]) and `per_*` ([`PER`]) are apart.
const AGGREGATES: &[&str] = &[
    "all",
    "avg",
    "c",
    "count",
    "dc",
    "default",
    "distinct_count",
    "earliest",
    "earliest_time",
    "estdc",
    "estdc_error",
    "first",
    "last",
    "latest",
    "latest_time",
    "list",
    "max",
    "mean",
    "median",
    "min",
    "mode",
    "range",
    "rate",
    "rate_avg",
    "rate_sum",
    "sparkline",
    "stdev",
    "stdevp",
    "sum",
    "sumsq",
    "values",
    "var",
    "varp",
];

/// Several aggregates at once, which only `stats` and its like take, and never with a new name.
const SEVERAL: &[&str] = &["all", "default"];

/// The aggregates only `timechart` has.
const PER: &[&str] = &["per_day", "per_hour", "per_minute", "per_second"];

/// The aggregates of `stats` that `tstats` does not have.
const NOT_IN_TSTATS: &[&str] = &[
    "all",
    "default",
    "estdc_error",
    "list",
    "rate_avg",
    "rate_sum",
    "sparkline",
];

/// The aggregates `sparkline` draws.
const OF_SPARKLINE: &[&str] = &[
    "avg",
    "c",
    "count",
    "dc",
    "distinct_count",
    "estdc",
    "max",
    "mean",
    "min",
    "range",
    "stdev",
    "stdevp",
    "sum",
    "sumsq",
    "var",
    "varp",
];

/// The aggregates `tstats` takes of `_time`.
const OF_TIME: &[&str] = &["count", "earliest", "latest", "max", "min", "range"];

/// A percentile's kind and its number, when `name` starts as one: `p95`, `perc99.9`,
/// `upperperc95`. The number is none where it is no number from 0 up to 100.
fn percentile(name: &str) -> Option<(&'static str, Option<f64>)> {
    let (kind, rest) = [
        ("exactperc", "exactperc"),
        ("upperperc", "upperperc"),
        ("perc", "perc"),
    ]
    .iter()
    .find_map(|(prefix, kind)| Some((*kind, name.strip_prefix(prefix)?)))
    .or_else(|| {
        let rest = name.strip_prefix('p')?;
        rest.starts_with(|c: char| c.is_ascii_digit())
            .then_some(("perc", rest))
    })?;
    let number = rest
        .parse::<f64>()
        .ok()
        .filter(|n| (0.0..100.0).contains(n));
    Some((kind, number))
}

/// The `eval(...)` an aggregate is over, if any: `count(eval(x > 1))`.
fn eval_argument(call: &SyntaxNode) -> Option<SyntaxNode> {
    call.children().skip(1).find(calls_eval)
}

/// Whether `node` is a call of `eval`.
pub(crate) fn calls_eval(node: &SyntaxNode) -> bool {
    node.kind() == K::FUNCTION_CALL
        && node
            .green()
            .children()
            .find_map(NodeOrToken::into_node)
            .is_some_and(|callee| {
                let mut parts = callee.children();
                parts
                    .next()
                    .and_then(NodeOrToken::into_token)
                    .is_some_and(|t| t.text() == "eval")
                    && parts.next().is_none()
            })
}

fn callee(call: &SyntaxNode) -> Option<String> {
    call.first_child().map(|n| plain(&n).into_owned())
}

/// Whether `node` is the `eval(...)` an aggregate is over.
pub(crate) fn is_aggregate_eval(node: &SyntaxNode) -> bool {
    calls_eval(node)
        && node.parent().is_some_and(|p| {
            p.kind() == K::FUNCTION_CALL
                && p.ancestors()
                    .skip(1)
                    .find(|a| a.kind() != K::FUNCTION_CALL)
                    .is_some_and(|a| {
                        a.kind() == K::AGGREGATE_ITEM
                            // `geostats` does not check the types.
                            && a.parent().is_none_or(|c| *command_word(&c) != *"geostats")
                    })
        })
}

/// The options `stats`, `eventstats` and `sistats` take. Splunk documents only some of them: these
/// are all it took of 106,000 words.
const STATS_OPTIONS: &[&str] = &[
    "allnum",
    "dedup_splitvals",
    "delim",
    "force_prestats",
    "limit",
    "partition_fields",
    "partitions",
    "prestats_as_events",
    "reset_after_preview",
];

/// The options `streamstats` takes beside them.
const STREAMSTATS_OPTIONS: &[&str] = &[
    "current",
    "global",
    "reset_after",
    "reset_before",
    "reset_on_change",
    "time_window",
    "window",
];

/// The options `chart` and `timechart` take.
const CHART_OPTIONS: &[&str] = &[
    "agg",
    "avoidgaps",
    "cont",
    "convert_to_nums",
    "dedup_splitvals",
    "fixedrange",
    "force_prestats",
    "format",
    "limit",
    "nullstr",
    "otherstr",
    "partial",
    "partition_fields",
    "partitions",
    "prestats_as_events",
    "sep",
    "usenull",
    "useother",
];

/// The options that cut the axis: `chart` takes them after its axis, or anywhere when `over` names
/// the axis, and `timechart` anywhere.
const AXIS_OPTIONS: &[&str] = &["aligntime", "bins", "end", "minspan", "span", "start"];

/// The options `geostats` takes, measured on Splunk 10.6.1.
const GEOSTATS_OPTIONS: &[&str] = &[
    "allnum",
    "binspanlat",
    "binspanlong",
    "dedup_splitvals",
    "delim",
    "force_prestats",
    "globallimit",
    "latfield",
    "limit",
    "locallimit",
    "longfield",
    "maxzoomlevel",
    "outputlatfield",
    "outputlongfield",
    "partition_fields",
    "partitions",
    "prestats_as_events",
    "reset_after_preview",
    "translatetoxy",
];

/// The options `tstats` takes, beside the `span` of its `by`.
const TSTATS_OPTIONS: &[&str] = &[
    "allow_old_summaries",
    "append",
    "chunk_size",
    "fillnull_value",
    "include_reduced_buckets",
    "local",
    "prestats",
    "summariesonly",
    "use_summary_index_values",
];

/// The options `mstats` takes.
const MSTATS_OPTIONS: &[&str] = &[
    "append",
    "backfill",
    "chart",
    "chunk_size",
    "every",
    "fillnull_value",
    "prestats",
    "span",
    "update_period",
];

/// The aggregates of `mstats`, beside the percentiles.
const OF_MSTATS: &[&str] = &[
    "avg",
    "c",
    "count",
    "earliest",
    "earliest_time",
    "latest",
    "latest_time",
    "max",
    "mean",
    "median",
    "min",
    "range",
    "rate",
    "rate_avg",
    "rate_sum",
    "stdev",
    "stdevp",
    "sum",
    "sumsq",
    "var",
    "varp",
];

/// Those of the options above that are booleans.
const BOOLEANS: &[&str] = &[
    "allnum",
    "allow_old_summaries",
    "append",
    "avoidgaps",
    "backfill",
    "chart",
    "cont",
    "convert_to_nums",
    "current",
    "dedup_splitvals",
    "fixedrange",
    "force_prestats",
    "global",
    "include_reduced_buckets",
    "local",
    "partial",
    "prestats",
    "prestats_as_events",
    "reset_after_preview",
    "reset_on_change",
    "summariesonly",
    "translatetoxy",
    "use_summary_index_values",
    "usenull",
    "useother",
];

/// An option a command of the stats family does not take, or a value that is no boolean.
// unproved(pending #5394)
fn stats_options(options: &[Given<'_>], clauses: &Clauses, word: &str) -> Option<Finding> {
    let over = clauses.over.is_some();
    let charts = matches!(word, "chart" | "sichart" | "timechart" | "sitimechart");
    for given in options {
        let (option, place) = (given.node, given.place);
        let on_axis = place == Place::Axis;
        let name: &str = &given.name;
        let has = |names: &[&str]| names.contains(&name);
        let taken = match word {
            // A chart's `where` takes no option of the axis.
            _ if place == Place::Where => has(CHART_OPTIONS),
            "stats" | "eventstats" | "sistats" => has(STATS_OPTIONS),
            "streamstats" => has(STATS_OPTIONS) || has(STREAMSTATS_OPTIONS),
            "chart" | "sichart" => has(CHART_OPTIONS) || (on_axis || over) && has(AXIS_OPTIONS),
            "timechart" | "sitimechart" => has(CHART_OPTIONS) || has(AXIS_OPTIONS),
            "geostats" => has(GEOSTATS_OPTIONS),
            "tstats" => has(TSTATS_OPTIONS) || on_axis && name == "span",
            // `chart.<option>` hands an option of `chart` to `mstats chart=t`.
            "mstats" => {
                has(MSTATS_OPTIONS)
                    || name
                        .strip_prefix("chart.")
                        .is_some_and(|of| CHART_OPTIONS.contains(&of) || AXIS_OPTIONS.contains(&of))
            }
            _ => return None,
        };
        if templated(name) {
            continue;
        }
        if !taken {
            let hint = match (name, word) {
                (_, "chart" | "sichart") if has(AXIS_OPTIONS) => {
                    "; write it after the field that `by` names"
                }
                ("span", _) => "; cut the time into spans first, with `bin _time span=...`",
                _ => "",
            };
            return Some(Finding::new(
                format!("`{word}` takes no option `{}` here{hint}", quoted(name)),
                option.text_range(),
            ));
        }
        if has(BOOLEANS)
            && let Some(found) = not_boolean(option)
        {
            return Some(found);
        }
        // A chart's limit may be `top5`.
        if (has(&[
            "chunk_size",
            "globallimit",
            "locallimit",
            "partitions",
            "update_period",
            "window",
        ]) || has(&["limit"]) && !charts)
            && let Some(found) = not_a_count(option)
        {
            return Some(found);
        }
        // A chart's limit is a number, or how many of the highest or the lowest.
        if charts
            && name == "limit"
            && let Some(found) = not_a_limit(option)
        {
            return Some(found);
        }
        if has(&["reset_after", "reset_before"])
            && let Some(found) = spread(option)
        {
            return Some(found);
        }
    }
    None
}

/// Where an option of a stats command is written.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    /// Among the aggregates.
    Command,
    /// After `over` or `by`.
    Axis,
    /// In a chart's `where`.
    Where,
}

/// One option of a stats command.
struct Given<'n> {
    node: &'n SyntaxNode,
    place: Place,
    /// Its name, in lower case.
    name: Cow<'n, str>,
}

/// The options of a command, those of its clauses among them: read once, and nothing is allocated
/// for a command without one.
// unproved(pending #5394)
fn options<'n>(children: &'n [SyntaxNode], clauses: &'n Clauses) -> Vec<Given<'n>> {
    let mut found = Vec::new();
    let of = |clause: &'n Option<Clause>| clause.as_ref().map_or(&[][..], |c| &c.children);
    for (nodes, place) in [
        (children, Place::Command),
        (of(&clauses.over), Place::Axis),
        (of(&clauses.by), Place::Axis),
        (of(&clauses.filter), Place::Where),
    ] {
        let mut after_prefix = false;
        for node in nodes {
            let kind = node.kind();
            // What is glued to `PREFIX(...)` is no option to Splunk, which takes the search.
            if matches!(kind, K::COMMAND_OPTION | K::TSTATS_OPTION)
                && !(after_prefix
                    && node
                        .prev_sibling_or_token()
                        .is_some_and(|before| before.kind() == K::PREFIX_CLAUSE))
            {
                let mut name = option_name(node);
                if name.bytes().any(|b| b.is_ascii_uppercase()) {
                    name.to_mut().make_ascii_lowercase();
                }
                found.push(Given { node, place, name });
            }
            after_prefix = kind == K::PREFIX_CLAUSE;
        }
    }
    found
}

/// An option given twice. A chart's options of the axis are each field's own.
// unproved(pending #5394)
fn repeated(options: &[Given<'_>], family: Family) -> Option<Finding> {
    if options.len() < 2 {
        return None;
    }
    let charts = matches!(family, Family::Chart | Family::Time);
    let mut seen = BTreeSet::new();
    for given in options {
        let name: &str = &given.name;
        if templated(name) || charts && AXIS_OPTIONS.contains(&name) {
            continue;
        }
        if !seen.insert(name) {
            let message = format!("write the option `{}` once", quoted(name));
            return Some(Finding::new(message, given.node.text_range()));
        }
    }
    None
}

/// `reset_after=a=0 AND b=1`, `reset_after = (a=1)`: Splunk reads the condition
/// as one word, which a blank ends unless a parenthesis or the whole word's quotes hold it.
/// A field alone is no condition.
// unproved(pending #5394)
fn spread(option: &SyntaxNode) -> Option<Finding> {
    let value = option.children().nth(1)?;
    let text = option.text().to_string();
    let own = value.text().to_string();
    let glued = text
        .strip_suffix(own.as_str())
        .is_some_and(|head| head.ends_with('=') && !head.contains(char::is_whitespace));
    let held = matches!(value.kind(), K::PAREN_EXPR | K::STR | K::MACRO_CALL);
    let cut = (!held).then(|| cut_at_a_blank(&value)).flatten();
    let name = quoted(&option_name(option));
    // `(a=1)count`: Splunk reads on, to a blank or a comma.
    let runs_on = option.next_sibling_or_token().is_some_and(|next| {
        !matches!(
            next.kind(),
            K::WHITESPACE | K::COMMA | K::COMMENT | K::MACRO_CALL | K::SUBSEARCH
        ) && !next.to_string().starts_with('$')
    });
    let message = if runs_on {
        format!("leave a blank after the condition of `{name}`")
    } else if glued && cut == Some(true) {
        format!(
            "it drops the quotes and cuts the condition of `{name}` at the blank; quote the whole condition: `{name}=\"...\"`"
        )
    } else if !glued || cut.is_some() {
        format!(
            "write the condition of `{name}` in parentheses, right after the `=`: `{name}=(...)`"
        )
    } else if value.kind() == K::IDENTIFIER && !templated(&own) {
        format!("`{name}` needs a condition, and `{}` is none", quoted(&own))
    } else {
        return None;
    };
    Some(Finding::new(message, option.text_range()))
}

/// A chart's `limit` that is no count: `-1`, `top`, `5a`.
// unproved(pending #5394)
fn not_a_limit(option: &SyntaxNode) -> Option<Finding> {
    let value = value_of(option)?;
    let count = value.trim_matches('"').to_ascii_lowercase();
    let number = count
        .strip_prefix("top")
        .or_else(|| count.strip_prefix("bottom"))
        .unwrap_or(&count);
    (!is_count(number)).then(|| {
        Finding::new(
            format!(
                "`limit` must be a whole number, `top<n>` or `bottom<n>`, not `{}`",
                quoted(&value)
            ),
            option.text_range(),
        )
    })
}

/// Whether Splunk reads `value` as a whole number: blanks and a `+` may lead it.
fn is_count(value: &str) -> bool {
    let value = value.trim_start();
    let digits = value.strip_prefix('+').unwrap_or(value);
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

/// A stats command's count, such as `limit` of `stats`, that is no whole number.
// unproved(pending #5394)
fn not_a_count(option: &SyntaxNode) -> Option<Finding> {
    let value = value_of(option)?;
    (!is_count(&value)).then(|| {
        Finding::new(
            format!(
                "`{}` must be a whole number from 0, not `{}`",
                option_name(option),
                quoted(&value)
            ),
            option.text_range(),
        )
    })
}

/// Where Splunk cuts a reset's condition short: at a blank outside parentheses. It drops the
/// quotes of a value, so a blank between them cuts too: `Some(true)`.
// unproved(pending #5394)
fn cut_at_a_blank(value: &SyntaxNode) -> Option<bool> {
    let mut depth = 0_usize;
    for token in value
        .descendants_with_tokens()
        .filter_map(NodeOrToken::into_token)
    {
        match token.kind() {
            K::L_PAREN => depth += 1,
            K::R_PAREN => depth = depth.saturating_sub(1),
            K::WHITESPACE if depth == 0 => return Some(false),
            K::STRING_TOKEN if depth == 0 && token.text().contains(char::is_whitespace) => {
                return Some(true);
            }
            _ => {}
        }
    }
    None
}

/// Whether a part may be an open `PREFIX(`, or hold a word with no blank after it.
// unproved(pending #5394)
fn may_run_together(part: &GreenNodeData) -> bool {
    let kind = |raw| Lang::kind_from_raw(raw);
    if kind(part.kind()) == K::PREFIX_CLAUSE
        && !part.children().any(|c| kind(c.kind()) == K::R_PAREN)
    {
        return true;
    }
    let mut after_word = false;
    part.children().any(|c| {
        let kind = kind(c.kind());
        let glued = after_word && kind != K::WHITESPACE;
        after_word = matches!(kind, K::AS_KW | K::BY_KW | K::OVER_KW);
        glued
    })
}

/// `by"host"`, which Splunk reads as one word, and a `PREFIX(` that is never closed. `tstats`
/// takes both.
// unproved(pending #5394)
fn run_together(children: &[SyntaxNode]) -> Option<Finding> {
    // Looked for in the green tree first, which makes no cursor for a part.
    let suspect = |child: &&SyntaxNode| {
        let green = child.green();
        may_run_together(green)
            || green
                .children()
                .filter_map(NodeOrToken::into_node)
                .any(may_run_together)
    };
    let parts = children
        .iter()
        .filter(suspect)
        .flat_map(|child| std::iter::once(child.clone()).chain(child.children()));
    for part in parts {
        if part.kind() == K::PREFIX_CLAUSE
            && !part.children_with_tokens().any(|c| c.kind() == K::R_PAREN)
            && !part.descendants().any(|n| n.kind() == K::MACRO_CALL)
        {
            let message = "write `)` to close `PREFIX(`".to_owned();
            return Some(Finding::new(message, part.text_range()));
        }
        let glued = part.children_with_tokens().find(|c| {
            matches!(c.kind(), K::AS_KW | K::BY_KW | K::OVER_KW)
                && c.next_sibling_or_token()
                    .is_some_and(|next| next.to_string().starts_with('"'))
        });
        if let Some(word) = glued {
            let written = word.to_string();
            let message = format!("leave a blank after `{}`", quoted(&written));
            return Some(Finding::new(message, word.text_range()));
        }
    }
    None
}

/// What a chart's `where` cannot read: it ranks or cuts the series of a
/// split-by field by their aggregate. Splunk reads it only where it splits by one and computes one.
// unproved(pending #5394)
fn filtered(
    children: &[SyntaxNode],
    clauses: &Clauses,
    family: Family,
    word: &str,
) -> Option<Finding> {
    let filter = clauses.filter.as_ref()?;
    if clauses.by.is_none() {
        // A macro may hold the `by`.
        return (!children.iter().any(unknown_arguments)).then(|| {
            Finding::new(
                format!("`where` picks among the series of `by`; `{word}` has no `by` before it"),
                filter.node.text_range(),
            )
        });
    }
    // `chart` splits its series by a second field only.
    if family == Family::Chart && clauses.fields().len() != 2 || !one_aggregate(children) {
        return None;
    }
    let mut parts = filter
        .children
        .iter()
        .filter(|n| n.kind() != K::COMMAND_OPTION);
    let subject = parts.next()?;
    let written = plain(subject);
    let name = written.trim_matches('"').to_ascii_lowercase();
    let aggregate = percentile(&name).is_some()
        || AGGREGATES.binary_search(&name.as_str()).is_ok() && !SEVERAL.contains(&name.as_str());
    if !aggregate && !templated(&name) {
        let message = format!(
            "`where` of `{word}` takes an aggregate, such as `sum` or `count`, and `{}` is none",
            quoted(&written)
        );
        return Some(Finding::new(message, subject.text_range()));
    }
    let limit = parts.next()?;
    let written = plain(limit);
    let value = written.trim_matches('"').trim();
    if templated(value) {
        return None;
    }
    let ranks = filter.node.green().children().any(|part| {
        matches!(
            Lang::kind_from_raw(part.kind()),
            K::IN_LOWER_KW | K::NOTIN_KW
        )
    });
    let message = if ranks {
        let rank = value.to_ascii_lowercase();
        let rank = rank
            .strip_prefix("top")
            .or_else(|| rank.strip_prefix("bottom"));
        if rank.is_some_and(is_positive) {
            return None;
        }
        format!(
            "write `top<n>` or `bottom<n>`, such as `top5`, not `{}`",
            quoted(value)
        )
    // A plain name is no number, also when it is `inf` or `nan`.
    } else if limit.kind() != K::IDENTIFIER && value.parse::<f64>().is_ok() {
        return None;
    } else {
        format!("`where` compares with a number, not `{}`", quoted(value))
    };
    Some(Finding::new(message, limit.text_range()))
}

/// Whether `node` stands for arguments that are not written.
fn unknown_arguments(node: &SyntaxNode) -> bool {
    matches!(node.kind(), K::MACRO_CALL | K::SUBSEARCH)
}

/// Whether the command's aggregates are known to make one result for each series. With several,
/// Splunk does not read a chart's `where`: two aggregates, a wildcard, or a bare `sparkline`.
// unproved(pending #5394)
fn one_aggregate(children: &[SyntaxNode]) -> bool {
    let mut items = children.iter().filter(|n| n.kind() == K::AGGREGATE_ITEM);
    let (Some(only), None) = (items.next(), items.next()) else {
        return false;
    };
    if children.iter().any(unknown_arguments) || only.descendants().any(|n| unknown_arguments(&n)) {
        return false;
    }
    only.first_child().is_some_and(|spec| {
        let text = plain(&spec);
        !templated(&text)
            && !text.eq_ignore_ascii_case("sparkline")
            && !spec.children().any(|n| wildcard(&n))
    })
}

/// `a*` and `"a*"`: as many fields as match it.
// unproved(pending #5394)
fn wildcard(field: &SyntaxNode) -> bool {
    field.kind() == K::GLOB || field.kind() == K::STR && plain(field).contains('*')
}

/// `tstats ... by host span=1h`: the span is one of `_time`.
// unproved(pending #5394)
fn spans_no_time(options: &[Given<'_>], clauses: &Clauses) -> Option<Finding> {
    let span = options
        .iter()
        .find(|given| given.place == Place::Axis && given.name == "span")?;
    let by = clauses.by.as_ref()?;
    // What a macro or a `$token$` gives is not known.
    let timed = by.children.iter().any(|n| {
        matches!(n.kind(), K::MACRO_CALL | K::SUBSEARCH) || {
            let field = plain(n);
            field.trim_matches('"') == "_time" || templated(&field) && n.kind() != K::COMMAND_OPTION
        }
    });
    (!timed).then(|| {
        Finding::new(
            "`span` cuts `_time` into buckets; `by` names no `_time`".to_owned(),
            span.node.text_range(),
        )
    })
}

/// What `mstats` refuses: an option or an aggregate it does not have.
// unproved(pending #5394)
fn metrics(children: &[SyntaxNode]) -> Option<Finding> {
    let clauses = Clauses::of(children);
    let given = options(children, &clauses);
    if let Some(found) =
        repeated(&given, Family::Tstats).or_else(|| stats_options(&given, &clauses, "mstats"))
    {
        return Some(found);
    }
    children
        .iter()
        .filter(|n| n.kind() == K::AGGREGATE_ITEM)
        .find_map(|item| {
            let spec = item.first_child()?;
            let text = plain(&spec);
            let called = spec
                .first_child()
                .filter(|_| spec.kind() == K::FUNCTION_CALL);
            let written = called.as_ref().map_or(Cow::Borrowed(&*text), plain);
            let name = written.to_ascii_lowercase();
            if templated(&text) {
                return None;
            }
            let known = OF_MSTATS.contains(&name.as_str())
                || percentile(&name).is_some_and(|(kind, n)| kind != "exactperc" && n.is_some());
            let message = if called.is_none() {
                if matches!(name.as_str(), "count" | "c") {
                    return None;
                }
                format!(
                    "`mstats` takes aggregates of a metric here, such as `avg(name)`, not `{}`",
                    quoted(&written)
                )
            } else if known {
                return None;
            } else {
                format!("`mstats` cannot compute `{}`", quoted(&written))
            };
            Some(Finding::new(message, spec.text_range()))
        })
}

/// An option whose value must be a boolean and is none.
fn not_boolean(option: &SyntaxNode) -> Option<Finding> {
    let value = value_of(option)?;
    let boolean = ["t", "f", "true", "false", "1", "0", "yes", "no"]
        .iter()
        .any(|b| value.eq_ignore_ascii_case(b));
    (!boolean).then(|| {
        Finding::new(
            format!(
                "`{}` must be true or false, not `{}`",
                option_name(option),
                quoted(&value)
            ),
            option.text_range(),
        )
    })
}

/// Whether an option is on. One that a macro or a `$token$` gives may be.
fn is_on(option: &SyntaxNode) -> bool {
    value_of(option).is_none_or(|value| {
        ["t", "true", "1", "yes"]
            .iter()
            .any(|b| value.eq_ignore_ascii_case(b))
    })
}

/// `limit=x`: an option whose value must be a whole number from `least` and is none.
fn not_whole(option: &SyntaxNode, least: u8) -> Option<Finding> {
    let value = value_of(option)?;
    let whole = !value.is_empty() && value.bytes().all(|b| b.is_ascii_digit());
    (!whole || least > 0 && !is_positive(&value)).then(|| {
        Finding::new(
            format!(
                "`{}` must be a whole number from {least}, not `{}`",
                option_name(option),
                quoted(&value)
            ),
            option.text_range(),
        )
    })
}

/// An option's value as Splunk reads it; none where a macro or a `$token$` gives it.
fn value_of(option: &SyntaxNode) -> Option<String> {
    let mut children = option
        .children_with_tokens()
        .skip_while(|c| c.kind() != K::EQ)
        .filter_map(NodeOrToken::into_node);
    let value = children.next()?;
    if value.kind() == K::MACRO_CALL {
        return None;
    }
    Some(plain(&value).into_owned()).filter(|v| !templated(v))
}

/// One aggregate with its new name.
struct Item {
    node: SyntaxNode,
    /// The function in one spelling (`c` is `count`), and in a chart what it is of: `chart` takes a
    /// pair once.
    key: (Cow<'static, str>, String),
    /// The name of its result.
    output: String,
    /// Whether the name stands for several: `values(*)`, and `sum` alone, which is of every field.
    several: bool,
}

impl Item {
    /// An aggregate that is not there.
    fn unread(node: &SyntaxNode) -> Self {
        Self {
            node: node.clone(),
            key: Default::default(),
            output: String::new(),
            several: true,
        }
    }
}

/// Checks a command of the stats family.
// unproved(pending #5394)
fn stats(node: &SyntaxNode) -> Option<Finding> {
    let word = command_word(node);
    let family = match &*word {
        "stats" | "eventstats" | "streamstats" | "sistats" | "geostats" => Family::Stats,
        "chart" | "sichart" => Family::Chart,
        "timechart" | "sitimechart" => Family::Time,
        "tstats" => Family::Tstats,
        "mstats" => return metrics(&node.children().collect::<Vec<_>>()),
        _ => return None,
    };
    // Read once: each walk over the children makes a cursor for each.
    let children: Vec<SyntaxNode> = node.children().collect();
    let mut nodes = children.iter().filter(|n| n.kind() == K::AGGREGATE_ITEM);
    if let Some(first) = nodes.clone().next()
        && plain(first).eq_ignore_ascii_case("by")
    {
        // `geostats by` is reported as a syntax error.
        return matches!(family, Family::Chart | Family::Time).then(|| {
            Finding::new(
                format!("`{word}` needs an aggregate before `by` (`{word} count by host`)"),
                first.text_range(),
            )
        });
    }
    let clauses = Clauses::of(&children);
    if let Some(over) = &clauses.over
        && family != Family::Chart
    {
        return Some(Finding::new(
            format!("`over` belongs to `chart`; group `{word}` with `by`"),
            over.node.text_range(),
        ));
    }
    let given = options(&children, &clauses);
    if let Some(found) = repeated(&given, family)
        .or_else(|| stats_options(&given, &clauses, &word))
        .or_else(|| filtered(&children, &clauses, family, &word))
        .or_else(|| {
            (family != Family::Tstats)
                .then(|| run_together(&children))
                .flatten()
        })
        .or_else(|| {
            (family == Family::Tstats)
                .then(|| spans_no_time(&given, &clauses))
                .flatten()
        })
    {
        return Some(found);
    }
    let fields = clauses.fields();
    // `timechart count(eval(x=1)) by host` names its columns by the hosts.
    let split = match family {
        Family::Time => clauses.by.is_some(),
        Family::Chart => fields.len() == 2,
        Family::Stats | Family::Tstats => false,
    };
    let named_by_split = split && nodes.clone().count() == 1;
    let mut items = Vec::new();
    let wrong = nodes.find_map(
        |item| match aggregate(item, &word, family, named_by_split) {
            Ok(item) => {
                items.push(item);
                None
            }
            Err(finding) => Some(finding),
        },
    );
    // What `tstats prestats=t` hands to the next command has other names, and it may group twice.
    if family == Family::Tstats && given.iter().any(|o| o.name == "prestats" && is_on(o.node)) {
        return wrong;
    }
    wrong
        .or_else(|| groups(&word, family, &fields, one_split(&word, &given)))
        .or_else(|| grouped_output(&items, &word, family, &fields))
        .or_else(|| twice(&items, &word, family))
}

/// `over a` or `by a, b`.
struct Clause {
    node: SyntaxNode,
    children: Vec<SyntaxNode>,
}

/// What a command of the stats family groups by.
struct Clauses {
    over: Option<Clause>,
    by: Option<Clause>,
    /// A chart's `where`.
    filter: Option<Clause>,
}

impl Clauses {
    /// The clauses among a command's children.
    // unproved(pending #5394)
    fn of(children: &[SyntaxNode]) -> Self {
        let clause = |kind| {
            let node = children.iter().find(|n| n.kind() == kind)?;
            Some(Clause {
                node: node.clone(),
                children: node.children().collect(),
            })
        };
        Self {
            over: clause(K::OVER_CLAUSE),
            by: clause(K::BY_CLAUSE),
            filter: clause(K::CHART_WHERE),
        }
    }

    /// The fields, with their nodes; what a macro or a subsearch gives is not known.
    // unproved(pending #5394)
    fn fields(&self) -> Vec<(Cow<'_, str>, &SyntaxNode)> {
        [&self.over, &self.by]
            .into_iter()
            .flatten()
            .flat_map(|clause| &clause.children)
            .filter(|n| {
                matches!(
                    n.kind(),
                    K::IDENTIFIER | K::STR | K::GLOB | K::PREFIX_CLAUSE | K::FUNCTION_CALL
                )
            })
            .map(|n| (plain(n), n))
            .collect()
    }
}

/// Checks one aggregate: its function, then its new name.
fn aggregate(
    node: &SyntaxNode,
    word: &str,
    family: Family,
    named_by_split: bool,
) -> Result<Item, Finding> {
    let mut children = node.children();
    let Some(spec) = children.next() else {
        return Ok(Item::unread(node));
    };
    let charts = matches!(family, Family::Chart | Family::Time);
    // To a chart an empty name is none.
    let alias = children.next().filter(|n| !charts || !plain(n).is_empty());
    let is_call = spec.kind() == K::FUNCTION_CALL;
    let text = plain(&spec);
    let called = spec.first_child().filter(|_| is_call);
    let written = called.as_ref().map_or(Cow::Borrowed(&*text), plain);
    let name = lowercase(&written);
    let of = text
        .get(written.len()..)
        .and_then(|rest| rest.strip_prefix('('))
        .and_then(|rest| rest.strip_suffix(')'))
        .unwrap_or_default();
    // A template is not all there, and a chart's `eval(...)` is an expression of aggregates.
    let known = !templated(&written) && (name != "eval" || !charts);
    let function = if known {
        function(&spec, &written, &name, word, family, is_call)?
    } else {
        Cow::Owned(name.to_string())
    };
    if let Some(found) = spaced(node, &spec, &text) {
        return Err(found);
    }
    let eval = (is_call && of.contains("eval"))
        .then(|| eval_argument(&spec))
        .flatten();
    if let Some(eval) = eval.as_ref().filter(|_| family == Family::Tstats) {
        let message = "`tstats` takes no `eval(...)`: it reads indexed fields only";
        return Err(Finding::new(message.to_owned(), eval.text_range()));
    }
    if known
        && name == "sparkline"
        && let Some(found) = drawn(&spec)
    {
        return Err(found);
    }
    let bare_count = BARE.contains(&&*name);
    if known
        && of.is_empty()
        && !templated(&text)
        && needs_a_field(&name, family, is_call, alias.is_some())
    {
        let message = if bare_count {
            format!("`{word}` does not take `{text}`; write `{written}`")
        } else {
            format!("`{written}` needs a field in `{word}`: `{written}(field)`")
        };
        return Err(Finding::new(message, spec.text_range()));
    }
    if family == Family::Tstats
        && let Some(found) = of_tstats(&spec, &text, of, &function)
    {
        return Err(found);
    }
    let several = alias.is_none() && of.is_empty() && (is_call || !bare_count);
    let output = match &alias {
        Some(alias) => {
            let new = plain(alias);
            if known && SEVERAL.contains(&&*name) {
                let message =
                    format!("`{written}` is several aggregates, which one name cannot stand for");
                return Err(Finding::new(message, alias.text_range()));
            }
            // A chart names the values it computes itself; `stats` lets the name be.
            let from = match &eval {
                Some(_) => (family != Family::Stats).then_some(0),
                None if of.is_empty() && name == "sparkline" => Some(0),
                None if of.is_empty() => Some(usize::from(is_call || !bare_count)),
                None => Some(stars(of)),
            };
            alias_finding(alias, &new, &spec, from.filter(|_| known), word, family)?;
            new
        }
        None if (eval.is_some() || name == "eval") && name != "sparkline" && !named_by_split => {
            return Err(Finding::new(
                format!("`{text}` needs a name: `{text} as ...`"),
                spec.text_range(),
            ));
        }
        None => text.clone(),
    };
    Ok(Item {
        node: node.clone(),
        key: (
            function,
            if charts && is_call {
                format!("({of})")
            } else {
                String::new()
            },
        ),
        several: several || output.contains('*'),
        output: output.into_owned(),
    })
}

/// The aggregates that every command takes with no field.
const BARE: &[&str] = &["c", "count", "sparkline"];

/// Whether the command refuses the aggregate `name` without a field. With empty parentheses
/// `count()` is `count(*)` to `stats`.
fn needs_a_field(name: &str, family: Family, is_call: bool, renamed: bool) -> bool {
    let bare_count = BARE.contains(&name);
    match family {
        Family::Stats => false,
        Family::Tstats => is_call || !bare_count,
        Family::Chart | Family::Time if is_call => !renamed && name != "sparkline",
        Family::Chart | Family::Time => !bare_count,
    }
}

/// What a `sparkline(...)` cannot draw.
fn drawn(spec: &SyntaxNode) -> Option<Finding> {
    let first = spec.children().nth(1)?;
    let inner = match first.kind() {
        K::FUNCTION_CALL => callee(&first).unwrap_or_default(),
        _ => plain(&first).into_owned(),
    };
    let lower = inner.to_ascii_lowercase();
    if templated(&inner) || OF_SPARKLINE.contains(&lower.as_str()) {
        return None;
    }
    Some(Finding::new(
        format!(
            "`sparkline` cannot draw `{}`; it takes an aggregate such as `sparkline(sum(field))`",
            quoted(&inner)
        ),
        first.text_range(),
    ))
}

/// What `tstats` cannot compute: `spec` is `function` of `of`, and `text` as written.
fn of_tstats(spec: &SyntaxNode, text: &str, of: &str, function: &str) -> Option<Finding> {
    let message = if of.contains('*') {
        "`tstats` takes no wildcard in an aggregate".to_owned()
    } else if of == "_time" && !OF_TIME.contains(&function) {
        format!(
            "`tstats` cannot compute `{text}`: of `_time` it takes `count`, `min`, `max`, `range`, `earliest` and `latest`"
        )
    } else {
        return None;
    };
    Some(Finding::new(message, spec.text_range()))
}

/// `sum (a)` and `sum(a)as b`: Splunk cuts the arguments at their spaces.
fn spaced(item: &SyntaxNode, spec: &SyntaxNode, text: &str) -> Option<Finding> {
    // Whether a token of `kind` is the node's second part, right after its first node.
    let touches = |of: &SyntaxNode, kind| {
        of.green()
            .children()
            .skip_while(|part| part.as_node().is_none())
            .nth(1)
            .map(|part| Lang::kind_from_raw(part.kind()) == kind)
    };
    if spec.kind() != K::FUNCTION_CALL {
        return None;
    }
    if touches(spec, K::L_PAREN) == Some(false) {
        return Some(Finding::new(
            format!("write `{text}` with no space before the `(`"),
            spec.text_range(),
        ));
    }
    if touches(item, K::AS_KW) == Some(true) {
        return Some(Finding::new(
            format!("write a space between `{text}` and `as`"),
            item.children_with_tokens()
                .find(|part| part.kind() == K::AS_KW)
                .map_or_else(|| item.text_range(), |as_| as_.text_range()),
        ));
    }
    None
}

/// The function in one spelling, or what is wrong with it.
fn function(
    spec: &SyntaxNode,
    written: &str,
    name: &str,
    word: &str,
    family: Family,
    is_call: bool,
) -> Result<Cow<'static, str>, Finding> {
    if let Some((kind, number)) = percentile(name) {
        return match number {
            Some(number) => Ok(Cow::Owned(format!("{kind}{number}"))),
            None => Err(Finding::new(
                format!(
                    "`{written}` is no percentile: write a number from 0 up to 100 after `perc` or `p`, as in `perc95`"
                ),
                spec.text_range(),
            )),
        };
    }
    let known = if family == Family::Time {
        PER.iter().find(|per| **per == name)
    } else {
        None
    };
    let known = known.or_else(|| {
        let at = AGGREGATES.binary_search(&name).ok()?;
        let refused = match family {
            Family::Stats => false,
            Family::Chart | Family::Time => SEVERAL.contains(&name),
            Family::Tstats => NOT_IN_TSTATS.contains(&name),
        };
        AGGREGATES.get(at).filter(|_| !refused)
    });
    match known {
        Some(&"c") => Ok(Cow::Borrowed("count")),
        Some(&"distinct_count") => Ok(Cow::Borrowed("dc")),
        Some(&"mean") => Ok(Cow::Borrowed("avg")),
        Some(name) => Ok(Cow::Borrowed(name)),
        None => Err(unknown(spec, written, word, is_call)),
    }
}

fn unknown(spec: &SyntaxNode, written: &str, word: &str, is_call: bool) -> Finding {
    let name = written.to_ascii_lowercase();
    let message = if name == "as" {
        format!("`as` must follow an aggregate of `{word}`")
    } else if PER.contains(&name.as_str()) {
        format!("`{name}` is an aggregate of `timechart` only")
    } else if is_call {
        format!("`{}` is not an aggregate of `{word}`", quoted(written))
    } else {
        format!(
            "`{word}` takes aggregates here, and `{}` is none; to group by a field, write `by` before it",
            quoted(written)
        )
    };
    Finding::new(message, spec.text_range())
}

/// Checks the new name of an aggregate over a field with `from` wildcards.
// unproved(pending #5394)
fn alias_finding(
    alias: &SyntaxNode,
    new: &str,
    spec: &SyntaxNode,
    from: Option<usize>,
    word: &str,
    family: Family,
) -> Result<(), Finding> {
    let is_string = alias.kind() == K::STR;
    // `count as by host`: the name is missing. In quotes, only a chart takes the word for the clause.
    // `groupby` is that word to `tstats`.
    let clause_word = new.eq_ignore_ascii_case("by")
        || family == Family::Tstats && new.eq_ignore_ascii_case("groupby");
    if clause_word && (!is_string || matches!(family, Family::Chart | Family::Time)) {
        return Err(Finding::new(
            format!("`{}` has no name after `as`", plain(spec)),
            alias.text_range(),
        ));
    }
    if new.is_empty() {
        return Err(Finding::new(
            format!("`{word}` cannot give an aggregate an empty name"),
            alias.text_range(),
        ));
    }
    if family == Family::Tstats && new.contains('*') {
        return Err(Finding::new(
            "`tstats` takes no wildcard in an aggregate's name".to_owned(),
            alias.text_range(),
        ));
    }
    match from {
        Some(from) if from != stars(new) && !templated(new) && !templated(&plain(spec)) => {
            let message = if plain(spec).ends_with("()") && !new.contains('*') {
                format!(
                    "`{0}` is of every field (`*`), and `{new}` is one name",
                    plain(spec)
                )
            } else {
                format!(
                    "`{}` and its new name `{new}` must have as many wildcards (`*`)",
                    plain(spec)
                )
            };
            Err(Finding::new(message, alias.text_range()))
        }
        _ => Ok(()),
    }
}

/// Whether `geostats` draws its pie charts, which take one field to split by: not with
/// `translatetoxy=f`.
// unproved(pending #5394)
fn one_split(word: &str, options: &[Given<'_>]) -> bool {
    word == "geostats"
        && !options.iter().any(|given| {
            given.name == "translatetoxy"
                && value_of(given.node).is_none_or(|value| {
                    ["f", "false", "0", "no"]
                        .iter()
                        .any(|no| value.eq_ignore_ascii_case(no))
                })
        })
}

/// Checks the fields a command groups by.
// unproved(pending #5394)
fn groups(
    word: &str,
    family: Family,
    fields: &[(Cow<'_, str>, &SyntaxNode)],
    one: bool,
) -> Option<Finding> {
    let mut seen: Vec<&str> = Vec::new();
    if family == Family::Time {
        seen.push("_time");
    }
    let table = word == "timechart" || word == "chart" && fields.len() > 1;
    let most = match family {
        Family::Chart => 2,
        // With `_time`.
        Family::Time => 2,
        // "Multiple split-by/group-by fields not allowed in geoviz".
        Family::Stats if one => 1,
        Family::Stats | Family::Tstats => usize::MAX,
    };
    for (name, field) in fields {
        if seen.len() == most {
            let message = if word == "geostats" {
                format!("`{word}` groups by one field, and `{name}` is one more")
            } else if family == Family::Chart {
                format!("`{word}` groups by two fields at most, and `{name}` is one more")
            } else {
                format!("`{word}` groups by `_time` and one field, and `{name}` is one more")
            };
            return Some(Finding::new(message, field.text_range()));
        }
        // `chart` and `timechart` make a table of two fields, where a wildcard is none of them.
        if table && name.contains('*') {
            return Some(Finding::new(
                format!("`{word}` cannot group by the wildcard `{name}`"),
                field.text_range(),
            ));
        }
        if seen.contains(&&**name) {
            let message = if family == Family::Time && name == "_time" {
                format!("`{word}` already groups by `_time`")
            } else {
                format!("`{word}` groups by `{name}` twice")
            };
            return Some(Finding::new(message, field.text_range()));
        }
        seen.push(name);
    }
    None
}

/// A result with the name of a field the command groups by.
fn grouped_output(
    items: &[Item],
    word: &str,
    family: Family,
    fields: &[(Cow<'_, str>, &SyntaxNode)],
) -> Option<Finding> {
    let grouped = |output: &str| {
        fields.iter().any(|(name, _)| name == output) || family == Family::Time && output == "_time"
    };
    // `sum` alone is of every field: its results have names of their own.
    let is_grouped = |i: &&Item| {
        i.key.0 != "eval" && (!i.several || i.output.contains('*')) && grouped(&i.output)
    };
    let Some(item) = items.iter().find(is_grouped) else {
        return own_name_grouped(items, word, fields);
    };
    Some(Finding::new(
        format!(
            "the result `{0}` has the name of the field `{0}` that the command groups by; give it another name with `as`",
            item.output
        ),
        item.node.text_range(),
    ))
}

/// `count as a by count`: some commands compute the result under its own name first, which a field
/// of `by` then has.
fn own_name_grouped(
    items: &[Item],
    word: &str,
    fields: &[(Cow<'_, str>, &SyntaxNode)],
) -> Option<Finding> {
    if matches!(word, "eventstats" | "streamstats" | "tstats") {
        return None;
    }
    let named = |name: &str| fields.iter().any(|(field, _)| field == name);
    // Hardly any field has such a name: no text is made for the others.
    if !fields
        .iter()
        .any(|(field, _)| field == "count" || field.contains('('))
    {
        return None;
    }
    items.iter().find_map(|item| {
        let spec = item.node.first_child()?;
        let text = plain(&spec);
        let name = match text.strip_prefix("c(") {
            Some(of) => Cow::Owned(format!("count({of}")),
            None => text,
        };
        // Splunk computes these two under other names.
        let other = item.key.0 == "sparkline" || percentile(&item.key.0).is_some();
        (!other && named(&name)).then(|| {
            Finding::new(
                format!(
                    "`{word}` computes `{name}` under that name first, and it groups by a field `{name}`; rename the field before"
                ),
                item.node.text_range(),
            )
        })
    })
}

/// Two results of one name; in a chart also one aggregate with two names.
fn twice(items: &[Item], word: &str, family: Family) -> Option<Finding> {
    if items.len() < 2 {
        return None;
    }
    let charts = matches!(family, Family::Chart | Family::Time);
    let mut outputs = BTreeSet::new();
    let mut specs: BTreeMap<&(Cow<'static, str>, String), &str> = BTreeMap::new();
    for item in items {
        if charts {
            match specs.insert(&item.key, &item.output) {
                // A chart takes the same aggregate again.
                Some(before) if before == item.output => continue,
                Some(before) => {
                    return Some(Finding::new(
                        format!(
                            "`{word}` computes an aggregate once, and this one has two names: `{before}` and `{}`",
                            item.output
                        ),
                        item.node.text_range(),
                    ));
                }
                None => {}
            }
        }
        if !item.several && !outputs.insert(&item.output) {
            return Some(Finding::new(
                format!("two results of `{word}` have the name `{}`", item.output),
                item.node.text_range(),
            ));
        }
    }
    None
}

// ------------------------------------------------------- the other commands

/// Whether a part of `green` is of a kind `wanted`. It walks the green tree, which allocates nothing.
// unproved(pending #5394)
fn has_part(green: &GreenNodeData, wanted: impl Fn(K) -> bool) -> bool {
    green
        .children()
        .any(|part| wanted(Lang::kind_from_raw(part.kind())))
}

/// An option of a command that takes fields.
struct OwnOption<'a> {
    /// Its name, in lower case.
    name: Cow<'a, str>,
    at: TextRange,
    /// Whether a blank is beside its `=`.
    spaced: bool,
}

/// The options of a command that takes fields. `delim` of `makemv` is a keyword, with no node of its
/// own. It walks the green tree: a node made for each part would cost as much as the check.
// unproved(pending #5394)
fn own_options(node: &SyntaxNode) -> Vec<OwnOption<'_>> {
    let mut found = Vec::new();
    let mut parts = node.green().children();
    let mut start = node.text_range().start();
    while let Some(part) = parts.next() {
        let from = start;
        start += part.text_len();
        match part {
            NodeOrToken::Node(option)
                if matches!(
                    Lang::kind_from_raw(option.kind()),
                    K::COMMAND_OPTION | K::DEDUP_OPTION
                ) =>
            {
                let name = match name_of_option(option) {
                    Cow::Borrowed(name) => lowercase(name),
                    Cow::Owned(name) => Cow::Owned(name.to_ascii_lowercase()),
                };
                found.push(OwnOption {
                    name,
                    at: TextRange::new(from, start),
                    spaced: blank_beside_eq(option.children().map(kind_of)),
                });
            }
            NodeOrToken::Token(word) if Lang::kind_from_raw(word.kind()) == K::DELIM_KW => {
                // Up to its value, or to another word: then it has no value.
                let mut value = false;
                let rest = parts.clone().take_while(|part| {
                    let goes_on = !value
                        && (part.as_node().is_some()
                            || kind_of(*part) == K::EQ
                            || is_blank(kind_of(*part)));
                    value |= part.as_node().is_some();
                    goes_on
                });
                let (kinds, len) = rest.fold((Vec::new(), start), |(mut kinds, end), part| {
                    kinds.push(kind_of(part));
                    (kinds, end + part.text_len())
                });
                found.push(OwnOption {
                    name: lowercase(word.text()),
                    at: TextRange::new(from, len),
                    spaced: blank_beside_eq(kinds.into_iter()),
                });
            }
            _ => {}
        }
    }
    found
}

/// The kind of a part of the green tree.
// unproved(pending #5394)
fn kind_of(part: NodeOrToken<&GreenNodeData, &GreenTokenData>) -> K {
    Lang::kind_from_raw(part.kind())
}

/// Whether an `=` of `parts` has a blank before or after it.
// unproved(pending #5394)
fn blank_beside_eq(parts: impl Iterator<Item = K>) -> bool {
    let mut before = None;
    for part in parts {
        if before.is_some_and(|b| (b == K::EQ && is_blank(part)) || (is_blank(b) && part == K::EQ))
        {
            return true;
        }
        before = Some(part);
    }
    false
}

/// What Splunk refuses of an option whatever it is: one the command does not `take` (all of them,
/// where that is empty), one given twice, and one with a blank beside its `=`, which Splunk reads
/// as several words.
// unproved(pending #5394)
fn wrong_option(node: &SyntaxNode, takes: &[&str]) -> Option<Finding> {
    wrong_among(node, &own_options(node), takes)
}

/// [`wrong_option`] of the `options` read already.
// unproved(pending #5394)
fn wrong_among(node: &SyntaxNode, options: &[OwnOption<'_>], takes: &[&str]) -> Option<Finding> {
    let mut seen = BTreeSet::new();
    for option in options {
        let name = &*option.name;
        if templated(name) {
            continue;
        }
        let message = if !takes.is_empty() && !takes.contains(&name) {
            format!(
                "`{}` takes no option `{}`",
                command_word(node),
                quoted(name)
            )
        } else if option.spaced {
            format!("leave no blank beside the `=` of `{}`", quoted(name))
        } else if options.len() > 1 && !seen.insert(name) {
            format!("write the option `{}` once", quoted(name))
        } else {
            continue;
        };
        return Some(Finding::new(message, option.at));
    }
    None
}

/// Whether a part separates two words.
// unproved(pending #5394)
fn is_blank(kind: K) -> bool {
    matches!(kind, K::WHITESPACE | K::COMMENT)
}

/// Whether two parts of `node` touch, as in `a"b"`, which is one name in two nodes.
// unproved(pending #5394)
fn has_glued_parts(node: &SyntaxNode) -> bool {
    let mut after_node = false;
    node.green().children().any(|part| {
        let is_node = part.as_node().is_some();
        std::mem::replace(&mut after_node, is_node) && is_node
    })
}

/// Whether a node touches another one: `a"b"` is one name in two nodes.
// unproved(pending #5394)
fn is_part(node: &SyntaxNode) -> bool {
    [node.prev_sibling_or_token(), node.next_sibling_or_token()]
        .into_iter()
        .flatten()
        .any(|beside| beside.as_node().is_some())
}

/// `dedup a a` and `fillnull a a`: a field twice. `children` are the command's.
// unproved(pending #5394)
fn field_twice(node: &SyntaxNode, children: &[SyntaxNode]) -> Option<Finding> {
    let glued = has_glued_parts(node);
    let fields = children.iter().filter(|child| {
        matches!(child.kind(), K::IDENTIFIER | K::STR | K::GLOB) && !(glued && is_part(child))
    });
    let mut seen = BTreeSet::new();
    for child in fields {
        let name = plain(child);
        if seen.contains(&name) {
            return Some(Finding::new(
                format!(
                    "`{}` has the field `{}` twice",
                    command_word(node),
                    quoted(&name)
                ),
                child.text_range(),
            ));
        }
        seen.insert(name);
    }
    None
}

/// `dedup a a`: a field twice; `dedup 0 a`: a number that keeps nothing.
// unproved(pending #5394)
fn dedup(node: &SyntaxNode) -> Option<Finding> {
    let children: Vec<SyntaxNode> = node.children().collect();
    if let Some(number) = children.iter().find(|n| n.kind() == K::NUMBER)
        && !is_positive(&plain(number))
    {
        return Some(Finding::new(
            format!(
                "`dedup {}` keeps nothing: the number must be 1 or more",
                plain(number)
            ),
            number.text_range(),
        ));
    }
    field_twice(node, &children)
        .or_else(|| wrong_option(node, &[]))
        .or_else(|| {
            children
                .iter()
                .filter(|n| n.kind() == K::DEDUP_OPTION)
                .find_map(not_boolean)
        })
}

/// `sort limit=x a`, and `sort num( a)`, where the blank ends the key.
// unproved(pending #5394)
fn sort(node: &SyntaxNode) -> Option<Finding> {
    // `limit` is its one option: Splunk reads any other `a=b` as a key of that name.
    let mut options = own_options(node);
    options.retain(|option| option.name == "limit");
    if let Some(found) = wrong_among(node, &options, &[]) {
        return Some(found);
    }
    node.children()
        .filter(|n| n.kind() == K::COMMAND_OPTION && option_name(n).eq_ignore_ascii_case("limit"))
        .find_map(|n| not_whole(&n, 0))
        .or_else(|| {
            node.children()
                .filter(|n| {
                    n.kind() == K::SORT_ITEM && has_part(n.green(), |k| k == K::FUNCTION_CALL)
                })
                .filter_map(|item| item.children().find(|n| n.kind() == K::FUNCTION_CALL))
                .find_map(|key| several_words(&key))
        })
}

/// A key's type with no field, `num()`, or with a blank or a comma in its parentheses: they end the
/// word there.
// unproved(pending #5394)
fn several_words(key: &SyntaxNode) -> Option<Finding> {
    let split = key
        .descendants_with_tokens()
        .any(|part| is_blank(part.kind()) || part.kind() == K::COMMA);
    let empty = key.children().count() < 2;
    (split || empty).then(|| {
        Finding::new(
            format!(
                "`{}` needs one field in its parentheses, with no blank and no comma",
                quoted(&key.text().to_string())
            ),
            key.text_range(),
        )
    })
}

/// `fillnull k=v`, `fillnull a a`.
// unproved(pending #5394)
fn fillnull(node: &SyntaxNode) -> Option<Finding> {
    wrong_option(node, &["value"])
        .or_else(|| field_twice(node, &node.children().collect::<Vec<_>>()))
}

/// `mvexpand k=v a`, `mvexpand a limit=x`, `mvexpand 'a b'`.
// unproved(pending #5394)
fn mvexpand(node: &SyntaxNode) -> Option<Finding> {
    wrong_option(node, &["limit"]).or_else(|| {
        node.children().find_map(|child| match child.kind() {
            K::COMMAND_OPTION => not_whole(&child, 0),
            K::STR if plain(&child).starts_with('\'') => {
                let name = plain(&child);
                name.contains(char::is_whitespace).then(|| {
                    Finding::new(
                        format!(
                            "`mvexpand` reads `{}` as several names; write it in double quotes",
                            quoted(&name)
                        ),
                        child.text_range(),
                    )
                })
            }
            _ => None,
        })
    })
}

/// `makemv k=v a`, `makemv delim="," tokenizer="(.)" a`.
// unproved(pending #5394)
fn makemv(node: &SyntaxNode) -> Option<Finding> {
    let options = own_options(node);
    let takes = ["delim", "tokenizer", "allowempty", "setsv"];
    if let Some(found) = wrong_among(node, &options, &takes) {
        return Some(found);
    }
    let has = |name: &str| options.iter().find(|option| option.name == name);
    if has("delim").is_some()
        && let Some(tokenizer) = has("tokenizer")
    {
        return Some(Finding::new(
            "`makemv` splits by `delim` or by `tokenizer`, not by both".to_owned(),
            tokenizer.at,
        ));
    }
    // With neither, no value has to be true or false.
    has("allowempty").or_else(|| has("setsv"))?;
    node.children()
        .filter(|n| {
            n.kind() == K::COMMAND_OPTION
                && ["allowempty", "setsv"]
                    .iter()
                    .any(|name| option_name(n).eq_ignore_ascii_case(name))
        })
        .find_map(|n| not_boolean(&n))
}

/// A whole number from 1.
fn is_positive(number: &str) -> bool {
    number.bytes().all(|b| b.is_ascii_digit()) && number.bytes().any(|b| b != b'0')
}

/// `rename x* as a`: the wildcards of the two names must match.
// unproved(pending #5394)
fn rename(node: &SyntaxNode) -> Option<Finding> {
    for item in node.children().filter(|n| n.kind() == K::RENAME_ITEM) {
        let mut names = [String::new(), String::new()];
        let mut part = 0;
        for child in item.children_with_tokens() {
            match child {
                NodeOrToken::Token(t) if t.kind() == K::AS_KW => part = 1,
                NodeOrToken::Token(t) if t.kind() == K::ERROR => return None,
                NodeOrToken::Node(n) => {
                    if let Some(name) = names.get_mut(part) {
                        name.push_str(&plain(&n));
                    }
                }
                NodeOrToken::Token(_) => {}
            }
        }
        let [old, new] = names;
        let unknown = |name: &str| templated(name) || name.contains('`');
        if part == 0 || unknown(&old) || unknown(&new) {
            continue;
        }
        if old.is_empty() || new.is_empty() {
            return Some(Finding::new(
                "`rename` takes no empty field name".to_owned(),
                item.text_range(),
            ));
        }
        if let Some(name) = [&old, &new]
            .into_iter()
            .find(|n| n.starts_with('\'') && n.contains(char::is_whitespace))
        {
            return Some(Finding::new(
                format!("`rename` reads `{name}` as several names; write it in double quotes"),
                item.text_range(),
            ));
        }
        // Splunk reads a run of wildcards in the old name as one, and in the new name as many.
        let mut run = old.clone();
        while run.contains("**") {
            run = run.replace("**", "*");
        }
        if stars(&run) != 0 && stars(&run) != stars(&new) {
            return Some(Finding::new(
                format!("`{old}` and its new name `{new}` must have as many wildcards (`*`)"),
                item.text_range(),
            ));
        }
    }
    None
}

/// `head 0`, `tail 1.5`, `head limit=x`; and `head x > 5`, which needs its parentheses.
// unproved(pending #5394)
fn head(node: &SyntaxNode) -> Option<Finding> {
    if let Some(found) = wrong_option(node, &[]) {
        return Some(found);
    }
    let word = command_word(node);
    let mut limit = false;
    for child in node.children() {
        match child.kind() {
            K::NUMBER if limit => {
                return Some(Finding::new(
                    format!("`{word}` has two numbers of results"),
                    child.text_range(),
                ));
            }
            K::NUMBER => {
                limit = true;
                let text = plain(&child);
                if !is_positive(&text) {
                    return Some(Finding::new(
                        format!(
                            "`{word} {text}` is no number of results: write a whole number from 1"
                        ),
                        child.text_range(),
                    ));
                }
            }
            K::COMMAND_OPTION if option_name(&child).eq_ignore_ascii_case("limit") => {
                if limit {
                    return Some(Finding::new(
                        format!("`{word}` has two numbers of results"),
                        child.text_range(),
                    ));
                }
                limit = true;
                if let Some(found) = not_whole(&child, 1) {
                    return Some(found);
                }
            }
            K::COMMAND_OPTION => {
                if let Some(found) = not_boolean(&child) {
                    return Some(found);
                }
            }
            K::PAREN_EXPR => {}
            // Splunk cuts the arguments at the spaces outside of parentheses.
            _ if loose_space(&child) => {
                return Some(Finding::new(
                    format!(
                        "write the condition of `{word}` in parentheses: `{word} ({})`",
                        child.text()
                    ),
                    child.text_range(),
                ));
            }
            _ => {}
        }
    }
    None
}

/// Whether a space stands in `node` outside of every pair of parentheses.
fn loose_space(node: &SyntaxNode) -> bool {
    let mut depth = 0_usize;
    for token in node
        .descendants_with_tokens()
        .filter_map(NodeOrToken::into_token)
    {
        match token.kind() {
            K::L_PAREN => depth += 1,
            K::R_PAREN => depth = depth.saturating_sub(1),
            K::WHITESPACE if depth == 0 => return true,
            _ => {}
        }
    }
    false
}

/// `reverse`, `accum`, `delta` and `autoregress`, which have no grammar of their own.
fn catalog(node: &SyntaxNode) -> Option<Finding> {
    let word = command_word(node);
    let takes_step = match &*word {
        "reverse" | "accum" => false,
        "delta" | "autoregress" => true,
        _ => return rest::check(node),
    };
    let list = node.children().find(|n| n.kind() == K::ARGUMENT_LIST);
    let mut arguments = list.iter().flat_map(SyntaxNode::children).peekable();
    if word == "reverse" {
        let first = arguments.find(|n| n.kind() != K::MACRO_CALL)?;
        return Some(Finding::new(
            "`reverse` takes no argument".to_owned(),
            first.text_range(),
        ));
    }
    let is_as = |n: &SyntaxNode| n.kind() == K::IDENTIFIER && plain(n).eq_ignore_ascii_case("as");
    let (mut field, mut renamed) = (false, false);
    let mut range = None;
    while let Some(argument) = arguments.next() {
        match argument.kind() {
            // It may stand for any of them.
            K::MACRO_CALL | K::SUBSEARCH => return None,
            K::COMMAND_OPTION if takes_step && option_name(&argument) == "p" => {
                let value = argument.children().nth(1).map(|n| plain(&n).into_owned())?;
                if !templated(&value) && !is_step(&value, word == "autoregress") {
                    let range = if word == "autoregress" {
                        ", or a range such as `1-3`"
                    } else {
                        ""
                    };
                    return Some(Finding::new(
                        format!(
                            "`p` of `{word}` must be a whole number from 1{range}, not `{value}`"
                        ),
                        argument.text_range(),
                    ));
                }
                if value.contains('-') {
                    range = Some(argument);
                }
            }
            // `sum(bytes)` is a column that `stats` made.
            K::IDENTIFIER | K::STR | K::GLOB | K::NUMBER | K::SEARCH_WORD | K::FUNCTION_CALL
                if !field =>
            {
                field = true;
            }
            _ if templated(&plain(&argument)) => return None,
            _ if field && !renamed && is_as(&argument) => {
                let name = arguments.next_if(|n| n.kind() != K::COMMAND_OPTION);
                if name.as_ref().is_some_and(|n| n.kind() == K::MACRO_CALL) {
                    return None;
                }
                if name.is_none() {
                    return Some(Finding::new(
                        format!("`{word}` has no name after `as`"),
                        argument.text_range(),
                    ));
                }
                renamed = true;
            }
            _ => {
                return Some(Finding::new(
                    format!(
                        "`{word}` takes one field, and `{}` is one argument too many",
                        quoted(&plain(&argument))
                    ),
                    argument.text_range(),
                ));
            }
        }
    }
    if !field {
        // Splunk refuses a command with no field; the grammar reports one with no argument at all.
        let list = list?;
        return Some(Finding::new(
            format!("`{word}` needs a field"),
            list.text_range(),
        ));
    }
    range.filter(|_| renamed).map(|range| {
        Finding::new(
            "`autoregress` names the fields of a range of `p` itself: leave out `as`".to_owned(),
            range.text_range(),
        )
    })
}

fn option_name(option: &SyntaxNode) -> Cow<'_, str> {
    name_of_option(option.green())
}

/// [`option_name`] in the green tree.
// unproved(pending #5394)
fn name_of_option(option: &GreenNodeData) -> Cow<'_, str> {
    let mut parts = option.children();
    let only = match parts.next() {
        Some(NodeOrToken::Node(name)) => {
            let mut tokens = name.children();
            match (tokens.next(), tokens.next()) {
                (Some(NodeOrToken::Token(only)), None) => Some(only),
                _ => None,
            }
        }
        Some(NodeOrToken::Token(only)) => Some(only),
        None => None,
    };
    // Nearly always one token and its `=`, which no text is made for.
    match only {
        Some(only)
            if parts
                .next()
                .is_some_and(|p| Lang::kind_from_raw(p.kind()) == K::EQ) =>
        {
            Cow::Borrowed(shown_part(only))
        }
        _ => Cow::Owned(
            plain_text(option)
                .split_once('=')
                .map_or_else(String::new, |(name, _)| name.to_owned()),
        ),
    }
}

/// `p=2`, and for `autoregress` a range that does not go down: `p=1-3`.
fn is_step(value: &str, ranges: bool) -> bool {
    match value.split_once('-').filter(|_| ranges) {
        None => is_positive(value),
        Some((from, to)) => {
            is_positive(from)
                && is_positive(to)
                && from
                    .parse::<u64>()
                    .ok()
                    .zip(to.parse::<u64>().ok())
                    .is_none_or(|(from, to)| from <= to)
        }
    }
}

/// `path=C:\dir\ b=1`: the last backslash takes the blank into the value, so that Splunk has
/// `path=C:\dir\ b` before the second `=`.
fn joined_by_a_blank(before: &SyntaxNode, node: &SyntaxNode) -> Option<Finding> {
    let end = before.text_range().end();
    // A second blank ends the value.
    if usize::from(node.text_range().start()).checked_sub(usize::from(end)) != Some(1) {
        return None;
    }
    if !ends_in_a_backslash(before.green()) {
        return None;
    }
    let value = before.last_token()?;
    // A quoted name starts a term of its own.
    if node.first_token()?.kind() == K::STRING_TOKEN {
        return None;
    }
    let text = value.text();
    let backslashes = text.len() - text.trim_end_matches('\\').len();
    if value.kind() != K::SEARCH_WORD_TOKEN || backslashes % 2 == 0 {
        return None;
    }
    Some(Finding {
        code: codes::SPL_PARSE_ERROR,
        message: format!(
            "SPL syntax error: the `\\` at the end of `{0}` takes the space after it into the value, and Splunk refuses the comparison that follows; write the value in quotes and its backslashes twice: `\"{1}\"`",
            quoted(text),
            quoted(&twice_escaped(text))
        ),
        range: value.text_range(),
    })
}

/// Whether the last token of a node ends in a backslash. Read off the green tree: almost no value
/// does, and a cursor to its last token would allocate for each one.
fn ends_in_a_backslash(node: &GreenNodeData) -> bool {
    let mut last = node.children().next_back();
    while let Some(NodeOrToken::Node(inner)) = last {
        last = inner.children().next_back();
    }
    matches!(last, Some(NodeOrToken::Token(token)) if token.text().ends_with('\\'))
}

/// A word with each of its backslashes written twice, as in a quoted string.
fn twice_escaped(word: &str) -> String {
    word.replace("\\\\", "\\").replace('\\', "\\\\")
}

/// `rex "a(b)"`: a pattern that sets no field; `rex mode=sed "a"`: no `sed` command.
// unproved(pending #5394)
fn rex(node: &SyntaxNode) -> Option<Finding> {
    if let Some(found) = wrong_option(node, &[]) {
        return Some(found);
    }
    let mut pattern = None;
    let mut sed = false;
    let mut offset = None;
    for child in node.children() {
        match child.kind() {
            K::STR | K::SEARCH_WORD => pattern = Some(child),
            K::COMMAND_OPTION if option_name(&child).eq_ignore_ascii_case("mode") => {
                // Splunk takes any other word, `SED` too, for no mode at all.
                sed = value_of(&child)? == "sed";
            }
            K::COMMAND_OPTION if option_name(&child).eq_ignore_ascii_case("max_match") => {
                if let Some(found) = not_whole(&child, 0) {
                    return Some(found);
                }
            }
            K::COMMAND_OPTION if option_name(&child).eq_ignore_ascii_case("offset_field") => {
                offset = Some(child.text_range());
            }
            _ => {}
        }
    }
    if let Some(offset) = offset.filter(|_| sed) {
        return Some(Finding::new(
            "`rex mode=sed` takes no `offset_field`: it replaces text and extracts none".to_owned(),
            offset,
        ));
    }
    let pattern = pattern?;
    let written = plain(&pattern);
    if templated(&written) || written.contains('`') {
        return None;
    }
    let message = if sed {
        sed_fault(&unescaped(&written))?
    } else if names_a_group(&written) {
        return None;
    } else {
        "`rex` sets the fields that its pattern names, and this one names none: write a named group, `(?<field>...)`".to_owned()
    };
    Some(Finding::new(message, pattern.text_range()))
}

/// Whether a pattern may have a named group. One in a class or behind a backslash is no group;
/// that is not looked for.
fn names_a_group(pattern: &str) -> bool {
    pattern.match_indices("(?").any(|(at, open)| {
        let rest = pattern.get(at + open.len()..).unwrap_or_default();
        rest.starts_with("P<")
            || rest.starts_with('\'')
            || rest.starts_with('<') && !rest.starts_with("<=") && !rest.starts_with("<!")
    })
}

/// What a quoted string holds: `\\` is a backslash and `\"` a quote; before anything else a
/// backslash stays.
fn unescaped(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        match chars.peek() {
            Some(&next @ ('\\' | '"')) if c == '\\' => {
                out.push(next);
                chars.next();
            }
            _ => out.push(c),
        }
    }
    out
}

/// What is wrong with the `sed` commands of `rex mode=sed`: `s/from/to/` with `g` or a number after
/// it, or `y/abc/xyz/`, several with blanks between them.
fn sed_fault(commands: &str) -> Option<String> {
    let mut rest = commands;
    while !rest.is_empty() {
        let command = rest.chars().next()?;
        if !matches!(command, 's' | 'y') {
            return Some(format!(
                "`rex mode=sed` takes `s/from/to/` and `y/abc/xyz/`, and `{}` starts as neither",
                quoted(rest)
            ));
        }
        let Some([from, to, after]) = sed_parts(rest.get(1..)?) else {
            return Some(format!(
                "the `sed` command `{}` does not end: write `{command}/from/to/`, with all three slashes",
                quoted(rest)
            ));
        };
        if command == 'y' {
            // An escaped character counts as one, in a way that is not read here.
            let escapes = from.contains('\\') || to.contains('\\');
            if !escapes && from.chars().count() != to.chars().count() {
                return Some(format!(
                    "`y` replaces each character with the one at the same place, so `{}` and `{}` need the same length",
                    quoted(from),
                    quoted(to)
                ));
            }
            rest = after.trim_start();
            continue;
        }
        if from.is_empty() {
            return Some("the `sed` command `s` needs a pattern: write `s/from/to/`".to_owned());
        }
        let (flags, next) = after.split_once(char::is_whitespace).unwrap_or((after, ""));
        let number = flags.bytes().all(|b| b.is_ascii_digit()) && flags != "0";
        if !number && flags != "g" {
            return Some(format!(
                "`rex mode=sed` takes `g` or a number from 1 after `s/from/to/`, not `{}`; write a second command after a space",
                quoted(flags)
            ));
        }
        rest = next.trim_start();
    }
    None
}

/// The two texts of a `sed` command and what follows it: `/a/b/g` is `a`, `b` and `g`. Any
/// character may be the delimiter; a backslash takes the next one into the text.
fn sed_parts(text: &str) -> Option<[&str; 3]> {
    let delimiter = text.chars().next()?;
    let (from, rest) = until(text.get(delimiter.len_utf8()..)?, delimiter)?;
    let (to, after) = until(rest, delimiter)?;
    Some([from, to, after])
}

/// The text up to a delimiter that no backslash escapes, and what follows it.
fn until(text: &str, delimiter: char) -> Option<(&str, &str)> {
    let mut escaped = false;
    let at = text.find(|c| {
        let ends = !escaped && c == delimiter;
        escaped = !escaped && c == '\\';
        ends
    })?;
    Some((text.get(..at)?, text.get(at + delimiter.len_utf8()..)?))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_aggregates_are_sorted() {
        assert!(AGGREGATES.is_sorted());
        assert!(NOT_IN_TSTATS.iter().all(|n| AGGREGATES.contains(n)));
    }
}

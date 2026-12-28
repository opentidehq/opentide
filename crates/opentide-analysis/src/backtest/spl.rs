//! SPL: the shape of a query, whether its time functions need rebasing, and how to rebase them
//! (issue 06a), and its source filter (06b).
//!
//! Everything is read off the typed syntax tree of the query (`opentide_spl::syntax_tree`, which is
//! `None` for text that does not parse), never the text: a `now()` in a string or a comment is no
//! call. A query that does not parse is [`QueryShape::Unknown`].
//!
//! # Shape
//!
//! A query is [`QueryShape::RowWise`] when every stage is a search or a command that reads one
//! event and writes one event (`COMMANDS`): `search` (and the bare terms of a query), `where`,
//! `eval`, `rex`, `regex`, `table`, `fields`, `rename`, `lookup`, `spath`, `mvexpand`, ... Every
//! other command of the catalog is not: a generating command (`tstats`, `inputlookup`,
//! `makeresults`), a transforming one (`stats`, `chart`, `top`, `sort`, which truncates at 10 000
//! results), `head`, `dedup`, `join`, `transaction`, `streamstats`, `eventstats`, `fillnull` (its
//! fields are those of all the results), `bin` (its buckets are told by the whole result), and
//! the commands that write. A subsearch (`[ search ... ]`), whose result is that of its own span,
//! is not row-wise either, and a macro (`` `name(1)` ``), which stands for text this tree does
//! not have, is not told. `eval` with `random()` is not row-wise.
//!
//! # Time
//!
//! Splunk reads "now" from the search job: a run's `earliest_time`, `latest_time` and `now`
//! parameters. A query's own `now()`, `relative_time(now(), ...)`, `earliest=` and `latest=`
//! need no rewrite, so `rebase` returns the text as it is and the connector sends the instant as
//! the job's `now` (issue 11c). What the job's `now` does not move, `rebase` refuses: `time()`
//! (the instant the event is evaluated), `makeresults`, `gentimes` and `reltime` (they read the
//! real clock), and a macro (which may hide any of them).

use jiff::Timestamp;
use opentide_spl::{SyntaxKind as K, SyntaxNode};

use super::classify::{Operators, combine};
use super::{NotRebasable, QueryShape, Rebase, SourceFilter};
use QueryShape::{Aggregating, RowWise, Unknown};

/// Each command of the SPL catalog (`data/catalogs/spl/commands.toml`), by its lower-case name,
/// with its class. A test lists the catalog against this table, so a command added to the catalog
/// fails it until it is classified here; the commands the grammar has a rule for are in it.
pub(super) const COMMANDS: Operators = Operators::new(&[
    ("abstract", Aggregating),
    ("accum", Aggregating),
    ("addcoltotals", Aggregating),
    ("addinfo", Aggregating),
    ("addtotals", Aggregating),
    ("af", Aggregating),
    ("analyzefields", Aggregating),
    ("anomalies", Aggregating),
    ("anomalousvalue", Aggregating),
    ("anomalydetection", Aggregating),
    ("append", Aggregating),
    ("appendcols", Aggregating),
    ("appendpipe", Aggregating),
    ("apply", Aggregating),
    ("ar", Aggregating),
    ("arules", Aggregating),
    ("associate", Aggregating),
    ("autoregress", Aggregating),
    ("bin", Aggregating),
    ("bucket", Aggregating),
    ("bucketdir", Aggregating),
    ("chart", Aggregating),
    ("cluster", Aggregating),
    ("cofilter", Aggregating),
    ("collect", Aggregating),
    ("common", Aggregating),
    ("concurrency", Aggregating),
    ("contingency", Aggregating),
    ("convert", RowWise),
    ("correlate", Aggregating),
    ("counttable", Aggregating),
    ("ctable", Aggregating),
    ("datamodel", Aggregating),
    ("dbinspect", Aggregating),
    ("dedup", Aggregating),
    ("delete", Aggregating),
    ("deletemodel", Aggregating),
    ("delta", Aggregating),
    ("diff", Aggregating),
    ("discretize", Aggregating),
    ("erex", Aggregating),
    ("eval", RowWise),
    ("eventcount", Aggregating),
    ("eventstats", Aggregating),
    ("excerpt", Aggregating),
    ("extract", RowWise),
    ("fieldformat", RowWise),
    ("fields", RowWise),
    ("fieldsummary", Aggregating),
    ("filldown", Aggregating),
    ("fillnull", Aggregating),
    ("findtypes", Aggregating),
    ("fit", Aggregating),
    ("folderize", Aggregating),
    ("foreach", Aggregating),
    ("format", Aggregating),
    ("from", Aggregating),
    ("fromjson", RowWise),
    ("gauge", Aggregating),
    ("gentimes", Aggregating),
    ("geom", Aggregating),
    ("geomfilter", Aggregating),
    ("geostats", Aggregating),
    ("head", Aggregating),
    ("highlight", Aggregating),
    ("hilite", Aggregating),
    ("history", Aggregating),
    ("iconify", Aggregating),
    ("inputcsv", Aggregating),
    ("inputlookup", Aggregating),
    ("iplocation", RowWise),
    ("join", Aggregating),
    ("kmeans", Aggregating),
    ("kv", RowWise),
    ("kvform", Aggregating),
    ("listmodels", Aggregating),
    ("loadjob", Aggregating),
    ("localize", Aggregating),
    ("localop", Aggregating),
    ("lookup", RowWise),
    ("macro", Aggregating),
    ("makecontinuous", Aggregating),
    ("makemv", RowWise),
    ("makeresults", Aggregating),
    ("maketable", Aggregating),
    ("map", Aggregating),
    ("mcollect", Aggregating),
    ("metadata", Aggregating),
    ("metasearch", Aggregating),
    ("meventcollect", Aggregating),
    ("mpreview", Aggregating),
    ("msearch", Aggregating),
    ("mstats", Aggregating),
    ("multikv", RowWise),
    ("multisearch", Aggregating),
    ("mvcombine", Aggregating),
    ("mvexpand", RowWise),
    ("nomv", RowWise),
    ("noop", Aggregating),
    ("outlier", Aggregating),
    ("outlierfilter", Aggregating),
    ("outputcsv", Aggregating),
    ("outputlookup", Aggregating),
    ("outputtext", Aggregating),
    ("overlap", Aggregating),
    ("pivot", Aggregating),
    ("predict", Aggregating),
    ("rangemap", RowWise),
    ("rare", Aggregating),
    ("redistribute", Aggregating),
    ("regex", RowWise),
    ("reltime", Aggregating),
    ("rename", RowWise),
    ("replace", RowWise),
    ("require", Aggregating),
    ("rest", Aggregating),
    ("return", Aggregating),
    ("reverse", Aggregating),
    ("rex", RowWise),
    ("rtorder", Aggregating),
    ("run", Aggregating),
    ("savedsearch", Aggregating),
    ("savedsplunk", Aggregating),
    ("score", Aggregating),
    ("script", Aggregating),
    ("scrub", Aggregating),
    ("search", RowWise),
    ("searchtxn", Aggregating),
    ("selfjoin", Aggregating),
    ("sendalert", Aggregating),
    ("sendemail", Aggregating),
    ("set", Aggregating),
    ("setfields", Aggregating),
    ("sichart", Aggregating),
    ("sirare", Aggregating),
    ("sistats", Aggregating),
    ("sitimechart", Aggregating),
    ("sitop", Aggregating),
    ("slc", Aggregating),
    ("sort", Aggregating),
    ("spath", RowWise),
    ("stash", Aggregating),
    ("stats", Aggregating),
    ("strcat", RowWise),
    ("streamstats", Aggregating),
    ("sumindex", Aggregating),
    ("summary", Aggregating),
    ("summaryindex", Aggregating),
    ("table", RowWise),
    ("tags", RowWise),
    ("tail", Aggregating),
    ("timechart", Aggregating),
    ("timewrap", Aggregating),
    ("tojson", RowWise),
    ("top", Aggregating),
    ("transaction", Aggregating),
    ("transam", Aggregating),
    ("transpose", Aggregating),
    ("trendline", Aggregating),
    ("tscollect", Aggregating),
    ("tstats", Aggregating),
    ("typeahead", Aggregating),
    ("typelearner", Aggregating),
    ("typer", Aggregating),
    ("union", Aggregating),
    ("uniq", Aggregating),
    ("untable", Aggregating),
    ("walklex", Aggregating),
    ("where", RowWise),
    ("x11", Aggregating),
    ("xmlkv", RowWise),
    ("xmlunescape", Aggregating),
    ("xpath", RowWise),
    ("xyseries", Aggregating),
]);

/// The functions of an expression that give another value on another run.
const NOT_PER_EVENT: &[&str] = &["random"];

/// The commands that read the real clock, which a job's `now` does not move.
const READS_THE_CLOCK: &[&str] = &["gentimes", "makeresults", "reltime"];

/// The fields of a search (and the options of a command) that are a time bound of the job.
const TIME_BOUNDS: &[&str] = &["_index_earliest", "_index_latest", "earliest", "latest"];

/// The tree of `text` when it parses clean and holds a stage: the empty text and a text of
/// comments are no query, so every function below treats them as it does text that does not parse
/// (as KQL's do).
fn tree(text: &str) -> Option<SyntaxNode> {
    let root = opentide_spl::syntax_tree(text)?;
    root.descendants()
        .any(|node| is_stage(&node))
        .then_some(root)
}

/// How `text` relates to the rows each run sees.
pub(super) fn classify(text: &str) -> QueryShape {
    let Some(root) = tree(text) else {
        return Unknown;
    };
    let mut stages = 0_usize;
    let mut parts: Vec<QueryShape> = Vec::new();
    for node in root.descendants() {
        let part = match node.kind() {
            K::SUBSEARCH => Aggregating,
            K::MACRO_CALL => Unknown,
            K::FUNCTION_CALL => match command_name(&node) {
                Some(name) if NOT_PER_EVENT.contains(&name.as_str()) => Aggregating,
                _ => RowWise,
            },
            kind if is_stage(&node) => {
                stages += 1;
                stage_shape(&node, kind)
            }
            _ => RowWise,
        };
        parts.push(part);
    }
    if stages == 0 {
        return Unknown;
    }
    combine(parts)
}

/// Whether `node` is a stage of a pipeline: a child node of one.
fn is_stage(node: &SyntaxNode) -> bool {
    node.parent()
        .is_some_and(|parent| parent.kind() == K::PIPELINE)
}

/// The class of a stage other than a macro alone (which `classify` takes first, as not told): a
/// bare search by its terms, a command by its name. A macro stage is no command of ours either,
/// and the macro in it is not told.
fn stage_shape(stage: &SyntaxNode, kind: K) -> QueryShape {
    match kind {
        K::BARE_SEARCH => COMMANDS.shape("search"),
        _ => command_name(stage).map_or(Unknown, |name| COMMANDS.shape(&name)),
    }
}

/// The lower-case name of a command, of a call or of a field: the text of the first token of
/// `stage`.
fn command_name(stage: &SyntaxNode) -> Option<String> {
    stage
        .first_token()
        .map(|keyword| keyword.text().to_ascii_lowercase())
}

/// Whether `text` reads the clock: a call of `now()`, `time()` or `relative_time()`, an `earliest`
/// or `latest` bound, a command that generates by the clock. A macro might, and text that does not
/// parse might, so both are taken to.
pub(super) fn time_relative(text: &str) -> bool {
    let Some(root) = tree(text) else {
        return true;
    };
    root.descendants().any(|node| reads_clock(&node))
}

/// Whether `node` reads the clock.
fn reads_clock(node: &SyntaxNode) -> bool {
    match node.kind() {
        K::MACRO_CALL => true,
        K::FUNCTION_CALL => command_name(node)
            .is_some_and(|name| matches!(name.as_str(), "now" | "relative_time" | "time")),
        K::FIELD_VALUE | K::COMMAND_OPTION => {
            command_name(node).is_some_and(|name| TIME_BOUNDS.contains(&name.as_str()))
        }
        kind if node.parent().is_some_and(|p| p.kind() == K::PIPELINE) => {
            kind != K::BARE_SEARCH
                && command_name(node).is_some_and(|name| READS_THE_CLOCK.contains(&name.as_str()))
        }
        _ => false,
    }
}

/// [`Rebase::JobParameter`]: Splunk takes the instant as a parameter of the job (`now`, beside
/// `earliest_time` and `latest_time`), and `now()`, `relative_time(now(), ...)` and the time
/// modifiers follow it, so the text is sent as it is.
///
/// Refused, for text the job's `now` does not move: [`NotRebasable::Generator`] for `time()`,
/// `makeresults`, `gentimes` and `reltime`; [`NotRebasable::Unsupported`] for a macro (which may
/// hide any of them); [`NotRebasable::Malformed`] for text that does not parse.
pub(super) fn rebase(text: &str, now: Timestamp) -> Result<Rebase, NotRebasable> {
    let _ = now;
    let root = tree(text).ok_or(NotRebasable::Malformed)?;
    let mut macros = false;
    for node in root.descendants() {
        match node.kind() {
            K::MACRO_CALL => macros = true,
            K::FUNCTION_CALL if command_name(&node).is_some_and(|name| name == "time") => {
                return Err(NotRebasable::Generator);
            }
            kind if node.parent().is_some_and(|p| p.kind() == K::PIPELINE)
                && kind != K::BARE_SEARCH
                && command_name(&node)
                    .is_some_and(|name| READS_THE_CLOCK.contains(&name.as_str())) =>
            {
                return Err(NotRebasable::Generator);
            }
            _ => {}
        }
    }
    if macros {
        Err(NotRebasable::Unsupported)
    } else {
        Ok(Rebase::JobParameter)
    }
}

/// The fields of a first search that name where events come from, in the order the source is
/// taken from them: the one the query narrows by most.
const SOURCE_FIELDS: [&str; 3] = ["index", "sourcetype", "source"];

/// The commands that read events of a source of their own, whose events a count of the first
/// search would miss.
const OTHER_SOURCE_COMMANDS: &[&str] = &[
    "append",
    "appendcols",
    "appendpipe",
    "datamodel",
    "from",
    "inputcsv",
    "inputlookup",
    "join",
    "loadjob",
    "map",
    "multisearch",
    "savedsearch",
    "tstats",
    "union",
];

/// Whether the query may read events of a source other than its first search: a subsearch, a
/// command that reads another source, or a macro, which hides what it reads.
fn reads_another_source(root: &SyntaxNode) -> bool {
    root.descendants().any(|node| match node.kind() {
        K::SUBSEARCH | K::MACRO_CALL => true,
        _ => {
            is_stage(&node)
                && node.kind() != K::BARE_SEARCH
                && command_name(&node)
                    .is_some_and(|name| OTHER_SOURCE_COMMANDS.contains(&name.as_str()))
        }
    })
}

/// The sources the first search of `text` names, and a query that counts their events.
///
/// The source only, never the detection logic: the spec counts "the table, index, data view,
/// repository or stream, before the detection logic". The terms are the `index=` (or `index IN`),
/// `sourcetype=` and `source=` terms of the search the query starts with (a bare search or a
/// `search` command; a `tstats`, a `from` or a macro first names no source here), as the search ANDs
/// them: `(index=a OR index=b)` is two sources and counts both. The sources are the
/// values of the first of those fields the search has, and the other fields only narrow the count.
/// A term that is negated, that tests anything but equality or whose value is all wildcard
/// (`index=*`) is no source, and neither is anything else the search holds (`host=x`, time
/// modifiers, words). `None` when the query may read another source (a subsearch, `join`, `append`,
/// `union`, `multisearch`, a macro, ...: the spec sums every source, and one count of the first would
/// report `no_data` for a rule whose other source has events), when the search has no such term, names
/// two of the same field (one count cannot sum two conjunctions), tests one with `TERM()` or `CASE()`, or ORs at its top level (`OR` binds tighter than the implicit
/// `AND`, and the query cannot say which terms it joins).
// unproved(pending #5394)
pub(super) fn source_filter(text: &str) -> Option<SourceFilter> {
    let root = tree(text)?;
    if reads_another_source(&root) {
        return None;
    }
    let stage = root.first_child()?.first_child()?;
    let search = match stage.kind() {
        K::BARE_SEARCH => stage,
        K::SEARCH_COMMAND => stage
            .children()
            .find(|child| child.kind() == K::SEARCH_EXPRESSION)?,
        _ => return None,
    };
    if search.descendants().any(|node| holds_directive(&node)) {
        return None;
    }
    let mut pieces: Vec<Piece> = Vec::new();
    let mut negated = false;
    for item in search.children() {
        match item.kind() {
            K::SEARCH_BOOLEAN => {
                let word = item.text().to_string();
                if word.eq_ignore_ascii_case("or") {
                    return None;
                }
                negated = word.eq_ignore_ascii_case("not");
                continue;
            }
            K::FIELD_VALUE if !negated => pieces.extend(piece(&item)),
            K::IN_CLAUSE if !negated => pieces.extend(in_piece(&item)),
            K::SEARCH_GROUP if !negated => pieces.extend(group_piece(&item)),
            _ => {}
        }
        negated = false;
    }
    let field = SOURCE_FIELDS
        .iter()
        .find(|field| pieces.iter().any(|piece| piece.field == **field))?;
    let mut primary = pieces.iter().filter(|piece| piece.field == *field);
    let first = primary.next()?;
    if primary.next().is_some() {
        return None;
    }
    let terms: Vec<&str> = pieces.iter().map(|piece| piece.text.as_str()).collect();
    let indexes = (*field == "index").then(|| first.values.clone());
    Some(
        SourceFilter::new(
            first.values.clone(),
            format!("{} | stats count", terms.join(" ")),
        )
        .with_retention(indexes),
    )
}

/// A term of a search that names a source: its field, its text and the values it tests.
struct Piece {
    field: &'static str,
    text: String,
    values: Vec<String>,
}

/// `index=main`, `sourcetype="a b"`: the source term `node` is, when it is one.
fn piece(node: &SyntaxNode) -> Option<Piece> {
    let (field, value) = source_term(node)?;
    Some(Piece {
        field,
        text: node.text().to_string(),
        values: vec![value],
    })
}

/// `index IN (a, b)`: the source terms `node` is, with each value a source.
fn in_piece(node: &SyntaxNode) -> Option<Piece> {
    let name = node.first_child()?.text().to_string();
    let field = SOURCE_FIELDS.iter().find(|field| **field == name)?;
    let list = node
        .children()
        .find(|child| child.kind() == K::VALUE_LIST)?;
    let values: Vec<String> = list
        .children()
        .map(|item| item.text().to_string().trim_matches('"').to_owned())
        .collect();
    let useful = !values.is_empty()
        && values
            .iter()
            .all(|value| !value.is_empty() && !value.chars().all(|c| c == '*'));
    useful.then(|| Piece {
        field,
        text: node.text().to_string(),
        values,
    })
}

/// `(index=a OR index=b)`: a group of source terms of one field joined by `OR`, and nothing else.
fn group_piece(group: &SyntaxNode) -> Option<Piece> {
    let expression = group
        .children()
        .find(|child| child.kind() == K::SEARCH_EXPRESSION)?;
    let mut field = None;
    let mut values = Vec::new();
    let mut expect_term = true;
    for item in expression.children() {
        if expect_term {
            let (name, value) = source_term(&item)?;
            if *field.get_or_insert(name) != name {
                return None;
            }
            values.push(value);
        } else if item.kind() != K::SEARCH_BOOLEAN
            || !item.text().to_string().eq_ignore_ascii_case("or")
        {
            return None;
        }
        expect_term = !expect_term;
    }
    if expect_term {
        return None;
    }
    Some(Piece {
        field: field?,
        text: group.text().to_string(),
        values,
    })
}

/// Whether `node` tests a source field with `TERM(x)` or `CASE(x)`: Splunk reads the source it names,
/// which is not read here.
// unproved(pending #5394)
fn holds_directive(node: &SyntaxNode) -> bool {
    matches!(node.kind(), K::FIELD_VALUE | K::IN_CLAUSE)
        && node
            .first_child()
            .is_some_and(|name| SOURCE_FIELDS.contains(&name.text().to_string().as_str()))
        && node
            .children()
            .flat_map(|values| values.children())
            .any(|value| matches!(value.kind(), K::TERM_CLAUSE | K::CASE_CLAUSE))
}

/// The source field `node` tests for equality, and the value, when it is a useful one.
// unproved(pending #5394)
fn source_term(node: &SyntaxNode) -> Option<(&'static str, String)> {
    if node.kind() != K::FIELD_VALUE {
        return None;
    }
    let name = node.first_child()?.text().to_string();
    let field = SOURCE_FIELDS.iter().find(|field| **field == name)?;
    let equals = node
        .children_with_tokens()
        .filter_map(|element| element.into_token())
        .any(|token| token.kind() == K::EQ);
    let value = node
        .children()
        .find(|child| child.kind() == K::FIELD_VALUE_RHS)?;
    let value = value.text().to_string();
    let value = value.trim_matches('"');
    (equals && !value.is_empty() && !value.chars().all(|c| c == '*'))
        .then(|| (*field, value.to_owned()))
}

#[cfg(test)]
mod tests {
    use super::*;

    const NOW: &str = "2026-12-04T01:00:00Z";

    fn shape(text: &str) -> QueryShape {
        classify(text)
    }

    fn rebased(text: &str) -> Result<Rebase, NotRebasable> {
        rebase(text, NOW.parse().unwrap())
    }

    /// The commands that read one event and write one event: written here, not read from
    /// [`COMMANDS`], so that the table and the tree must agree.
    const ROW_WISE: &[&str] = &[
        "convert",
        "eval",
        "extract",
        "fieldformat",
        "fields",
        "fromjson",
        "iplocation",
        "kv",
        "lookup",
        "makemv",
        "multikv",
        "mvexpand",
        "nomv",
        "rangemap",
        "regex",
        "rename",
        "replace",
        "rex",
        "search",
        "spath",
        "strcat",
        "table",
        "tags",
        "tojson",
        "where",
        "xmlkv",
        "xpath",
    ];

    /// A query with the command after a search, with the arguments the grammar needs of it.
    fn sample(name: &str) -> String {
        match name {
            "join" => "index=main | join host [ search index=x ]".to_owned(),
            "fieldformat" => "index=main | fieldformat a=1".to_owned(),
            "foreach" => "index=main | foreach a [ eval b=1 ]".to_owned(),
            "rex" => "index=main | rex field=_raw \"(?<x>.)\"".to_owned(),
            "rename" => "index=main | rename a as b".to_owned(),
            "head" | "tail" => format!("index=main | {name} 5"),
            "lookup" => "index=main | lookup t a OUTPUT b".to_owned(),
            "eval" => "index=main | eval a=1".to_owned(),
            _ => format!("index=main | {name} a"),
        }
    }

    fn catalog_commands() -> Vec<String> {
        opentide_spl::Catalog::cached()
            .commands
            .iter()
            .map(|command| command.name.clone())
            .collect()
    }

    /// A macro that more follows stands for a command nobody can know, as a macro alone does.
    #[test]
    fn a_macro_stage_is_not_told_as_a_macro_alone_is_not() {
        for text in [
            "index=main | `m` a=1",
            "| `m` a=1",
            "| `cim_x`",
            "| `cim_x` a=1",
            "index=main | `m` by host",
        ] {
            assert_eq!(shape(text), QueryShape::Unknown, "{text}");
            assert!(time_relative(text), "{text}");
            assert!(
                matches!(rebased(text), Err(NotRebasable::Unsupported)),
                "{text}"
            );
            assert!(source_filter(text).is_none(), "{text}");
        }
    }

    #[test]
    fn the_command_table_is_sorted_without_a_duplicate() {
        assert!(COMMANDS.is_sorted());
    }

    #[test]
    fn every_catalog_command_is_classified() {
        let names = catalog_commands();
        assert_eq!(names.len(), 174, "the catalog has gained or lost commands");
        for name in &names {
            assert!(COMMANDS.lists(name), "`{name}` has no class in COMMANDS");
        }
        for listed in COMMANDS.names() {
            assert!(
                names.iter().any(|name| name == listed),
                "COMMANDS lists `{listed}`, which the catalog does not have"
            );
        }
        for row_wise in ROW_WISE {
            assert!(
                names.iter().any(|name| name == row_wise),
                "`{row_wise}` is not a command of the catalog"
            );
        }
    }

    #[test]
    fn every_command_has_the_class_its_table_row_says_in_a_pipeline() {
        let mut wrong = Vec::new();
        for name in catalog_commands() {
            let expected = if ROW_WISE.contains(&name.as_str()) {
                RowWise
            } else {
                Aggregating
            };
            assert_eq!(COMMANDS.shape(&name), expected, "table row of `{name}`");
            let query = sample(&name);
            let got = shape(&query);
            if got != expected {
                wrong.push(format!("`{query}`: {got:?}, not {expected:?}"));
            }
        }
        assert_eq!(wrong, Vec::<String>::new());
    }

    #[test]
    fn a_command_is_told_by_its_name_whatever_the_case() {
        assert_eq!(shape("index=main | WHERE a=1"), RowWise);
        assert_eq!(shape("index=main | Stats count"), Aggregating);
    }

    #[test]
    fn a_search_with_a_where_and_an_eval_is_row_wise() {
        assert_eq!(
            shape(
                "index=main sourcetype=WinEventLog EventCode=4625 | where a > 1 | eval b = a * 2 | table a b"
            ),
            RowWise
        );
    }

    #[test]
    fn one_stats_after_row_wise_stages_makes_it_aggregating() {
        assert_eq!(
            shape("index=main | where a > 1 | table a | stats count by a"),
            Aggregating
        );
    }

    #[test]
    fn a_head_after_a_search_is_aggregating_because_it_changes_with_the_span() {
        assert_eq!(shape("index=main | head 10"), Aggregating);
        assert_eq!(shape("index=main | tail 10"), Aggregating);
    }

    #[test]
    fn a_sort_is_aggregating_because_it_truncates() {
        assert_eq!(shape("index=main | sort a"), Aggregating);
        assert_eq!(shape("index=main | sort 0 a"), Aggregating);
    }

    #[test]
    fn a_fillnull_is_aggregating_because_its_fields_are_those_of_all_the_results() {
        assert_eq!(shape("index=main | fillnull value=0"), Aggregating);
    }

    #[test]
    fn a_dedup_is_aggregating() {
        assert_eq!(shape("index=main | dedup a"), Aggregating);
    }

    #[test]
    fn a_query_of_bare_terms_is_row_wise() {
        assert_eq!(shape("index=main sourcetype=x a=1"), RowWise);
        assert_eq!(shape("index=main (a=1 OR b=2) NOT c=3"), RowWise);
        assert_eq!(shape("index=main app IN (\"a\", \"b\")"), RowWise);
    }

    #[test]
    fn the_search_command_is_row_wise() {
        assert_eq!(shape("search index=main a=1 | where b=2"), RowWise);
    }

    #[test]
    fn a_generating_command_first_is_aggregating() {
        assert_eq!(shape("| tstats count where index=main"), Aggregating);
        assert_eq!(shape("| inputlookup a.csv | where b=1"), Aggregating);
        assert_eq!(shape("| makeresults | eval a=1"), Aggregating);
    }

    #[test]
    fn a_subsearch_is_aggregating() {
        assert_eq!(
            shape("index=main [ search index=other | fields host ] | where a=1"),
            Aggregating
        );
        assert_eq!(
            shape("index=main | where a=1 | join host [ search index=other ]"),
            Aggregating
        );
    }

    #[test]
    fn a_macro_is_not_told() {
        assert_eq!(shape("`get_events` | where a=1"), Unknown);
        assert_eq!(shape("index=main | `normalize(a)` | where a=1"), Unknown);
        assert_eq!(shape("index=main `filter` | where a=1"), Unknown);
    }

    #[test]
    fn a_macro_does_not_outweigh_an_aggregating_stage() {
        assert_eq!(shape("`get_events` | stats count"), Aggregating);
    }

    #[test]
    fn an_eval_with_random_is_aggregating_and_with_other_functions_is_row_wise() {
        assert_eq!(shape("index=main | eval r = random()"), Aggregating);
        assert_eq!(shape("index=main | eval r = lower(a) . len(b)"), RowWise);
    }

    #[test]
    fn an_unknown_command_is_not_told() {
        assert_eq!(shape("index=main | frobnicate a"), Unknown);
        assert_eq!(shape("index=main | where a=1 | frobnicate a"), Unknown);
    }

    #[test]
    fn an_aggregating_command_outweighs_one_not_told() {
        assert_eq!(
            shape("index=main | frobnicate a | stats count"),
            Aggregating
        );
    }

    #[test]
    fn text_that_does_not_parse_is_not_told() {
        assert_eq!(shape("index=main | where (a=1"), Unknown);
        assert_eq!(shape("index=main | | where a=1"), Unknown);
        assert_eq!(shape("index=main | eval a="), Unknown);
    }

    #[test]
    fn text_with_no_query_is_not_told_might_read_the_clock_and_is_malformed_to_rebase() {
        for text in ["", "   \n", "```only a comment```"] {
            assert_eq!(shape(text), Unknown, "{text:?}");
            assert!(time_relative(text), "{text:?}");
            assert_eq!(rebased(text), Err(NotRebasable::Malformed), "{text:?}");
        }
    }

    #[test]
    fn a_command_named_in_a_string_or_a_comment_is_no_command() {
        assert_eq!(
            shape("index=main a=\"| stats count\" | where b=\"| head 1\" ```| stats count```"),
            RowWise
        );
    }

    #[test]
    fn a_field_named_after_a_command_is_no_command() {
        assert_eq!(shape("index=main | where stats=1 and head>2"), RowWise);
    }

    #[test]
    fn a_million_byte_query_is_classified() {
        let mut query = String::from("index=main");
        while query.len() < 1 << 20 {
            query.push_str(" | where a=1");
        }
        assert_eq!(shape(&query), RowWise);
        query.push_str(" | stats count");
        assert_eq!(shape(&query), Aggregating);
    }

    #[test]
    fn a_deep_query_is_classified_without_overflowing() {
        let deep = format!(
            "index=main | where {}a{}",
            "(".repeat(5_000),
            ")".repeat(5_000)
        );
        assert_ne!(shape(&deep), RowWise);
        let nested = format!(
            "index=main {}{}",
            "[ search a ".repeat(500),
            "]".repeat(500)
        );
        assert_ne!(shape(&nested), RowWise);
    }

    // ---- time_relative

    #[test]
    fn now_time_and_relative_time_read_the_clock() {
        assert!(time_relative("index=main | where _time > now() - 3600"));
        assert!(time_relative("index=main | eval a = time()"));
        assert!(time_relative(
            "index=main | where _time > relative_time(now(), \"-1d@d\")"
        ));
        assert!(time_relative("index=main | eval a = NOW()"));
    }

    #[test]
    fn the_time_modifiers_of_a_search_read_the_clock() {
        assert!(time_relative("index=main earliest=-1h | where a=1"));
        assert!(time_relative("index=main latest=now a=1"));
        assert!(time_relative("index=main _index_earliest=-1h"));
        assert!(time_relative("index=main _index_latest=-1h"));
        assert!(time_relative("index=main EARLIEST=-1h"));
        assert!(time_relative("search earliest=-1d index=main"));
    }

    #[test]
    fn the_generators_by_the_clock_read_it() {
        assert!(time_relative("| makeresults"));
        assert!(time_relative("| gentimes start=-1"));
        assert!(time_relative("index=main | reltime"));
    }

    #[test]
    fn a_macro_might_read_the_clock() {
        assert!(time_relative("index=main `window` | where a=1"));
    }

    #[test]
    fn a_query_without_the_clock_does_not_read_it() {
        assert!(!time_relative(
            "index=main a=1 | where b > 2 | stats count by c"
        ));
        assert!(!time_relative(
            "index=main | eval a = strftime(_time, \"%H\")"
        ));
        assert!(!time_relative("index=main | table earliest_time"));
    }

    #[test]
    fn now_in_a_string_a_comment_or_a_field_is_not_the_clock() {
        assert!(!time_relative(
            "index=main a=\"now()\" | where b=\"time()\""
        ));
        assert!(!time_relative("index=main ```now() earliest=-1h``` a=1"));
        assert!(!time_relative("index=main | where now=1 and time=2"));
    }

    #[test]
    fn a_field_or_a_value_named_like_a_generator_is_no_generator() {
        for query in [
            "index=main | where makeresults=1",
            "index=main makeresults=1",
            "index=main | where gentimes=1 and reltime=2",
            "index=main | eval a=reltime",
            "index=main | table makeresults gentimes reltime",
            "index=main | stats count by makeresults",
        ] {
            assert!(!time_relative(query), "{query}");
            assert_eq!(rebased(query), Ok(Rebase::JobParameter), "{query}");
        }
    }

    #[test]
    fn text_that_does_not_parse_might_read_the_clock() {
        assert!(time_relative("index=main | where (a=1"));
    }

    // ---- rebase

    #[test]
    fn a_query_that_reads_the_job_clock_is_left_for_the_job_parameters() {
        for query in [
            "index=main earliest=-1h latest=now | where _time > now() - 60",
            "index=main | where _time > relative_time(now(), \"-1d@d\")",
            "index=main a=1 | stats count",
        ] {
            assert_eq!(rebased(query), Ok(Rebase::JobParameter), "{query}");
        }
    }

    #[test]
    fn what_the_job_clock_does_not_move_is_not_rebasable() {
        for query in [
            "| gentimes start=-1 | eval a=1",
            "| makeresults | eval a=1",
            "index=main | reltime",
            "index=main | eval a = time()",
            "index=main | where _time > now() | eval a = time()",
        ] {
            assert_eq!(rebased(query), Err(NotRebasable::Generator), "{query}");
        }
    }

    #[test]
    fn a_macro_is_not_rebasable_because_it_hides_what_it_reads() {
        assert_eq!(
            rebased("index=main `window` | where a=1"),
            Err(NotRebasable::Unsupported)
        );
    }

    #[test]
    fn text_that_does_not_parse_is_not_rebasable() {
        assert_eq!(
            rebased("index=main | where (a=1"),
            Err(NotRebasable::Malformed)
        );
    }

    #[test]
    fn a_generator_named_in_a_string_does_not_stop_a_rebase() {
        let query = "index=main a=\"| makeresults\" | where b=\"time()\"";
        assert_eq!(rebased(query), Ok(Rebase::JobParameter));
    }

    fn sources(text: &str) -> Option<(Vec<String>, String)> {
        source_filter(text).map(|filter| (filter.sources, filter.count_query))
    }

    fn found(sources: &[&str], count: &str) -> Option<(Vec<String>, String)> {
        Some((
            sources.iter().map(|s| (*s).to_owned()).collect(),
            count.to_owned(),
        ))
    }

    #[test]
    fn the_source_is_the_index_of_the_first_search() {
        assert_eq!(
            sources("index=main sourcetype=foo bar | stats count"),
            found(&["main"], "index=main sourcetype=foo | stats count")
        );
        assert_eq!(
            sources("index=main | where a=1"),
            found(&["main"], "index=main | stats count")
        );
        assert_eq!(
            sources("search index=main host=x"),
            found(&["main"], "index=main | stats count")
        );
    }

    #[test]
    fn a_quoted_value_is_unquoted_in_the_sources_and_kept_in_the_query() {
        assert_eq!(
            sources("index=\"my idx\" source=\"/var/log/x\""),
            found(
                &["my idx"],
                "index=\"my idx\" source=\"/var/log/x\" | stats count"
            )
        );
    }

    #[test]
    fn a_group_of_indexes_is_each_one_a_source() {
        assert_eq!(
            sources("(index=a OR index=b) host=x | where a=1"),
            found(&["a", "b"], "(index=a OR index=b) | stats count")
        );
        assert_eq!(
            sources("(index=a OR index=b OR index=c) sourcetype=s"),
            found(
                &["a", "b", "c"],
                "(index=a OR index=b OR index=c) sourcetype=s | stats count"
            )
        );
    }

    #[test]
    fn without_an_index_the_sourcetype_and_then_the_source_are_the_source() {
        assert_eq!(
            sources("sourcetype=syslog host=x"),
            found(&["syslog"], "sourcetype=syslog | stats count")
        );
        assert_eq!(
            sources("source=\"/var/log/x\""),
            found(&["/var/log/x"], "source=\"/var/log/x\" | stats count")
        );
        assert_eq!(
            sources("source=/a sourcetype=s"),
            found(&["s"], "source=/a sourcetype=s | stats count")
        );
    }

    #[test]
    fn only_an_index_is_a_retention_name() {
        let held = |text: &str| source_filter(text).map(|filter| filter.retention);
        assert_eq!(
            held("index=main sourcetype=foo"),
            Some(Some(vec!["main".to_owned()]))
        );
        assert_eq!(
            held("(index=a OR index=b) sourcetype=s"),
            Some(Some(vec!["a".to_owned(), "b".to_owned()]))
        );
        assert_eq!(
            held("index IN (a, web*)"),
            Some(Some(vec!["a".to_owned(), "web*".to_owned()]))
        );
        // a sourcetype or a source is no index
        assert_eq!(held("sourcetype=syslog host=x"), Some(None));
        assert_eq!(held("source=/a sourcetype=s"), Some(None));
        assert_eq!(held("index=* sourcetype=x"), Some(None));
    }

    #[test]
    fn a_wildcard_only_value_is_no_source() {
        assert_eq!(sources("index=* | head 1"), None);
        assert_eq!(sources("index=\"*\""), None);
        assert_eq!(sources("index=** host=x"), None);
        assert_eq!(
            sources("index=* sourcetype=x"),
            found(&["x"], "sourcetype=x | stats count")
        );
        assert_eq!(
            sources("index=web* sourcetype=x"),
            found(&["web*"], "index=web* sourcetype=x | stats count")
        );
    }

    #[test]
    fn a_term_that_is_negated_or_is_not_an_equality_is_no_source() {
        assert_eq!(sources("NOT index=a"), None);
        assert_eq!(sources("index!=a"), None);
        assert_eq!(
            sources("index=a NOT index=b"),
            found(&["a"], "index=a | stats count")
        );
        assert_eq!(
            sources("NOT index=b index=a"),
            found(&["a"], "index=a | stats count")
        );
        assert_eq!(
            sources("NOT host=x index=a"),
            found(&["a"], "index=a | stats count")
        );
    }

    #[test]
    fn a_negated_group_is_no_source_and_the_term_after_it_is() {
        assert_eq!(
            sources("NOT (index=a OR index=b) index=c"),
            found(&["c"], "index=c | stats count")
        );
        assert_eq!(sources("NOT (index=a OR index=b)"), None);
        // the negation is of the one group, not of what follows it
        assert_eq!(
            sources("NOT (index=a OR index=b) (index=c OR index=d)"),
            found(&["c", "d"], "(index=c OR index=d) | stats count")
        );
        assert_eq!(
            sources("NOT index IN (a, b) index=c"),
            found(&["c"], "index=c | stats count")
        );
    }

    #[test]
    fn two_terms_of_one_field_cannot_be_summed_by_one_count() {
        assert_eq!(sources("index=a index=b"), None);
        assert_eq!(sources("(index=a OR index=b) index=c"), None);
        assert_eq!(sources("index=a OR index=b"), None);
        assert_eq!(
            sources("index=a sourcetype=x sourcetype=y"),
            found(&["a"], "index=a sourcetype=x sourcetype=y | stats count")
        );
        assert_eq!(sources("sourcetype=x sourcetype=y"), None);
    }

    #[test]
    fn a_group_that_is_not_only_one_field_ored_is_no_source() {
        assert_eq!(sources("(index=a OR sourcetype=b) host=x"), None);
        // an explicit AND, or a NOT, between two terms of one field is not an OR
        assert_eq!(sources("(index=a AND index=b) host=x"), None);
        assert_eq!(sources("(index=a NOT index=b) host=x"), None);
        assert_eq!(
            sources("(index=a AND index=b) sourcetype=s"),
            found(&["s"], "sourcetype=s | stats count")
        );
        assert_eq!(
            sources("(index=a OR index=b) sourcetype=s"),
            found(
                &["a", "b"],
                "(index=a OR index=b) sourcetype=s | stats count"
            )
        );
        // only an uppercase `OR` is the operator: Splunk reads `or` as a word
        assert_eq!(sources("(index=a or index=b)"), None);
        assert_eq!(
            sources("(index=a AND host=x) sourcetype=s"),
            found(&["s"], "sourcetype=s | stats count")
        );
        assert_eq!(
            sources("(index=a OR host=x) sourcetype=s"),
            found(&["s"], "sourcetype=s | stats count")
        );
        assert_eq!(
            sources("(index=a OR index=b host=x) sourcetype=s"),
            found(&["s"], "sourcetype=s | stats count")
        );
    }

    #[test]
    fn a_query_that_does_not_start_with_a_search_names_no_source() {
        assert_eq!(sources("| tstats count where index=main"), None);
        assert_eq!(sources("| makeresults | search index=main"), None);
        assert_eq!(sources("host=x | search index=main"), None);
        assert_eq!(sources("`macro` | stats count"), None);
        assert_eq!(sources("earliest=-1h latest=now"), None);
    }

    #[test]
    fn text_that_does_not_parse_or_holds_no_query_has_no_source() {
        assert_eq!(sources(""), None);
        assert_eq!(sources("index=main | stats count by ("), None);
        assert_eq!(sources("index=main | ["), None);
    }

    #[test]
    fn index_in_a_list_is_each_value_a_source() {
        assert_eq!(
            sources("index IN (a, b) host=x"),
            found(&["a", "b"], "index IN (a, b) | stats count")
        );
        assert_eq!(
            sources("index IN (\"my idx\", b)"),
            found(&["my idx", "b"], "index IN (\"my idx\", b) | stats count")
        );
        assert_eq!(
            sources("sourcetype IN (s, t) index=a"),
            found(&["a"], "sourcetype IN (s, t) index=a | stats count")
        );
        assert_eq!(sources("index IN (*)"), None);
        // A directive names a source that is not read here, so none may be left out.
        assert_eq!(sources("index=TERM(a)"), None);
        assert_eq!(sources("index IN (a, TERM(b))"), None);
        assert_eq!(
            sources("index=a user=CASE(s)"),
            found(&["a"], "index=a | stats count")
        );
        for text in [
            "index=TERM(a) sourcetype=s",
            "index=a index=TERM(b)",
            "index=a (index=b OR index=CASE(c))",
        ] {
            assert_eq!(sources(text), None, "`{text}`");
        }
        assert_eq!(sources("index IN (a, *)"), None);
        assert_eq!(sources("host IN (a, b)"), None);
        assert_eq!(
            sources("NOT index IN (a, b) sourcetype=x"),
            found(&["x"], "sourcetype=x | stats count")
        );
        assert_eq!(sources("index IN (a) index=b"), None);
    }

    #[test]
    fn a_query_that_may_read_another_source_names_none() {
        for text in [
            "index=a | join x [search index=b]",
            "index=a | append [search index=b]",
            "index=a | appendcols [search index=b]",
            "index=a | appendpipe [stats count]",
            "index=a | union [search index=b]",
            "index=a | multisearch [search index=b]",
            "index=a | map search=\"search index=b\"",
            "index=a | inputlookup l.csv",
            "index=a | tstats count where index=b",
            "index=a | where x IN [search index=b | fields x]",
            "index=a | `macro(1)`",
            "`macro` index=a",
        ] {
            assert_eq!(sources(text), None, "`{text}`");
        }
        // A command that reads no other source still names the first.
        assert_eq!(
            sources("index=a | stats count by x"),
            found(&["a"], "index=a | stats count")
        );
    }

    #[test]
    fn a_detection_predicate_is_not_in_the_count() {
        let filter =
            source_filter("index=wineventlog EventCode=1102 NOT user=admin | stats count by host")
                .unwrap();
        assert_eq!(filter.count_query, "index=wineventlog | stats count");
    }
}

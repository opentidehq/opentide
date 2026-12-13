//! SPL: the shape of a query, whether its time functions need rebasing, and how to rebase them
//! (issue 06a; the source filter is 06b's).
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
            K::PIPELINE => RowWise,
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

/// The class of a stage: a bare search by its terms, a macro as not told, a command by its name.
fn stage_shape(stage: &SyntaxNode, kind: K) -> QueryShape {
    match kind {
        K::BARE_SEARCH => COMMANDS.shape("search"),
        K::MACRO_CALL => Unknown,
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

/// The sources `text` reads. Issue 06b fills it.
pub(super) fn source_filter(text: &str) -> Option<SourceFilter> {
    let _ = text;
    None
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

    #[test]
    fn the_source_filter_is_not_this_files() {
        assert_eq!(source_filter("index=main"), None);
    }
}

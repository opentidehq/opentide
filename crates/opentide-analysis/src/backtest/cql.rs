//! CQL: the shape of a query, whether its time functions need rebasing, how to rebase them, and
//! its source filter (issue 06b).
//!
//! Everything is read off the typed syntax tree of the query (`opentide_cql::parser::parse`), never
//! the text, so a `now()` in a string or a regex is no call. A query that does not parse, or holds
//! no query, is [`QueryShape::Unknown`], time-relative and [`NotRebasable::Malformed`].
//!
//! # Shape
//!
//! A query is [`QueryShape::RowWise`] when it is filters (free text, `field=value`, tags, boolean
//! combinations), `case` and `match` statements, assignments (`a := b`), and calls of the functions
//! of the catalog that read one event and write one event (`FUNCTIONS`: `eval`, `regex`, `parseJson`,
//! `format`, `rename`, `lower`, `time:hour`, `math:abs`, ...). Everything else is not: an aggregating
//! function (`groupBy`, `count`, `stats`, `head`, `tail`, `sort`, `top`, `bucket`, `table`, ...), the
//! stats shorthand `[count()]`, a join (`join`, `selfJoin`, `selfJoinFilter`), `sample` and the
//! functions that read or write a table (`defineTable`, `remoteTable`). What the tree does not show
//! is not told: a saved query (`$"name"()`), a query parameter (`?name`), a function the catalog
//! lacks, a lookup file (`lookup`, `hashMatch`, `ioc:lookup`) and `callFunction`.
//!
//! # Time
//!
//! `now()` is the clock. [`rebase`](super::rebase) replaces each call with the instant, in milliseconds since the
//! epoch, which is what `now()` returns. `start()` and `end()` (the search's own span), a saved
//! query, a parameter and a function whose body the tree does not show may read the clock where the
//! text cannot show it, so they make a query time-relative and are [`NotRebasable::Unsupported`].
//!
//! # Source filter
//!
//! The repository and type tags the query starts with (`#repo=base_sensor #type=json`): the
//! leading terms of its first step, as long as each is a `#repo=` or `#type=` tag with a value that
//! is not all wildcard. A query that starts with a free-text term, a field or any other tag names no
//! source, and one that repeats a tag (`#repo=a #repo=b`, a conjunction no event satisfies) is `None`.

use jiff::Timestamp;
use opentide_cql::{SyntaxKind as K, SyntaxNode};

use super::classify::{Operators, combine};
use super::{NotRebasable, QueryShape, Rebase, SourceFilter};
use QueryShape::{Aggregating, RowWise, Unknown};

/// Each function of the CQL catalog (`data/catalogs/cql/functions.toml`), by its lower-case name
/// (CQL resolves them without regard to case), with its class. A test lists the catalog against
/// this table, so a function added to the catalog fails it until it is classified here.
///
/// A catalog function that aggregates is aggregating. Of the others, the ones that join, sample or
/// define a table are aggregating, the ones that read a file the query does not hold are not told,
/// and every other reads one event and writes one.
pub(super) const FUNCTIONS: Operators = Operators::new(&[
    ("accumulate", Aggregating),
    ("appendaggregation", Aggregating),
    ("array:append", RowWise),
    ("array:contains", RowWise),
    ("array:dedup", RowWise),
    ("array:drop", RowWise),
    ("array:eval", RowWise),
    ("array:exists", RowWise),
    ("array:filter", RowWise),
    ("array:intersection", Aggregating),
    ("array:length", RowWise),
    ("array:reduceall", Aggregating),
    ("array:reducecolumn", Aggregating),
    ("array:reducerow", RowWise),
    ("array:regex", RowWise),
    ("array:rename", RowWise),
    ("array:sort", RowWise),
    ("array:union", Aggregating),
    ("asn", RowWise),
    ("avg", Aggregating),
    ("base64decode", RowWise),
    ("base64encode", RowWise),
    ("beta:param", RowWise),
    ("beta:repeating", RowWise),
    ("bitfield:extractflags", RowWise),
    ("bitfield:extractflagsasarray", RowWise),
    ("bitfield:extractflagsasstring", RowWise),
    ("bucket", Aggregating),
    ("callfunction", Unknown),
    ("cidr", RowWise),
    ("coalesce", RowWise),
    ("collect", Aggregating),
    ("communityid", RowWise),
    ("concat", RowWise),
    ("concatarray", RowWise),
    ("copyevent", RowWise),
    ("correlate", Aggregating),
    ("count", Aggregating),
    ("counterasrate", Aggregating),
    ("createevents", Aggregating),
    ("crypto:md5", RowWise),
    ("crypto:sha1", RowWise),
    ("crypto:sha256", RowWise),
    ("default", RowWise),
    ("definetable", Aggregating),
    ("drop", RowWise),
    ("dropevent", RowWise),
    ("duration", RowWise),
    ("end", RowWise),
    ("eval", RowWise),
    ("eventfieldcount", RowWise),
    ("eventinternals", RowWise),
    ("eventsize", RowWise),
    ("explain:astable", Aggregating),
    ("fieldset", Aggregating),
    ("fieldstats", Aggregating),
    ("findtimestamp", RowWise),
    ("format", RowWise),
    ("formatduration", RowWise),
    ("formattime", RowWise),
    ("geography:distance", RowWise),
    ("geohash", RowWise),
    ("getfield", RowWise),
    ("groupby", Aggregating),
    ("hash", RowWise),
    ("hashmatch", Unknown),
    ("hashrewrite", RowWise),
    ("head", Aggregating),
    ("holtwinters", RowWise),
    ("if", RowWise),
    ("in", RowWise),
    ("ioc:lookup", Unknown),
    ("iplocation", RowWise),
    ("join", Aggregating),
    ("json:prettyprint", RowWise),
    ("kvparse", RowWise),
    ("length", RowWise),
    ("linreg", Aggregating),
    ("lookup", Unknown),
    ("lower", RowWise),
    ("lowercase", RowWise),
    ("match", RowWise),
    ("matchasarray", RowWise),
    ("math:abs", RowWise),
    ("math:arccos", RowWise),
    ("math:arcsin", RowWise),
    ("math:arctan", RowWise),
    ("math:arctan2", RowWise),
    ("math:ceil", RowWise),
    ("math:cos", RowWise),
    ("math:cosh", RowWise),
    ("math:deg2rad", RowWise),
    ("math:exp", RowWise),
    ("math:expm1", RowWise),
    ("math:floor", RowWise),
    ("math:log", RowWise),
    ("math:log10", RowWise),
    ("math:log1p", RowWise),
    ("math:log2", RowWise),
    ("math:mod", RowWise),
    ("math:pow", RowWise),
    ("math:rad2deg", RowWise),
    ("math:sin", RowWise),
    ("math:sinh", RowWise),
    ("math:spherical2cartesian", RowWise),
    ("math:sqrt", RowWise),
    ("math:tan", RowWise),
    ("math:tanh", RowWise),
    ("max", Aggregating),
    ("min", Aggregating),
    ("neighbor", Aggregating),
    ("now", RowWise),
    ("objectarray:eval", RowWise),
    ("objectarray:exists", RowWise),
    ("parsecef", RowWise),
    ("parsecsv", RowWise),
    ("parsefixedwidth", RowWise),
    ("parsehexstring", RowWise),
    ("parseint", RowWise),
    ("parsejson", RowWise),
    ("parseleef", RowWise),
    ("parsetimestamp", RowWise),
    ("parseuri", RowWise),
    ("parseurl", RowWise),
    ("parsexml", RowWise),
    ("partition", Aggregating),
    ("percentage", Aggregating),
    ("percentile", Aggregating),
    ("range", Aggregating),
    ("rdns", RowWise),
    ("readfile", Aggregating),
    ("readpersistedaggregation", Aggregating),
    ("regex", RowWise),
    ("remotetable", Aggregating),
    ("rename", RowWise),
    ("replace", RowWise),
    ("reversedns", RowWise),
    ("round", RowWise),
    ("sample", Aggregating),
    ("sankey", Aggregating),
    ("select", RowWise),
    ("selectfrommax", Aggregating),
    ("selectfrommin", Aggregating),
    ("selectlast", Aggregating),
    ("selfjoin", Aggregating),
    ("selfjoinfilter", Aggregating),
    ("series", Aggregating),
    ("session", Aggregating),
    ("setfield", RowWise),
    ("settimeinterval", Aggregating),
    ("shannonentropy", RowWise),
    ("slidingtimewindow", Aggregating),
    ("slidingwindow", Aggregating),
    ("sort", Aggregating),
    ("split", RowWise),
    ("splitstring", RowWise),
    ("start", RowWise),
    ("stats", Aggregating),
    ("stddev", Aggregating),
    ("stripansicodes", RowWise),
    ("subnet", RowWise),
    ("sum", Aggregating),
    ("table", Aggregating),
    ("tail", Aggregating),
    ("test", RowWise),
    ("text:contains", RowWise),
    ("text:editdistance", RowWise),
    ("text:editdistanceasarray", RowWise),
    ("text:endswith", RowWise),
    ("text:length", RowWise),
    ("text:positionof", RowWise),
    ("text:startswith", RowWise),
    ("text:substring", RowWise),
    ("text:trim", RowWise),
    ("time:dayofmonth", RowWise),
    ("time:dayofweek", RowWise),
    ("time:dayofweekname", RowWise),
    ("time:dayofyear", RowWise),
    ("time:hour", RowWise),
    ("time:millisecond", RowWise),
    ("time:minute", RowWise),
    ("time:month", RowWise),
    ("time:monthname", RowWise),
    ("time:second", RowWise),
    ("time:weekofyear", RowWise),
    ("time:year", RowWise),
    ("timechart", Aggregating),
    ("tokenhash", RowWise),
    ("top", Aggregating),
    ("transpose", Aggregating),
    ("unit:convert", RowWise),
    ("upper", RowWise),
    ("urldecode", RowWise),
    ("urlencode", RowWise),
    ("wildcard", RowWise),
    ("window", Aggregating),
    ("worldmap", Aggregating),
    ("writejson", RowWise),
    ("xml:prettyprint", RowWise),
]);

/// The functions that read the search's own time span, which a run's instant does not move.
const SPAN_FUNCTIONS: &[&str] = &["end", "start"];

/// The functions whose body the tree does not show: a stored function is called by name.
const HIDDEN_FUNCTIONS: &[&str] = &["callfunction"];

/// How `text` relates to the rows each run sees.
pub(super) fn classify(text: &str) -> QueryShape {
    let Some(root) = tree(text) else {
        return Unknown;
    };
    combine(root.descendants().filter_map(|node| part(&node)))
}

/// The tree of `text` when it parses clean and holds a query: the empty text and a text of
/// comments are no query, whatever their tree says.
fn tree(text: &str) -> Option<SyntaxNode> {
    let (root, parse) = opentide_cql::parser::parse(text);
    if !parse.errors.is_empty() {
        return None;
    }
    root.descendants()
        .any(|node| node.kind() == K::PIPELINE && node.children().next().is_some())
        .then_some(root)
}

/// The class of one node of the tree, `None` for the ones that say nothing of it.
fn part(node: &SyntaxNode) -> Option<QueryShape> {
    match node.kind() {
        K::PIPELINE => Some(RowWise),
        K::FUNCTION_CALL => Some(call_shape(node)),
        K::STATS_SHORTHAND => Some(Aggregating),
        K::SAVED_QUERY | K::QUERY_PARAMETER | K::LINK_CONSTRAINT => Some(Unknown),
        _ => None,
    }
}

/// The name of the function `call` calls.
fn function_name(call: &SyntaxNode) -> Option<String> {
    call.first_token().map(|t| t.text().to_owned())
}

/// The class of a call: the table's, [`Unknown`] for a function the catalog does not have.
fn call_shape(call: &SyntaxNode) -> QueryShape {
    let Some(name) = function_name(call) else {
        return Unknown;
    };
    match opentide_cql::catalog::Catalog::cached().function(&name) {
        Some(function) => FUNCTIONS.shape(&function.name.to_ascii_lowercase()),
        None => Unknown,
    }
}

/// The catalog's lower-case name of the function `call` calls; `None` for one it does not have.
fn catalog_name(call: &SyntaxNode) -> Option<String> {
    let name = function_name(call)?;
    opentide_cql::catalog::Catalog::cached()
        .function(&name)
        .map(|function| function.name.to_ascii_lowercase())
}

/// Whether the node is a call of the clock, `now`.
fn is_now(node: &SyntaxNode) -> bool {
    node.kind() == K::FUNCTION_CALL && catalog_name(node).as_deref() == Some("now")
}

/// Whether `node` stands for text or a clock the tree does not show: a saved query, a query
/// parameter, a function the catalog lacks or one that calls a stored one, or the search's own span.
fn is_opaque(node: &SyntaxNode) -> bool {
    match node.kind() {
        K::SAVED_QUERY | K::QUERY_PARAMETER => true,
        K::FUNCTION_CALL => match catalog_name(node) {
            None => true,
            Some(name) => {
                HIDDEN_FUNCTIONS.contains(&name.as_str()) || SPAN_FUNCTIONS.contains(&name.as_str())
            }
        },
        _ => false,
    }
}

/// Whether `text` reads the clock: a call of `now()`, or what may hide one. Text that does not
/// parse, and text with no query in it, might, so it is taken to.
pub(super) fn time_relative(text: &str) -> bool {
    let Some(root) = tree(text) else {
        return true;
    };
    root.descendants()
        .any(|node| is_now(&node) || is_opaque(&node))
}

/// `text` with every `now()` replaced by `now`, in milliseconds since the epoch.
///
/// Text that has no such call is returned as it is. [`NotRebasable::Malformed`] when the text does
/// not parse, has no query, or a `now` call has arguments; [`NotRebasable::Unsupported`] when the
/// query holds what the tree does not show (see [`is_opaque`]).
pub(super) fn rebase(text: &str, now: Timestamp) -> Result<Rebase, NotRebasable> {
    let root = tree(text).ok_or(NotRebasable::Malformed)?;
    if root.descendants().any(|node| is_opaque(&node)) {
        return Err(NotRebasable::Unsupported);
    }
    let calls: Vec<SyntaxNode> = root.descendants().filter(is_now).collect();
    if calls
        .iter()
        .any(|call| call.children().any(|part| part.kind() == K::ARGUMENT_LIST))
    {
        return Err(NotRebasable::Malformed);
    }
    let instant = now.as_millisecond().to_string();
    let mut out = String::with_capacity(text.len() + calls.len() * 8);
    let mut at = 0;
    for call in &calls {
        let range = call.text_range();
        let (start, end) = (usize::from(range.start()), usize::from(range.end()));
        out.push_str(text.get(at..start).ok_or(NotRebasable::Malformed)?);
        out.push_str(&instant);
        at = end;
    }
    out.push_str(text.get(at..).ok_or(NotRebasable::Malformed)?);
    Ok(Rebase::Rewritten {
        text: out,
        substitutions: calls.len(),
    })
}

/// The `#repo` and `#type` tags `text` starts with, and a query that counts their events.
pub(super) fn source_filter(text: &str) -> Option<SourceFilter> {
    let root = tree(text)?;
    let first = root.first_child()?.first_child()?;
    let terms: Vec<SyntaxNode> = match first.kind() {
        K::FIELD_FILTER => vec![first],
        K::AND_FILTER => first
            .children()
            .filter(|child| child.kind() != K::AND)
            .collect(),
        _ => return None,
    };
    let mut leading: Vec<SyntaxNode> = Vec::new();
    for term in terms {
        let Some(name) = source_tag(&term) else {
            break;
        };
        if leading
            .iter()
            .any(|seen| source_tag(seen).as_deref() == Some(&name))
        {
            return None;
        }
        leading.push(term);
    }
    if leading.is_empty() {
        return None;
    }
    let source = leading
        .iter()
        .map(|term| term.text().to_string())
        .collect::<Vec<_>>()
        .join(" ");
    Some(SourceFilter::new(
        [source.clone()],
        format!("{source} | count()"),
    ))
}

/// The tag (`#repo` or `#type`) `term` tests for equality with a value that is not all wildcard.
fn source_tag(term: &SyntaxNode) -> Option<String> {
    if term.kind() != K::FIELD_FILTER {
        return None;
    }
    let mut children = term.children();
    let field = children.next()?;
    let value = children.next()?;
    if field.kind() != K::TAG {
        return None;
    }
    let name = field.text().to_string();
    let equals = term
        .children_with_tokens()
        .filter_map(|element| element.into_token())
        .any(|token| token.kind() == K::EQ);
    let wildcard_only = value
        .text()
        .to_string()
        .trim_matches('"')
        .chars()
        .all(|c| c == '*');
    (equals && !wildcard_only && (name == "#repo" || name == "#type")).then_some(name)
}

#[cfg(test)]
mod tests {
    use super::*;

    const NOW: &str = "2026-12-04T01:00:00Z";
    const NOW_MS: &str = "1796346000000";

    fn at() -> Timestamp {
        NOW.parse().unwrap()
    }

    fn rewritten(text: &str) -> (String, usize) {
        match rebase(text, at()) {
            Ok(Rebase::Rewritten {
                text,
                substitutions,
            }) => (text, substitutions),
            other => panic!("`{text}`: {other:?}"),
        }
    }

    #[test]
    fn the_function_table_is_sorted_without_a_duplicate() {
        assert!(FUNCTIONS.is_sorted());
    }

    #[test]
    fn every_catalog_function_is_classified_and_the_table_lists_only_those() {
        let catalog = opentide_cql::catalog::Catalog::cached();
        assert_eq!(
            catalog.functions.len(),
            199,
            "the catalog has gained or lost functions"
        );
        for function in &catalog.functions {
            let name = function.name.to_ascii_lowercase();
            assert!(FUNCTIONS.lists(&name), "`{name}` has no class in FUNCTIONS");
            if function.aggregate {
                assert_ne!(
                    FUNCTIONS.shape(&name),
                    RowWise,
                    "`{name}` aggregates in the catalog"
                );
            }
        }
        for listed in FUNCTIONS.names() {
            assert!(
                catalog
                    .functions
                    .iter()
                    .any(|f| f.name.to_ascii_lowercase() == listed),
                "FUNCTIONS lists `{listed}`, which the catalog does not have"
            );
        }
        assert_eq!(FUNCTIONS.names().count(), catalog.functions.len());
    }

    #[test]
    fn the_functions_that_are_not_aggregates_but_not_per_row_have_their_class() {
        for name in [
            "join",
            "selfjoinfilter",
            "definetable",
            "remotetable",
            "sample",
            "settimeinterval",
        ] {
            assert_eq!(FUNCTIONS.shape(name), Aggregating, "{name}");
        }
        for name in ["lookup", "hashmatch", "ioc:lookup", "callfunction"] {
            assert_eq!(FUNCTIONS.shape(name), Unknown, "{name}");
        }
        for name in [
            "eval",
            "regex",
            "parsejson",
            "format",
            "now",
            "start",
            "end",
            "time:hour",
        ] {
            assert_eq!(FUNCTIONS.shape(name), RowWise, "{name}");
        }
    }

    #[test]
    fn filters_projections_and_assignments_are_row_wise() {
        for text in [
            "foo",
            "#repo=base_sensor #event_simpleName=ProcessRollup2",
            "a=1 or b!=2",
            "not a=1",
            "CommandLine=/mimikatz/i",
            "eval(a = b + 1)",
            "b := 2",
            "x =~ regex(\"a\")",
            "case { a=1 | b := 2; * }",
            "a=1 | rename(field=a, as=b) | lower(b)",
            "format(\"%s\", field=[a], as=c)",
            "a=1 | !regex(\"x\", field=y)",
            "a=1 |",
        ] {
            assert_eq!(classify(text), RowWise, "`{text}`");
        }
    }

    #[test]
    fn an_aggregation_a_join_or_a_truncation_is_not_row_wise() {
        for text in [
            "a=1 | groupBy([x])",
            "a=1 | count()",
            "a=1 | stats(count())",
            "a=1 | head(5)",
            "a=1 | tail(5)",
            "a=1 | sort(x)",
            "a=1 | top(x)",
            "a=1 | table([x])",
            "a=1 | [count()]",
            "a=1 | sample(0.1)",
            "a=1 | selfJoinFilter(field=x, where=[{a=1}, {b=2}])",
            "a=1 | join({#repo=x}, field=a)",
            "a=1 | bucket(span=1h)",
        ] {
            assert_eq!(classify(text), Aggregating, "`{text}`");
        }
    }

    #[test]
    fn the_class_does_not_depend_on_the_case_of_the_function() {
        assert_eq!(classify("a=1 | GROUPBY([x])"), Aggregating);
        assert_eq!(classify("a=1 | groupby([x])"), Aggregating);
        assert_eq!(classify("EVAL(a = 1)"), RowWise);
    }

    #[test]
    fn an_aggregation_anywhere_makes_the_query_aggregating() {
        // In a branch of a `case`, in an argument, after a row-wise step, before one.
        assert_eq!(classify("case { a=1 | count(); * }"), Aggregating);
        assert_eq!(classify("eval(a = count())"), Aggregating);
        assert_eq!(classify("count() | a=1"), Aggregating);
        assert_eq!(classify("a=1 | eval(b = 2) | groupBy([b])"), Aggregating);
        assert_eq!(
            classify("a=1 | join({b=2 | groupBy([c])}, field=a)"),
            Aggregating
        );
    }

    #[test]
    fn what_the_tree_does_not_show_is_not_told() {
        for text in [
            "$\"saved\"()",
            "a=1 | $\"saved\"(x=1)",
            "?p",
            "a=?param",
            "a=1 | unknownFunction()",
            "a=1 | lookup(\"f.csv\", field=x)",
            "a=1 | hashMatch(\"f.csv\", field=x)",
            "a=1 | callFunction(\"f\")",
            "a=1 | x <=> y",
        ] {
            assert_eq!(classify(text), Unknown, "`{text}`");
        }
        // An aggregation outweighs a part that is not told, as in every language.
        assert_eq!(classify("$\"saved\"() | count()"), Aggregating);
    }

    #[test]
    fn text_that_does_not_parse_or_holds_no_query_is_not_told_reads_the_clock_and_is_malformed() {
        for text in [
            "",
            "   ",
            "|",
            "a=1 | groupBy(",
            "a=1 | eval(a := now() - 1)",
            "case {",
        ] {
            assert_eq!(classify(text), Unknown, "`{text}`");
            assert!(time_relative(text), "`{text}`");
            assert_eq!(rebase(text, at()), Err(NotRebasable::Malformed), "`{text}`");
            assert_eq!(source_filter(text), None, "`{text}`");
        }
    }

    #[test]
    fn a_comment_only_text_is_no_query() {
        assert_eq!(classify("// nothing"), Unknown);
        assert_eq!(classify("/* nothing */"), Unknown);
        assert_eq!(rebase("// nothing", at()), Err(NotRebasable::Malformed));
    }

    #[test]
    fn now_reads_the_clock_and_a_name_that_only_looks_like_it_does_not() {
        assert!(time_relative("a=1 | eval(t = now())"));
        assert!(time_relative("t := now()"));
        assert!(time_relative("a=1 | eval(d = now() - 1000)"));
        assert!(time_relative("a=1 | eval(d = NOW())"));
        assert!(!time_relative("a=1 | eval(t = @timestamp)"));
        assert!(!time_relative("a=\"now()\""));
        assert!(!time_relative("a=/now()/"));
        assert!(!time_relative("a=1 | eval(now = 2)"));
        assert!(!time_relative("foo now"));
    }

    #[test]
    fn what_may_hide_a_clock_reads_it() {
        for text in [
            "$\"saved\"()",
            "a=?p",
            "unknownFunction()",
            "callFunction(\"f\")",
            "a=1 | eval(s = start())",
            "a=1 | eval(e = end())",
        ] {
            assert!(time_relative(text), "`{text}`");
        }
    }

    #[test]
    fn each_now_becomes_the_instant_in_milliseconds() {
        assert_eq!(
            rewritten("a=1 | eval(d = now() - 1000)"),
            (format!("a=1 | eval(d = {NOW_MS} - 1000)"), 1)
        );
        assert_eq!(
            rewritten("t := now() | u := now()"),
            (format!("t := {NOW_MS} | u := {NOW_MS}"), 2)
        );
        assert_eq!(
            rewritten("eval(age = now() - @timestamp)"),
            (format!("eval(age = {NOW_MS} - @timestamp)"), 1)
        );
        assert_eq!(
            rewritten("eval(d = NOW())"),
            (format!("eval(d = {NOW_MS})"), 1)
        );
    }

    #[test]
    fn multi_byte_text_around_a_now_is_kept_whole() {
        assert_eq!(
            rewritten("név=\"é€\" | eval(d = now()) | ü := \"日本\""),
            (
                format!("név=\"é€\" | eval(d = {NOW_MS}) | ü := \"日本\""),
                1
            )
        );
    }

    #[test]
    fn a_rewritten_query_parses_and_reads_no_clock() {
        for text in [
            "a=1 | eval(d = now() - 1000)",
            "eval(d = 2 * now())",
            "case { a=1 | x := now(); * }",
            "eval(d = @timestamp - now())",
        ] {
            let (out, n) = rewritten(text);
            assert_eq!(n, 1, "`{text}`");
            assert!(!time_relative(&out), "`{out}`");
            assert!(tree(&out).is_some(), "`{out}`");
        }
    }

    #[test]
    fn a_text_without_a_clock_is_its_own_rebase() {
        assert_eq!(
            rewritten("a=1 | groupBy([x])"),
            ("a=1 | groupBy([x])".to_owned(), 0)
        );
        assert_eq!(rewritten("a=\"now()\""), ("a=\"now()\"".to_owned(), 0));
    }

    #[test]
    fn a_now_with_an_argument_is_malformed() {
        assert_eq!(
            rebase("eval(d = now(1))", at()),
            Err(NotRebasable::Malformed)
        );
    }

    #[test]
    fn what_the_tree_hides_is_not_rebased() {
        for text in [
            "$\"saved\"() | eval(d = now())",
            "a=?p | eval(d = now())",
            "unknownFunction() | eval(d = now())",
            "a=1 | eval(s = start(), d = now())",
        ] {
            assert_eq!(
                rebase(text, at()),
                Err(NotRebasable::Unsupported),
                "`{text}`"
            );
        }
    }

    #[test]
    fn the_source_is_the_repository_and_type_tags_the_query_starts_with() {
        let filter =
            source_filter("#repo=base_sensor #event_simpleName=ProcessRollup2 | groupBy([x])")
                .unwrap();
        assert_eq!(filter.sources, ["#repo=base_sensor"]);
        assert_eq!(filter.count_query, "#repo=base_sensor | count()");
        let filter = source_filter("#type=json #repo=\"x\" a=1").unwrap();
        assert_eq!(filter.sources, ["#type=json #repo=\"x\""]);
        assert_eq!(filter.count_query, "#type=json #repo=\"x\" | count()");
        let filter = source_filter("#repo=a and #type=b").unwrap();
        assert_eq!(filter.sources, ["#repo=a #type=b"]);
        assert_eq!(source_filter("#repo=a").unwrap().sources, ["#repo=a"]);
        assert_eq!(source_filter("#repo=web*").unwrap().sources, ["#repo=web*"]);
    }

    #[test]
    fn a_query_that_does_not_start_with_a_source_tag_names_no_source() {
        for text in [
            "foo #repo=x",
            "a=1 #repo=x",
            "#event_simpleName=ProcessRollup2 #repo=x",
            "#repo=* | count()",
            "#repo=\"*\"",
            "#repo!=x",
            "#repo=a #repo=b",
            "#repo=a or #repo=b",
            "(#repo=a)",
            "groupBy([x])",
        ] {
            assert_eq!(source_filter(text), None, "`{text}`");
        }
    }

    #[test]
    fn a_tag_after_a_term_that_is_no_source_is_not_one() {
        let filter = source_filter("#repo=x foo #type=json").unwrap();
        assert_eq!(filter.sources, ["#repo=x"]);
    }
}

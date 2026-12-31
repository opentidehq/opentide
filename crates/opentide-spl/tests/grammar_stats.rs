//! The stats family and `tstats`: the verdict, the message and the place, each as Splunk 10.6.1
//! gives the verdict, and the nodes that the grammar's proof does not speak of.

#![expect(clippy::expect_used, reason = "a test: a query is small")]

use opentide_spl::analyze;
use opentide_spl::syntax::parse;

/// The errors of `query`: each code, its message, and the text it marks.
fn errors(query: &str) -> Vec<(String, String, String)> {
    analyze(query)
        .diagnostics
        .into_iter()
        .filter(|d| d.severity == opentide_core::Severity::Error)
        .map(|d| {
            let at = |c: u32| usize::try_from(c).expect("a small query");
            let marked = query
                .get(at(d.range.start.character)..at(d.range.end.character))
                .expect("a range of the query");
            (d.code.clone(), d.message.clone(), marked.to_owned())
        })
        .collect()
}

fn assert_clean(queries: &[&str]) {
    for query in queries {
        assert_eq!(errors(query), [], "{query}");
    }
}

/// One error each: its code, a part of its message, and what it marks.
fn assert_refused(cases: &[(&str, &str, &str, &str)]) {
    for (query, code, message, marked) in cases {
        let found = errors(query);
        let first = found.first();
        assert!(
            first.is_some_and(|(c, m, at)| c == code && m.contains(message) && at == marked),
            "{query}: {found:#?}"
        );
    }
}

const PARSE: &str = "spl_parse_error";
const ARGUMENTS: &str = "spl_command_arguments";

/// The kinds of the nodes of `query`, which parses clean.
fn nodes(query: &str) -> Vec<String> {
    let (root, parsed) = parse(query);
    assert!(parsed.errors.is_empty(), "{query}: {:?}", parsed.errors);
    root.descendants()
        .map(|n| format!("{:?}", n.kind()))
        .collect()
}

fn count(query: &str, kind: &str) -> usize {
    nodes(query).iter().filter(|n| *n == kind).count()
}

#[test]
fn a_reset_takes_a_condition_of_eval_to_the_next_blank() {
    assert_clean(&[
        "index=a | streamstats count reset_after=true()",
        "index=a | streamstats count reset_before=false() by x",
        "index=a | streamstats count reset_after=a>1",
        "index=a | streamstats count reset_after=a*2>1 by x",
        "index=a | streamstats count reset_after=a-b>1",
        "index=a | streamstats count reset_after=a%2=0 by x-y",
        "index=a | streamstats count reset_after=a.b=\"x\"",
        "index=a | streamstats count reset_after=(a.b=\"x\")",
        "index=a | streamstats count reset_after=(\"x\".y=\"xy\")",
        "index=a | streamstats count reset_after=(a=1)AND(b=1) by c-d",
        "index=a | streamstats count reset_after=(NOT (a=1))",
        "index=a | streamstats reset_after=match(c, \"x\") count",
        "index=a | streamstats count reset_after=\"a=1\" by src",
        "index=a | streamstats count by src reset_after=\"(\"action==\\\"success\\\"\")\"",
        "index=a | streamstats count RESET_AFTER=(a==1)",
        "index=a | streamstats count reset_after=a!=1 window=5 by a-b",
    ]);
    // What follows the condition is lexed as before.
    assert_eq!(
        count(
            "index=a | streamstats count reset_after=a=1 by x-y",
            "BIN_EXPR"
        ),
        1
    );
    assert_eq!(
        count("index=a | streamstats count reset_after=a-b>1", "BIN_EXPR"),
        2
    );
}

#[test]
fn a_pipe_ends_the_condition_of_a_reset() {
    assert_clean(&[
        "index=a | streamstats count reset_after=\"a=1\"|search host=web-01",
        "index=a | streamstats count by src reset_after=\"(\"action==\\\"success\\\"\")\"|search host=web-01",
        "index=a | streamstats count reset_after=(a=1)|search src_ip=10.0.0.0/8",
        "index=a | streamstats count reset_after=(a=1)|where a=1 |search process=*.exe",
        "index=a | streamstats count reset_after=a=1|search src_ip=10.0.0.0/8",
    ]);
    // A `stats` takes no subsearch as its argument, so the `[` is refused; the search after the
    // next pipe still reads as a search.
    let found = errors(
        "index=a | streamstats count reset_after=(a=1)[search b=1]|search src_ip=10.0.0.0/8",
    );
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].2, "[");
}

#[test]
fn a_comma_ends_the_condition_of_a_reset() {
    assert_clean(&[
        "index=a | streamstats reset_after=(a=1),dc(a-b)",
        "index=a | streamstats reset_after=a=1,count,dc(a-b)",
        "index=a | streamstats reset_before=\"a=1\",count by x-y",
    ]);
}

#[test]
fn a_reset_that_a_blank_cuts_or_that_is_no_condition_is_refused() {
    let form = "write the condition of `reset_after` in parentheses";
    assert_refused(&[
        (
            "| streamstats count reset_after=(a=1) AND b=1",
            ARGUMENTS,
            form,
            "reset_after=(a=1) AND b=1",
        ),
        (
            "| streamstats count reset_after=a=0 AND b=1",
            ARGUMENTS,
            form,
            "reset_after=a=0 AND b=1",
        ),
        (
            "| streamstats count reset_after = (a=1)",
            ARGUMENTS,
            form,
            "reset_after = (a=1)",
        ),
        (
            "| streamstats count reset_after=a",
            ARGUMENTS,
            "`reset_after` needs a condition, and `a` is none",
            "reset_after=a",
        ),
        (
            "| streamstats count reset_after=(1)",
            "spl_type_mismatch",
            "a reset needs a condition",
            "(1)",
        ),
        (
            "| streamstats count reset_after=NOT(a=1) by x",
            "spl_unknown_function",
            "put a space after `NOT`",
            "NOT",
        ),
        (
            "| streamstats count reset_after=",
            PARSE,
            "expected a condition",
            "",
        ),
    ]);
}

#[test]
fn an_option_is_one_of_the_command_and_written_once() {
    assert_clean(&[
        "| stats partitions=2 count allnum=t",
        "| chart limit=5 count span=1 over x span=2",
        "| geostats latfield=a longfield=b count",
        "| tstats summariesonly=t chunk_size=10 count",
        "| mstats chunk_size=10 avg(x) where index=a span=1h",
    ]);
    assert_refused(&[
        (
            "| stats count span=1h",
            ARGUMENTS,
            "`stats` takes no option `span`",
            "span=1h",
        ),
        (
            "| stats count, allnum=t allnum=f",
            ARGUMENTS,
            "write the option `allnum` once",
            "allnum=f",
        ),
        (
            "| timechart limit=1 count by x where count in top5 limit=3",
            ARGUMENTS,
            "write the option `limit` once",
            "limit=3",
        ),
        (
            "| geostats foo=1 count",
            ARGUMENTS,
            "`geostats` takes no option `foo`",
            "foo=1",
        ),
        (
            "| tstats x=1 count",
            ARGUMENTS,
            "`tstats` takes no option `x`",
            "x=1",
        ),
        (
            "| mstats foo=1 avg(x)",
            ARGUMENTS,
            "`mstats` takes no option `foo`",
            "foo=1",
        ),
    ]);
}

#[test]
fn mstats_has_aggregates_of_its_own() {
    assert_clean(&[
        "| mstats avg(x) max(y) as m where index=a",
        "| mstats count p95(x) rate_sum(y) where index=a",
    ]);
    assert_refused(&[
        (
            "| mstats foo(a) where index=b",
            ARGUMENTS,
            "`mstats` cannot compute `foo`",
            "foo(a)",
        ),
        (
            "| mstats dc(a) where index=b",
            ARGUMENTS,
            "`mstats` cannot compute `dc`",
            "dc(a)",
        ),
    ]);
}

#[test]
fn a_charts_where_picks_series_by_an_aggregate() {
    assert_clean(&[
        "| timechart span=1h count by host where count in top5",
        "| timechart count by host where sum notin bottom3 useother=f",
        "| chart sum(x) by a b where sum < 10",
        "| chart count over a by b where useother=f count > 5",
        "| timechart count by a where limit=5",
        "| chart count by a where limit=5 useother=f | sort a",
    ]);
    assert_refused(&[
        (
            "| timechart count by a where count >= 5",
            PARSE,
            "unexpected '>='",
            ">=",
        ),
        (
            "| timechart count where count in top5",
            ARGUMENTS,
            "has no `by` before it",
            "where count in top5",
        ),
        (
            "| timechart count by a where count in x",
            ARGUMENTS,
            "write `top<n>` or `bottom<n>`",
            "x",
        ),
        (
            "| timechart count by a where count",
            PARSE,
            "expected `in`, `notin`, `<` or `>`",
            "",
        ),
        (
            "| chart count by a where",
            PARSE,
            "expected an aggregate after `where`",
            "",
        ),
    ]);
    assert_eq!(count("| chart count by a where limit=5", "CHART_WHERE"), 1);
}

#[test]
fn by_a_is_a_clause_to_stats_and_no_aggregate() {
    assert_clean(&[
        "| stats by host",
        "| stats by host, user",
        "| eventstats by a",
    ]);
    assert_eq!(count("| stats by host", "BY_CLAUSE"), 1);
    assert_eq!(count("| stats by host", "AGGREGATE_ITEM"), 0);
    assert_refused(&[(
        "| chart by host",
        ARGUMENTS,
        "`chart` needs an aggregate before `by`",
        "by",
    )]);
}

#[test]
fn geostats_splits_by_one_field_unless_it_draws_no_pie() {
    assert_clean(&[
        "| geostats count by a",
        "| geostats count by a b translatetoxy=f",
        "| geostats translatetoxy=false count by a, b",
    ]);
    assert_refused(&[
        (
            "| geostats count by a b",
            ARGUMENTS,
            "`geostats` groups by one field",
            "b",
        ),
        (
            "| geostats count by a b translatetoxy=t",
            ARGUMENTS,
            "`geostats` groups by one field",
            "b",
        ),
    ]);
}

#[test]
fn a_span_of_tstats_cuts_time() {
    assert_clean(&[
        "| tstats count where index=a by _time span=1h",
        "| tstats count where index=a by span=1h _time, host",
        "| tstats count by PREFIX(c)span=1h",
    ]);
    assert_refused(&[(
        "| tstats count where index=a by host span=1h",
        ARGUMENTS,
        "`span` cuts `_time` into buckets",
        "span=1h",
    )]);
}

#[test]
fn what_is_no_aggregate_is_a_syntax_error_where_it_stands() {
    assert_refused(&[
        ("| stats limit=5", PARSE, "expected an aggregate", ""),
        ("| geostats", PARSE, "expected an aggregate", ""),
        (
            "| stats count as ,a",
            PARSE,
            "expected a name after `as`",
            ",",
        ),
        ("| stats dc(a,)", PARSE, "expected an argument", ")"),
        ("| stats dc(a b)", PARSE, "missing `)`", "b"),
        ("| stats count by", PARSE, "expected a field after `by`", ""),
        (
            "| chart count over by",
            PARSE,
            "expected a field after `over`",
            "by",
        ),
        (
            "| tstats count,",
            PARSE,
            "expected an aggregate after the comma",
            "",
        ),
        ("| tstats count,, sum(a)", PARSE, "unexpected ','", ","),
        ("| tstats by host", PARSE, "expected an aggregate", "by"),
        ("| tstats count from", PARSE, "expected a data model", ""),
        (
            "| tstats count from datamodel A",
            PARSE,
            "expected `=`",
            "A",
        ),
        ("| tstats count where", PARSE, "expected a search term", ""),
        ("| tstats prestats count", PARSE, "expected `=`", "count"),
    ]);
}

#[test]
fn the_nodes_of_a_stats_command() {
    // A parenthesis glued to an alias is part of its name; one after a blank is not.
    assert_eq!(
        count("| stats values(a) as b(c, d) by e", "FUNCTION_CALL"),
        2
    );
    assert_eq!(count("| stats count(eval(a=1)) as b", "FUNCTION_CALL"), 2);
    assert_eq!(count("| stats values(PREFIX(c=))", "PREFIX_CLAUSE"), 1);
    assert_eq!(
        count("| tstats count by PREFIX(c=), prefix(d=)", "PREFIX_CLAUSE"),
        2
    );
    assert_eq!(count("| stats count by prefix", "PREFIX_CLAUSE"), 0);
    assert_eq!(
        count("| tstats summariesonly=t prestats=t count", "TSTATS_OPTION"),
        2
    );
    assert_eq!(count("| tstats SUMMARIESONLY=t count", "TSTATS_OPTION"), 1);
    // Upper case alone, with no `=`, is a field.
    assert_eq!(count("| tstats count by Prestats", "TSTATS_OPTION"), 0);
    assert_eq!(count("| chart count over a by b", "OVER_CLAUSE"), 1);
    assert_eq!(
        count("| chart count by a, where count in top5", "CHART_WHERE"),
        1
    );
    assert_eq!(count("| stats count by where", "CHART_WHERE"), 0);
    assert_eq!(count("| stats count by a `m` [search b]", "SUBSEARCH"), 1);
}

/// A parenthesis glued to a field of `by` or `over` is part of its name, as Splunk reads it: the
/// field an earlier `stats` made.
#[test]
fn a_field_of_by_keeps_the_parentheses_glued_to_it() {
    assert_clean(&[
        "| stats sum(b) | stats count by sum(b)",
        "| stats count by a sum(b), c",
        "| chart count over sum(b) by count(c)",
        "| stats by sum(b)",
    ]);
    assert_eq!(count("| stats count by a sum(b)", "FUNCTION_CALL"), 1);
    // Such a field is one the command groups by.
    assert_refused(&[
        (
            "| stats sum(a) by sum(a)",
            ARGUMENTS,
            "has the name of the field",
            "sum(a)",
        ),
        (
            "| stats count by sum(a) sum(a)",
            ARGUMENTS,
            "sum(a)",
            "sum(a)",
        ),
    ]);
    assert_refused(&[
        ("| stats count by sum (b)", PARSE, "unexpected '('", "("),
        ("| stats count by prefix(c)", PARSE, "unexpected '('", "("),
        ("| stats count by sum(b", PARSE, "is never closed", "("),
    ]);
}

#[test]
fn what_runs_into_the_next_word_is_refused() {
    assert_refused(&[
        (
            r#"index=a | stats count by"host""#,
            ARGUMENTS,
            "leave a blank after `by`",
            "by",
        ),
        (
            r#"index=a | stats count as"x""#,
            ARGUMENTS,
            "leave a blank after `as`",
            "as",
        ),
        (
            "index=a | stats count by PREFIX(",
            ARGUMENTS,
            "close `PREFIX(`",
            "PREFIX(",
        ),
        (
            "index=a | streamstats reset_before=(a=1)count(a)",
            ARGUMENTS,
            "leave a blank after the condition",
            "reset_before=(a=1)",
        ),
        (
            "index=a | chart count by a where limit=5a",
            ARGUMENTS,
            "`limit` must be a whole number",
            "limit=5a",
        ),
        (
            "index=a | timechart limit=top count by a",
            ARGUMENTS,
            "`limit` must be a whole number",
            "limit=top",
        ),
    ]);
    assert_clean(&[
        r#"index=a | stats count by "host""#,
        "index=a | stats count by PREFIX(a) host",
        "| tstats count by PREFIX(",
        "index=a | streamstats reset_before=(a=1),count(a)",
        r#"index=a | chart limit="top5" count by a"#,
        "index=a | chart count by a where limit=+5",
        // A term of a `tstats`' `where`, no condition of a reset.
        "| tstats count where index=a reset_after=a*",
    ]);
}

#[test]
fn mstats_takes_the_options_of_its_chart_mode() {
    assert_clean(&[
        "| mstats chart=true chart.limit=5 avg(cpu) WHERE index=m BY host span=1m",
        "| mstats avg(cpu) WHERE index=m BY host span=1m every=5m",
        "| mstats chart=t CHART.LIMIT=top5 chart.useother=f avg(cpu) WHERE index=m span=1m",
    ]);
    assert_refused(&[
        (
            "| mstats chart=abc avg(cpu) WHERE index=m",
            ARGUMENTS,
            "`chart` must be true or false",
            "chart=abc",
        ),
        (
            "| mstats chart=t chart.foo=1 avg(cpu) WHERE index=m span=1m",
            ARGUMENTS,
            "takes no option `chart.foo`",
            "chart.foo=1",
        ),
    ]);
}

#[test]
fn a_reset_is_cut_at_a_blank_outside_parentheses() {
    assert_clean(&[
        "index=a | streamstats count reset_after=case(a=1, b)=1",
        "index=a | streamstats count reset_after=a=(b + 1)",
        "index=a | streamstats count reset_after=len( a )>5",
        "index=a | streamstats count reset_before=(a=1) by x",
    ]);
    assert_refused(&[
        (
            "index=a | streamstats count reset_after=a=0 AND b=1",
            ARGUMENTS,
            "in parentheses",
            "reset_after=a=0 AND b=1",
        ),
        (
            "index=a | streamstats count reset_after=len (a)>5",
            ARGUMENTS,
            "in parentheses",
            "reset_after=len (a)>5",
        ),
        (
            "index=a | streamstats count reset_after=isnull (a)",
            ARGUMENTS,
            "in parentheses",
            "reset_after=isnull (a)",
        ),
        (
            "index=a | streamstats count reset_after=a=\"x y\"",
            ARGUMENTS,
            "quote the whole condition",
            "reset_after=a=\"x y\"",
        ),
    ]);
}

#[test]
fn a_charts_where_is_read_only_with_one_aggregate_and_a_series() {
    assert_clean(&[
        "| timechart count sum(a) by a where sum(a) > 5",
        "| chart avg(a) max(a) by b where avg in 5",
        "| timechart count count by a where foo > 5",
        "| timechart count(*) by a where foo > 1",
        "| timechart values(*) by a where foo > 5",
        "| timechart sparkline by a where foo > 5",
        "| timechart `m` count by a where foo > 5",
        "| timechart count `m` where sum > 5",
        "| chart count by a where foo > 5",
        "| chart sum(x) by a where sum in x",
        "| timechart count by a where count > \" 5\"",
        "| timechart count by a where count > \"5 \"",
    ]);
    assert_refused(&[
        (
            "| chart count over a by b where foo > 1",
            ARGUMENTS,
            "takes an aggregate",
            "foo",
        ),
        (
            "| chart count by a b where sum in x",
            ARGUMENTS,
            "write `top<n>`",
            "x",
        ),
        (
            "| timechart sum(eval(x*2)) by a where foo > 5",
            ARGUMENTS,
            "takes an aggregate",
            "foo",
        ),
        (
            "| chart count sum(a) over a where sum > 5",
            ARGUMENTS,
            "has no `by` before it",
            "where sum > 5",
        ),
    ]);
}

#[test]
fn a_count_may_have_blanks_and_a_plus_before_it() {
    assert_clean(&[
        "index=a | chart limit=\"top 5\" count by a",
        "index=a | chart limit=\" 5\" count by a",
        "index=a | chart limit=\"top  +5\" count by a",
        "index=a | stats limit=\" +5\" count by a",
        "| tstats use_summary_index_values=t count",
    ]);
    assert_refused(&[
        (
            "index=a | chart limit=\"5 \" count by a",
            ARGUMENTS,
            "`limit` must be a whole number",
            "limit=\"5 \"",
        ),
        (
            "index=a | chart limit=\" top5\" count by a",
            ARGUMENTS,
            "`limit` must be a whole number",
            "limit=\" top5\"",
        ),
        (
            "index=a | stats limit=\"5 \" count by a",
            ARGUMENTS,
            "`limit` must be a whole number",
            "limit=\"5 \"",
        ),
        (
            "| tstats use_summary_index_values=abc count",
            ARGUMENTS,
            "must be true or false",
            "use_summary_index_values=abc",
        ),
    ]);
}

#[test]
fn a_wildcard_between_quotes_is_several_aggregates_too() {
    assert_clean(&[
        "index=a | timechart sum(\"a*\") by b where foo > 5",
        "index=a | timechart sum(\"*\") by b where sum(a) > 5",
        "index=a | chart sum(\"a*\") by b c where foo > 5",
    ]);
    assert_refused(&[(
        "index=a | timechart sum(\"a\") by b where foo > 5",
        ARGUMENTS,
        "takes an aggregate",
        "foo",
    )]);
}

#[test]
fn a_chart_where_keeps_what_it_ranks_by_and_what_it_compares_with() {
    let tokens = |query: &str| -> Vec<(String, String)> {
        let (root, parsed) = parse(query);
        assert!(parsed.errors.is_empty(), "{query}: {:?}", parsed.errors);
        root.descendants_with_tokens()
            .filter_map(|e| e.into_token())
            .map(|t| (format!("{:?}", t.kind()), t.text().to_owned()))
            .collect()
    };
    for (word, kind) in [("in", "IN_LOWER_KW"), ("notin", "NOTIN_KW")] {
        let query = format!("index=a | timechart count by b where sum {word} top5");
        assert!(
            tokens(&query).contains(&(kind.to_owned(), word.to_owned())),
            "{query}"
        );
    }
    for (value, kind) in [
        ("5", "NUMBER"),
        ("\"5\"", "STR"),
        ("1e5", "SEARCH_WORD"),
        ("-5", "SEARCH_WORD"),
    ] {
        let query = format!("index=a | timechart count by b where sum < {value}");
        let (root, _) = parse(&query);
        let last = root
            .descendants()
            .filter(|n| n.text() == value)
            .map(|n| format!("{:?}", n.kind()))
            .last();
        assert_eq!(last.as_deref(), Some(kind), "{query}");
    }
}

/// Each token of `query`, which parses clean, but for the blanks: its kind and text.
fn tokens(query: &str) -> Vec<(String, String)> {
    let (root, parsed) = parse(query);
    assert!(parsed.errors.is_empty(), "{query}: {:?}", parsed.errors);
    root.descendants_with_tokens()
        .filter_map(|e| e.into_token())
        .map(|t| (format!("{:?}", t.kind()), t.text().to_owned()))
        .filter(|(kind, _)| kind != "WHITESPACE")
        .collect()
}

#[test]
fn a_quoted_value_ends_before_a_comma_in_the_stats_family() {
    assert_clean(&[
        "index=a | timechart limit=\"5\",count by a",
        "index=a | chart sep=\":\",avg(a) as x,sum(b) by c",
        "index=a | streamstats current=f,window=\"5\",sum(a)",
        "index=a | stats allnum=f,sum(\"a b\")",
        "index=a | stats delim=\",\",values(a)",
        "index=a | stats delim=\"a,b\",values(a)",
        "index=a | timechart count by a usenull=\"f\",useother=\"f\"",
        "index=a | timechart limit=\"5\",,count by a",
        // A comma that comes before any quote ends a value too.
        "index=a | streamstats current=f,window=\"5\" sum(a)",
        // A value that starts with no quote is one value with what is glued to it.
        "index=a | chart sep=a\"b c\"d count by a",
    ]);
    for (query, value) in [
        ("index=a | timechart limit=\"5\",count by a", "\"5\""),
        ("index=a | stats delim=\"a,b\",values(a)", "\"a,b\""),
        // A backslash takes the quote after it, as in any string.
        ("index=a | stats delim=\"a\\\",b\",values(a)", "\"a\\\",b\""),
    ] {
        let found = tokens(query);
        let at = found
            .iter()
            .position(|(kind, text)| kind == "STRING_TOKEN" && text == value);
        let next = at.and_then(|at| found.get(at + 1..at + 3));
        assert!(
            next.is_some_and(|n| n[0].1 == "," && n[1].0 == "IDENT"),
            "{query}: {found:?}"
        );
    }
    let found = tokens("index=a | stats allnum=f,sum(\"a b\")");
    let texts: Vec<&str> = found.iter().map(|(_, text)| text.as_str()).collect();
    assert_eq!(
        texts[texts.len() - 8..],
        ["allnum", "=", "f", ",", "sum", "(", "\"a b\"", ")"]
    );
    let query = "index=a | timechart count by a usenull=\"f\",useother=\"f\"";
    assert_eq!(count(query, "COMMAND_OPTION"), 2);
    let query = "index=a | streamstats current=f,window=\"5\",sum(a)";
    assert_eq!(count(query, "COMMAND_OPTION"), 2);
    assert_eq!(count(query, "AGGREGATE_ITEM"), 1);
}

#[test]
fn a_quoted_value_that_no_comma_follows_at_once_stays_one_value() {
    assert_refused(&[(
        "index=a | timechart limit=\"5\"count by a",
        ARGUMENTS,
        "needs an aggregate before `by`",
        "by",
    )]);
    for (query, value) in [
        ("index=a | timechart limit=\"5\"count by a", "\"5\"count"),
        // Another command than the stats family's.
        ("index=a | top limit=\"5\",a", "\"5\",a"),
        // A quote before the first comma.
        ("index=a | chart sep=a\"b\",c count", "a\"b\",c"),
    ] {
        let (root, _) = parse(query);
        assert!(
            root.descendants_with_tokens()
                .filter_map(|e| e.into_token())
                .any(|t| t.text() == value),
            "{query}: {root:#?}"
        );
    }
}

/// Splunk takes it as an empty delimiter and joins the values with nothing, and its author means a
/// comma, which is `delim=","`.
#[test]
fn a_bare_comma_is_no_delimiter() {
    assert_refused(&[(
        "index=a | stats delim=, values(a)",
        PARSE,
        "missing the value of the option",
        ",",
    )]);
}

#[test]
fn groupby_is_by_in_tstats_and_mstats() {
    let queries = [
        "| tstats count groupby host",
        "| tstats count GROUPBY host",
        "| tstats count GroupBy host",
        "| tstats prestats=t count groupby host",
        "| tstats count as c groupby host",
        "| tstats count from x groupby host",
        "| tstats count groupby _time span=1h",
        "| tstats count where index=a groupby host, x",
        "| tstats count where index=a groupby PREFIX(dst=)",
        "| mstats avg(x) groupby b",
        "| mstats avg(x) where index=m groupby b",
    ];
    assert_clean(&queries);
    for query in queries {
        assert_eq!(count(query, "BY_CLAUSE"), 1, "{query}");
        assert!(
            tokens(query)
                .iter()
                .any(|(kind, text)| kind == "BY_KW" && text.eq_ignore_ascii_case("groupby")),
            "{query}"
        );
    }
    // The `where` ends at it.
    let (root, _) = parse("| tstats count where index=a groupby host");
    let search: Vec<String> = root
        .descendants()
        .filter(|n| format!("{:?}", n.kind()) == "SEARCH_EXPRESSION")
        .map(|n| n.text().to_string().trim_end().to_owned())
        .collect();
    assert_eq!(search, ["index=a"]);
    assert_clean(&[
        // After `by` it is a field, and before an operator a term of the `where`.
        "| tstats count by host groupby x",
        "| tstats count where groupby=1 by host",
    ]);
}

#[test]
fn groupby_is_refused_where_splunk_refuses_it() {
    assert_refused(&[
        (
            "| tstats count groupby",
            PARSE,
            "expected a field after `by`",
            "",
        ),
        (
            "| tstats groupby host",
            PARSE,
            "expected an aggregate",
            "groupby",
        ),
        (
            "| tstats count groupby host span=1h",
            ARGUMENTS,
            "`_time`",
            "span=1h",
        ),
        ("| tstats count groupby(host)", PARSE, "unexpected '('", "("),
        (
            "| tstats count groupby host where index=a",
            ARGUMENTS,
            "index",
            "index=a",
        ),
        (
            "| tstats count as groupby host",
            ARGUMENTS,
            "has no name after `as`",
            "groupby",
        ),
        (
            "| tstats count, groupby=x",
            ARGUMENTS,
            "groupby",
            "groupby=x",
        ),
    ]);
    for command in [
        "stats",
        "eventstats",
        "streamstats",
        "sistats",
        "chart",
        "timechart",
    ] {
        let query = format!("index=a | {command} count groupby a");
        assert_refused(&[(query.as_str(), ARGUMENTS, "`groupby` is none", "groupby")]);
    }
}

#[test]
fn a_chart_where_compares_with_a_word_where_splunk_does_not_read_it() {
    assert_clean(&[
        "index=a | timechart count sum(a) by b where sum > x",
        "index=a | timechart count sum(a) by b where sum > a.b",
        "index=a | timechart count sum(a) by b where sum < x limit=3",
        "index=a | chart count sum(a) over c by b where sum > x",
    ]);
    let query = "index=a | timechart count sum(a) by b where sum > x";
    let (root, _) = parse(query);
    let last = root
        .descendants()
        .filter(|n| n.text() == "x")
        .map(|n| format!("{:?}", n.kind()))
        .last();
    assert_eq!(last.as_deref(), Some("IDENTIFIER"), "{query}");
}

#[test]
fn a_chart_where_with_one_aggregate_still_wants_a_number() {
    let form = |word: &str| format!("`where` compares with a number, not `{word}`");
    for word in ["x", "a.b", "inf", "nan"] {
        let query = format!("index=a | timechart count by b where sum > {word}");
        assert_refused(&[(query.as_str(), ARGUMENTS, &form(word), word)]);
    }
    for tail in [
        "where sum",
        "where",
        "where sum > (x)",
        "where sum > sum(a)",
        "where sum > AND",
    ] {
        let query = format!("index=a | timechart count sum(a) by b {tail}");
        let found = errors(&query);
        assert!(
            found.first().is_some_and(|(code, _, _)| code == PARSE),
            "{query}: {found:#?}"
        );
    }
    // `sum = x` is read as an option, which the command does not have.
    assert_refused(&[(
        "index=a | timechart count sum(a) by b where sum = x",
        ARGUMENTS,
        "takes no option `sum`",
        "sum = x",
    )]);
}

#[test]
fn an_option_after_a_comma_among_the_fields_of_by_is_an_option() {
    let queries = [
        ("| tstats count by _time, span=1h", 1),
        ("| tstats count by _time, span=1h, host", 1),
        ("| tstats count by host, prestats=t", 1),
        ("| mstats avg(x) where index=m by b, span=1h", 1),
        ("index=a | stats count by a, limit=5", 1),
        ("index=a | stats count by a, , limit=5", 1),
        ("index=a | stats count by a, allnum=f, b", 1),
        ("index=a | streamstats count by a, window=2, b", 1),
        ("index=a | geostats count by a, globallimit=5", 1),
        ("index=a | chart count by a, limit=5", 1),
        ("index=a | timechart count by a usenull=f, useother=f", 2),
    ];
    for (query, options) in queries {
        assert_clean(&[query]);
        assert_eq!(count(query, "COMMAND_OPTION"), options, "{query}");
    }
    assert_clean(&["index=a | streamstats count by a, reset_after=(a=1)"]);
    assert_refused(&[
        (
            "index=a | stats count by a, foo=5",
            ARGUMENTS,
            "takes no option `foo`",
            "foo=5",
        ),
        (
            "| tstats count by host, span=1h",
            ARGUMENTS,
            "`_time`",
            "span=1h",
        ),
        (
            "index=a | stats count by a, by=5",
            PARSE,
            "unexpected '='",
            "=",
        ),
    ]);
}

use super::*;

const NOW: &str = "2026-12-04T01:00:00Z";
const LATER: &str = "2026-12-05T07:30:15Z";

fn at(text: &str) -> Timestamp {
    text.parse().unwrap()
}

fn shape(text: &str) -> QueryShape {
    classify(text)
}

/// The rewritten text; a test that wants the count calls [`rebase`].
fn text_of(rebase: Rebase) -> String {
    match rebase {
        Rebase::Rewritten { text, .. } => text,
        Rebase::JobParameter => panic!("KQL has no job parameter"),
    }
}

fn rebased(text: &str) -> String {
    text_of(rebase(text, at(NOW)).unwrap())
}

/// One query per operator of the catalog, and the class it has: written here, not read from
/// [`OPERATORS`], so that the table and the tree must agree.
const SAMPLES: &[(&str, &str, QueryShape)] = &[
    ("as", "T | as Named", RowWise),
    ("consume", "T | consume", Aggregating),
    ("count", "T | count", Aggregating),
    ("datatable", "datatable(a: long) [1, 2]", Aggregating),
    ("distinct", "T | distinct a", Aggregating),
    ("evaluate", "T | evaluate bag_unpack(a)", Aggregating),
    ("extend", "T | extend b = a + 1", RowWise),
    (
        "externaldata",
        "externaldata (a: string) [@\"https://example.com/a.csv\"]",
        Aggregating,
    ),
    ("facet", "T | facet by a with (take 5)", Aggregating),
    ("filter", "T | filter a == 1", RowWise),
    ("find", "T | find in (U) where a == 1", Aggregating),
    ("fork", "T | fork (take 5) (count)", Aggregating),
    ("getschema", "T | getschema", Aggregating),
    (
        "graph-mark-components",
        "T | make-graph a --> b | graph-mark-components",
        Aggregating,
    ),
    (
        "graph-match",
        "T | make-graph a --> b | graph-match (x)-[e]->(y) project x.a",
        Aggregating,
    ),
    (
        "graph-shortest-paths",
        "T | make-graph a --> b | graph-shortest-paths (x)-[e*1..5]->(y) project x.a",
        Aggregating,
    ),
    (
        "graph-to-table",
        "T | make-graph a --> b | graph-to-table nodes as N",
        Aggregating,
    ),
    ("invoke", "T | invoke f()", Aggregating),
    ("join", "T | join (U) on a", Aggregating),
    ("limit", "T | limit 10", Aggregating),
    ("lookup", "T | lookup U on a", Aggregating),
    ("make-graph", "T | make-graph a --> b", Aggregating),
    (
        "make-series",
        "T | make-series n = count() on t from ago(7d) to now() step 1h",
        Aggregating,
    ),
    (
        "mv-apply",
        "T | mv-apply x = a on (where x == 1 | take 1)",
        Aggregating,
    ),
    ("mv-expand", "T | mv-expand a", RowWise),
    ("mvexpand", "T | mvexpand a", RowWise),
    ("order", "T | order by a desc", RowWise),
    ("parse", "T | parse a with \"id=\" id:long", RowWise),
    (
        "parse-kv",
        "T | parse-kv a as (k: string) with (pair_delimiter = \",\")",
        RowWise,
    ),
    (
        "parse-where",
        "T | parse-where a with \"id=\" id:long",
        RowWise,
    ),
    ("partition", "T | partition by a (top 1 by b)", Aggregating),
    ("print", "print a = 1", Aggregating),
    ("project", "T | project a, b", RowWise),
    ("project-away", "T | project-away a", RowWise),
    ("project-keep", "T | project-keep a", RowWise),
    ("project-rename", "T | project-rename b = a", RowWise),
    ("project-reorder", "T | project-reorder b, a", RowWise),
    (
        "range",
        "range d from ago(7d) to now() step 1d",
        Aggregating,
    ),
    ("reduce", "T | reduce by a", Aggregating),
    ("render", "T | render table", RowWise),
    ("sample", "T | sample 5", Aggregating),
    ("sample-distinct", "T | sample-distinct 5 of a", Aggregating),
    (
        "scan",
        "T | scan declare (c: long = 0) with (step s1: true => c = a + s1.c;)",
        Aggregating,
    ),
    ("search", "T | search \"x\"", RowWise),
    ("serialize", "T | serialize", Aggregating),
    ("sort", "T | sort by a", RowWise),
    ("summarize", "T | summarize count() by a", Aggregating),
    ("take", "T | take 5", Aggregating),
    ("top", "T | top 5 by a", Aggregating),
    ("top-hitters", "T | top-hitters 5 of a by b", Aggregating),
    (
        "top-nested",
        "T | top-nested 3 of a by n = count()",
        Aggregating,
    ),
    ("union", "T | union U", Aggregating),
    ("where", "T | where a == 1", RowWise),
];

/// Operators of the catalog that the parser has no rule for: a query that uses one does not
/// parse, so it is not told whatever the table says.
const NOT_PARSED: &[&str] = &["project-by-names"];

#[test]
fn an_operator_the_catalog_lists_and_the_parser_does_not_know_is_not_told() {
    for name in NOT_PARSED {
        assert_eq!(OPERATORS.shape(name), RowWise, "{name}");
        assert_eq!(shape(&format!("T | {name} \"a\"")), Unknown, "{name}");
    }
}

#[test]
fn the_operator_table_is_sorted_without_a_duplicate() {
    assert!(OPERATORS.is_sorted());
}

#[test]
fn every_catalog_operator_is_classified() {
    let catalog = opentide_kql::Catalog::core();
    let names = catalog.operator_names();
    assert_eq!(names.len(), 54, "the catalog has gained or lost operators");
    for name in &names {
        assert!(OPERATORS.lists(name), "`{name}` has no class in OPERATORS");
        assert!(
            NOT_PARSED.contains(&name.as_str())
                || SAMPLES.iter().any(|(sample, _, _)| sample == name),
            "`{name}` has no sample in SAMPLES"
        );
    }
    for listed in OPERATORS.names() {
        assert!(
            names.iter().any(|name| name == listed),
            "OPERATORS lists `{listed}`, which the catalog does not have"
        );
    }
    assert_eq!(SAMPLES.len() + NOT_PARSED.len(), names.len());
}

#[test]
fn every_operator_sample_has_the_class_its_table_row_says() {
    for (name, query, expected) in SAMPLES {
        assert_eq!(OPERATORS.shape(name), *expected, "table row of `{name}`");
        assert_eq!(shape(query), *expected, "`{query}`");
    }
}

#[test]
fn a_sample_alone_is_what_makes_it_that_class() {
    // Each row-wise operator after a plain source stays row-wise; each other is a near miss
    // of one `where` and one `project`.
    for (name, query, expected) in SAMPLES {
        if *expected != RowWise || !query.starts_with("T | ") {
            continue;
        }
        assert_eq!(
            shape(&format!("{query} | where a == 1 | project a")),
            RowWise,
            "{name}"
        );
        assert_eq!(
            shape(&format!("{query} | summarize count() by a")),
            Aggregating,
            "{name}"
        );
    }
}

#[test]
fn a_where_and_a_project_are_row_wise() {
    assert_eq!(
        shape("SecurityEvent | where EventID == 4625 | project Account, Computer"),
        RowWise
    );
}

#[test]
fn a_table_alone_is_row_wise() {
    assert_eq!(shape("SecurityEvent"), RowWise);
}

#[test]
fn one_summarize_after_a_where_and_a_project_makes_it_aggregating() {
    assert_eq!(
        shape(
            "SecurityEvent | where EventID == 4625 | project Account \
             | summarize count() by Account"
        ),
        Aggregating
    );
}

#[test]
fn a_take_after_a_where_is_aggregating_because_it_changes_with_the_span() {
    assert_eq!(shape("T | where a == 1 | take 10"), Aggregating);
}

#[test]
fn an_extend_with_a_serialised_function_is_aggregating() {
    for call in [
        "row_number()",
        "row_cumsum(a)",
        "row_rank_dense(a)",
        "row_rank_min(a)",
        "row_window_session(t, 1h, 1h, a != prev(a))",
        "prev(a)",
        "next(a)",
    ] {
        assert_eq!(
            shape(&format!("T | extend x = {call}")),
            Aggregating,
            "{call}"
        );
    }
}

#[test]
fn an_extend_with_a_per_row_function_is_row_wise() {
    assert_eq!(shape("T | extend x = tolower(a), y = strlen(b)"), RowWise);
}

#[test]
fn a_nondeterministic_function_anywhere_is_aggregating() {
    assert_eq!(shape("T | extend x = rand()"), Aggregating);
    assert_eq!(shape("T | where rand() < 0.5"), Aggregating);
    assert_eq!(shape("T | extend x = new_guid()"), Aggregating);
}

#[test]
fn a_serialised_function_in_a_where_is_aggregating_too() {
    assert_eq!(shape("T | where a != prev(a)"), Aggregating);
}

#[test]
fn a_query_inside_an_expression_is_aggregating() {
    assert_eq!(shape("T | where a in (U | project a)"), Aggregating);
    assert_eq!(
        shape("T | where a == toscalar(U | summarize max(a))"),
        Aggregating
    );
    assert_eq!(shape("(T | where a == 1)"), Aggregating);
}

#[test]
fn a_toscalar_a_materialize_and_a_subquery_are_aggregating_whatever_they_hold() {
    assert_eq!(shape("T | where a == toscalar(5)"), Aggregating);
    assert_eq!(shape("T | where a == toscalar(U)"), Aggregating);
    assert_eq!(shape("T | where a == toscalar(U | project a)"), Aggregating);
    assert_eq!(shape("materialize(T)"), Aggregating);
    assert_eq!(
        shape("materialize(T | project a) | where a == 1"),
        Aggregating
    );
    assert_eq!(shape("T | mv-apply x = a on (project x)"), Aggregating);
    assert_eq!(shape("T | fork (project a) (project b)"), Aggregating);
    assert_eq!(shape("T | facet by a with (project b)"), Aggregating);
    assert_eq!(shape("T | partition by a (project b)"), Aggregating);
}

#[test]
fn a_function_as_the_source_is_aggregating() {
    assert_eq!(shape("f() | where a == 1"), Aggregating);
    assert_eq!(shape("table(\"T\") | where a == 1"), Aggregating);
}

#[test]
fn a_scalar_source_is_aggregating() {
    assert_eq!(shape("1 + 2"), Aggregating);
}

#[test]
fn a_table_of_another_workspace_is_row_wise() {
    assert_eq!(
        shape("workspace(\"w\").SecurityEvent | where a == 1"),
        RowWise
    );
}

#[test]
fn a_union_of_tables_is_row_wise_and_of_a_query_is_not() {
    assert_eq!(shape("union A, B | where a == 1"), RowWise);
    assert_eq!(shape("union kind=outer A, B | where a == 1"), RowWise);
    assert_eq!(shape("union A, Sec* | where a == 1"), RowWise);
    assert_eq!(shape("union A, (B | take 1)"), Aggregating);
    assert_eq!(shape("union A, f()"), Aggregating);
}

#[test]
fn a_union_of_a_table_a_let_binds_is_not_told() {
    assert_eq!(shape("let A = T; union A, B"), Unknown);
}

#[test]
fn a_search_source_is_row_wise_and_a_find_source_is_not() {
    assert_eq!(shape("search \"x\" | project a"), RowWise);
    assert_eq!(shape("find \"x\" | project a"), Aggregating);
}

#[test]
fn a_let_of_a_constant_keeps_the_query_row_wise() {
    assert_eq!(shape("let n = 5; T | where a == n"), RowWise);
    assert_eq!(
        shape("let n = 5; let s = \"x\"; T | where a == n and b == s"),
        RowWise
    );
    assert_eq!(shape("let w = ago(1d); T | where t > w"), RowWise);
    assert_eq!(
        shape("let l = dynamic([1, 2]); T | where a in (l)"),
        RowWise
    );
}

#[test]
fn a_set_test_against_a_list_a_let_binds_is_row_wise_and_against_a_query_is_not() {
    assert_eq!(
        shape("let l = dynamic([1, 2]); T | where a in (l)"),
        RowWise
    );
    assert_eq!(
        shape("let l = T | project a; T | where a in (l)"),
        Aggregating
    );
    assert_eq!(shape("let l = f(); T | where a in (l)"), Aggregating);
    assert_eq!(shape("T | where a in (l)"), Aggregating);
}

#[test]
fn a_let_that_binds_a_table_is_not_told() {
    assert_eq!(shape("let t = T | where a == 1; t | project a"), Unknown);
    assert_eq!(shape("let t = T; t | project a"), Unknown);
}

#[test]
fn a_let_that_binds_a_query_is_not_told_even_when_nothing_reads_it() {
    // The `let` is what is not row-wise, not only a use of its name as a source.
    assert_eq!(shape("let t = T | where a == 1; U | project a"), Unknown);
    assert_eq!(shape("let t = T; U | project a"), Unknown);
    assert_eq!(shape("let t = T | where a == 1 | project a; U"), Unknown);
}

#[test]
fn a_let_that_binds_a_parenthesised_query_is_aggregating() {
    assert_eq!(
        shape("let t = (T | where a == 1); t | project a"),
        Aggregating
    );
}

#[test]
fn a_let_that_binds_a_function_is_not_told() {
    assert_eq!(
        shape("let f = (x: long) { x + 1 }; T | where a == f(1)"),
        Unknown
    );
}

#[test]
fn a_let_that_runs_a_query_is_aggregating() {
    assert_eq!(
        shape("let m = toscalar(U | summarize max(a)); T | where a == m"),
        Aggregating
    );
}

#[test]
fn a_source_a_let_binds_is_not_told_even_when_the_let_is_a_constant_name() {
    assert_eq!(shape("let T = 5; T | where a == 1"), Unknown);
}

#[test]
fn several_queries_are_row_wise_only_when_each_is() {
    assert_eq!(shape("T | where a == 1; U | project b"), RowWise);
    assert_eq!(shape("T | where a == 1; U | take 1"), Aggregating);
}

#[test]
fn a_declare_statement_leaves_the_class_of_the_query() {
    assert_eq!(
        shape("declare query_parameters(n: long = 5); T | where a == n"),
        RowWise
    );
}

#[test]
fn an_operator_the_catalog_does_not_have_is_not_told() {
    assert_eq!(shape("T | frobnicate a"), Unknown);
    assert_eq!(shape("T | where a == 1 | frobnicate a"), Unknown);
}

#[test]
fn an_aggregating_operator_outweighs_one_not_told() {
    assert_eq!(shape("T | frobnicate a | summarize count()"), Aggregating);
}

#[test]
fn a_control_command_beside_a_query_does_not_parse() {
    // A control command parses only alone, so it is never a part of a query's tree and the
    // text that holds one has no query: not told, by `tree`, not by a rule of its own.
    for text in ["T | where a == 1 .show tables", "T;\n.show tables"] {
        assert!(opentide_kql::inspect::syntax_tree(text).is_none(), "{text}");
        assert_eq!(shape(text), Unknown, "{text}");
    }
}

#[test]
fn a_control_command_is_not_told() {
    assert_eq!(shape(".show tables"), Unknown);
}

#[test]
fn text_that_does_not_parse_is_not_told() {
    assert_eq!(shape("T | where"), Unknown);
    assert_eq!(shape("T | where a == (1"), Unknown);
    assert_eq!(shape("| | |"), Unknown);
}

#[test]
fn the_empty_query_and_one_of_comments_are_not_told() {
    assert_eq!(shape(""), Unknown);
    assert_eq!(shape("   \n"), Unknown);
    assert_eq!(shape("// only a comment"), Unknown);
}

#[test]
fn a_comment_or_a_string_that_names_an_operator_is_no_operator() {
    assert_eq!(
        shape("T // | summarize count()\n| where a == \"| take 1\""),
        RowWise
    );
}

#[test]
fn a_column_named_after_an_operator_is_no_operator() {
    assert_eq!(shape("T | where summarize == 1 and take > 2"), RowWise);
}

#[test]
fn a_million_byte_query_is_classified() {
    let mut query = String::from("T");
    while query.len() < 1 << 20 {
        query.push_str(" | where a == 1");
    }
    assert_eq!(shape(&query), RowWise);
    query.push_str(" | summarize count()");
    assert_eq!(shape(&query), Aggregating);
}

#[test]
fn a_deep_query_is_classified_without_overflowing() {
    let deep = format!("T | where {}a{}", "(".repeat(5_000), ")".repeat(5_000));
    assert_eq!(shape(&deep), Unknown);
    let nested = format!(
        "T | where a in ({}U{})",
        "(T | where a in ".repeat(300),
        ")".repeat(300)
    );
    assert_ne!(shape(&nested), RowWise);
}

// ---- time_relative

#[test]
fn now_and_ago_read_the_clock() {
    assert!(time_relative("T | where t > ago(1h)"));
    assert!(time_relative("T | where t < now()"));
    assert!(time_relative("T | extend d = now() - t"));
    assert!(time_relative("let w = ago(1d); T | where t > w"));
    assert!(time_relative("T | where t > startofday(now())"));
}

#[test]
fn a_query_without_the_clock_does_not_read_it() {
    assert!(!time_relative("T | where a == 1"));
    assert!(!time_relative("T | where t > datetime(2026-12-04)"));
    assert!(!time_relative("T | where t > todatetime(\"2026-12-04\")"));
}

#[test]
fn now_in_a_string_a_comment_or_a_name_is_not_the_clock() {
    assert!(!time_relative("T | where a == \"now()\""));
    assert!(!time_relative("T | where a == \"ago(1h)\""));
    assert!(!time_relative("T // now() and ago(1h)\n| where a == 1"));
    assert!(!time_relative("T | where now == 1"));
    assert!(!time_relative("let now = 5; T | where a == now"));
    assert!(!time_relative("T | where ago == 1"));
}

#[test]
fn text_that_does_not_parse_might_read_the_clock() {
    assert!(time_relative("T | where t > ago(1h"));
    assert!(time_relative("T | where"));
}

#[test]
fn text_with_no_query_is_not_told_might_read_the_clock_and_is_malformed_to_rebase() {
    for text in [
        "",
        "   \n",
        "// only a comment",
        "let n = 5;",
        ".show tables",
    ] {
        assert_eq!(shape(text), Unknown, "{text:?}");
        assert!(time_relative(text), "{text:?}");
        assert_eq!(
            rebase(text, at(NOW)),
            Err(NotRebasable::Malformed),
            "{text:?}"
        );
    }
}

#[test]
fn a_stored_function_is_not_told_reads_the_clock_and_is_not_rebasable() {
    let query = "T | where a == MyStoredFunction(1)";
    assert_eq!(shape(query), Unknown);
    assert!(time_relative(query));
    assert_eq!(rebase(query, at(NOW)), Err(NotRebasable::Unsupported));
    // In a source and in a projection too, and beside a clock call it still refuses.
    assert_eq!(shape("T | extend x = Stored(a)"), Unknown);
    assert_eq!(
        rebase("T | where t > ago(1h) and a == Stored(1)", at(NOW)),
        Err(NotRebasable::Unsupported)
    );
}

#[test]
fn a_function_of_the_catalog_has_a_body_the_engine_knows() {
    assert_eq!(shape("T | extend x = tolower(a), y = strlen(b)"), RowWise);
    assert!(!time_relative("T | extend x = tolower(a)"));
}

#[test]
fn a_function_the_query_defines_is_not_a_stored_one() {
    let query = "let f = (x: long) { x + 1 }; T | where a == f(1)";
    assert_eq!(shape(query), Unknown);
    assert!(!time_relative(query));
    // A parameter that is called is bound by the query as well.
    assert!(!time_relative(
        "let g = (h: long) { h }; T | where a == g(1)"
    ));
}

#[test]
fn a_name_that_is_not_a_scalar_let_in_a_set_test_is_not_a_reference() {
    // The parentheses are a query of their own where the list is not of a let's constant.
    assert_eq!(shape("let l = 5; T | where a in (l | take 1)"), Aggregating);
    assert_eq!(shape("let l = 5; (l) | where a == 1"), Aggregating);
    // A query of the let's name in the list, not the name alone: its own `where` has one
    // operator more than a reference has, and the list is no excuse.
    assert_eq!(
        shape("let l = 5; T | where a in (l | where x == 1)"),
        Aggregating
    );
    assert_eq!(
        shape("let l = 5; T | where a in (l | project x)"),
        Aggregating
    );
    assert_eq!(shape("let l = 5; T | where a in (l)"), RowWise);
}

#[test]
fn a_let_of_a_call_and_a_pipeline_is_not_a_lone_call() {
    assert_eq!(
        shape("let w = ago(1d) | where a == 1; T | where t > w"),
        Aggregating
    );
    assert_eq!(shape("let w = ago(1d); T | where t > w"), RowWise);
}

// ---- rebase

#[test]
fn now_becomes_a_datetime_literal() {
    assert_eq!(
        rebased("T | where t < now()"),
        "T | where t < datetime(2026-12-04T01:00:00Z)"
    );
}

#[test]
fn ago_becomes_the_literal_minus_its_interval() {
    assert_eq!(
        rebased("T | where t > ago(1h)"),
        "T | where t > datetime(2026-12-04T01:00:00Z) - 1h"
    );
}

#[test]
fn two_ago_calls_with_different_units_each_keep_their_own() {
    assert_eq!(
        rebased("T | where t > ago(7d) and t < ago(30m)"),
        "T | where t > datetime(2026-12-04T01:00:00Z) - 7d \
         and t < datetime(2026-12-04T01:00:00Z) - 30m"
    );
}

#[test]
fn a_function_of_now_composes() {
    assert_eq!(
        rebased("T | where t > startofday(now())"),
        "T | where t > startofday(datetime(2026-12-04T01:00:00Z))"
    );
    assert_eq!(
        rebased("T | where t > startofday(ago(1d))"),
        "T | where t > startofday(datetime(2026-12-04T01:00:00Z) - 1d)"
    );
    assert_eq!(
        rebased("T | where t > startofweek(now(), -1) and t < endofday(now())"),
        "T | where t > startofweek(datetime(2026-12-04T01:00:00Z), -1) \
         and t < endofday(datetime(2026-12-04T01:00:00Z))"
    );
}

#[test]
fn now_with_an_offset_adds_it() {
    assert_eq!(
        rebased("T | where t < now(-5m)"),
        "T | where t < datetime(2026-12-04T01:00:00Z) + (-5m)"
    );
}

#[test]
fn an_interval_that_is_an_expression_is_parenthesised() {
    assert_eq!(
        rebased("T | where t > ago(1h + 2h)"),
        "T | where t > datetime(2026-12-04T01:00:00Z) - (1h + 2h)"
    );
    assert_eq!(
        rebased("T | where t > ago(totimespan(x))"),
        "T | where t > datetime(2026-12-04T01:00:00Z) - totimespan(x)"
    );
    assert_eq!(
        rebased("T | where t > ago(d)"),
        "T | where t > datetime(2026-12-04T01:00:00Z) - d"
    );
}

#[test]
fn a_call_inside_arithmetic_is_parenthesised() {
    assert_eq!(
        rebased("T | extend w = now() - t"),
        "T | extend w = datetime(2026-12-04T01:00:00Z) - t"
    );
    assert_eq!(
        rebased("T | extend w = x * ago(1h)"),
        "T | extend w = x * (datetime(2026-12-04T01:00:00Z) - 1h)"
    );
    assert_eq!(
        rebased("T | extend w = ago(1h) - t"),
        "T | extend w = (datetime(2026-12-04T01:00:00Z) - 1h) - t"
    );
}

#[test]
fn a_call_inside_another_is_rewritten_in_place() {
    assert_eq!(
        rebased("T | where t > ago(totimespan(now() - x))"),
        "T | where t > datetime(2026-12-04T01:00:00Z) \
         - totimespan(datetime(2026-12-04T01:00:00Z) - x)"
    );
    assert_eq!(
        rebased("T | where t > ago(now() - x)"),
        "T | where t > datetime(2026-12-04T01:00:00Z) \
         - (datetime(2026-12-04T01:00:00Z) - x)"
    );
}

#[test]
fn a_let_and_a_function_body_are_rebased_too() {
    assert_eq!(
        rebased("let w = ago(1d); T | where t > w"),
        "let w = datetime(2026-12-04T01:00:00Z) - 1d; T | where t > w"
    );
    assert_eq!(
        rebased("let f = () { now() }; T | where t < f()"),
        "let f = () { datetime(2026-12-04T01:00:00Z) }; T | where t < f()"
    );
}

#[test]
fn now_in_a_string_a_comment_or_a_let_name_is_untouched() {
    let query = "let n = 1; // now() and ago(1h)\nT | where a == \"now()\" and b == \"ago(1h)\" \
                 and now == n";
    assert_eq!(rebased(query), query);
    let mixed = "T // now()\n| where a == \"now()\" and t < now()";
    assert_eq!(
        rebased(mixed),
        "T // now()\n| where a == \"now()\" and t < datetime(2026-12-04T01:00:00Z)"
    );
}

#[test]
fn a_query_that_reads_no_clock_is_returned_as_it_is() {
    let query = "T  |  where a == 1 // note\n";
    assert_eq!(rebased(query), query);
}

#[test]
fn two_instants_give_texts_that_differ_in_the_literal_only() {
    let query = "T | where t > ago(1h) and t < now() | extend d = startofday(now())";
    let first = rebased(query);
    let second = text_of(rebase(query, at(LATER)).unwrap());
    assert_ne!(first, second);
    assert_eq!(
        first.replace("2026-12-04T01:00:00Z", "2026-12-05T07:30:15Z"),
        second
    );
    assert_eq!(first.matches("datetime(2026-12-04T01:00:00Z)").count(), 3);
}

#[test]
fn a_rebased_query_parses_clean_and_reads_no_clock() {
    for query in [
        "T | where t > ago(1h)",
        "T | where t < now(-5m)",
        "T | where t > ago(1h + 2h)",
        "T | extend w = x * ago(1h)",
        "T | where t > startofday(ago(1d))",
        "T | where t between (ago(2d) .. ago(1d))",
        "let w = ago(1d); T | where t > w",
        "T | where t > ago(totimespan(now() - x))",
        "T | make-series n = count() on t from ago(7d) to now() step 1h",
        "range d from ago(7d) to now() step 1d",
    ] {
        let text = rebased(query);
        assert!(
            opentide_kql::inspect::syntax_tree(&text).is_some(),
            "`{query}` rebased to `{text}`, which does not parse"
        );
        assert!(!time_relative(&text), "`{text}`");
    }
}

#[test]
fn the_instant_is_written_to_the_millisecond() {
    assert_eq!(
        rebase("T | where t < now()", at("2026-12-04T01:00:00.123456789Z"))
            .map(text_of)
            .unwrap(),
        "T | where t < datetime(2026-12-04T01:00:00.123Z)"
    );
    assert_eq!(
        rebase("T | where t < now()", at("2026-12-04T01:00:00.5Z"))
            .map(text_of)
            .unwrap(),
        "T | where t < datetime(2026-12-04T01:00:00.5Z)"
    );
}

#[test]
fn text_that_does_not_parse_is_not_rebasable() {
    assert_eq!(
        rebase("T | where t > ago(1h", at(NOW)),
        Err(NotRebasable::Malformed)
    );
}

#[test]
fn a_let_named_like_a_clock_function_is_not_rebasable() {
    assert_eq!(
        rebase(
            "let ago = (x: timespan) { x }; T | where t > ago(1h)",
            at(NOW)
        ),
        Err(NotRebasable::Shadowed)
    );
    assert_eq!(
        rebase(
            "let f = (now: datetime) { now }; T | where t > now()",
            at(NOW)
        ),
        Err(NotRebasable::Shadowed)
    );
}

#[test]
fn a_clock_call_with_the_wrong_arguments_is_not_rebasable() {
    for query in [
        "T | where t > ago()",
        "T | where t > ago(1h, 2h)",
        "T | where t > ago(d = 1h)",
        "T | where t < now(1h, 2h)",
    ] {
        assert_eq!(
            rebase(query, at(NOW)),
            Err(NotRebasable::Malformed),
            "{query}"
        );
    }
}

#[test]
fn rebase_goes_as_deep_as_the_parser_does_and_no_further() {
    let nested = |depth: usize| {
        format!(
            "T | where t > {}1h{}",
            "ago(".repeat(depth),
            ")".repeat(depth)
        )
    };
    let deepest = (1..opentide_kql::inspect::MAX_DEPTH as usize * 2)
        .take_while(|depth| opentide_kql::inspect::syntax_tree(&nested(*depth)).is_some())
        .last()
        .unwrap();
    assert!(deepest > 10 && deepest < opentide_kql::inspect::MAX_DEPTH as usize);
    match rebase(&nested(deepest), at(NOW)).unwrap() {
        Rebase::Rewritten {
            text,
            substitutions,
        } => {
            assert_eq!(substitutions, deepest);
            assert!(opentide_kql::inspect::syntax_tree(&text).is_some());
        }
        Rebase::JobParameter => unreachable!(),
    }
    assert_eq!(
        rebase(&nested(deepest + 1), at(NOW)),
        Err(NotRebasable::Malformed)
    );
    assert!(time_relative(&nested(deepest + 1)));
    assert_eq!(shape(&nested(deepest + 1)), Unknown);
}

#[test]
fn the_substitutions_are_counted_nested_ones_each() {
    let count = |query: &str| match rebase(query, at(NOW)).unwrap() {
        Rebase::Rewritten { substitutions, .. } => substitutions,
        Rebase::JobParameter => unreachable!(),
    };
    assert_eq!(count("T | where a == 1"), 0);
    assert_eq!(count("T | where t > ago(1h)"), 1);
    assert_eq!(count("T | where t > ago(1h) and t < now()"), 2);
    assert_eq!(count("T | where t > ago(totimespan(now() - x))"), 2);
    assert_eq!(count("T | where a == \"now()\" // ago(1h)"), 0);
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
fn the_source_is_the_table_and_never_the_detection_logic() {
    assert_eq!(sources("T"), found(&["T"], "['T']\n| count"));
    assert_eq!(
        sources("SecurityEvent | where EventID == 1102 | summarize count() by Account"),
        found(&["SecurityEvent"], "['SecurityEvent']\n| count")
    );
    assert_eq!(
        sources("let n = 5; T | where a == n | project a"),
        found(&["T"], "['T']\n| count")
    );
    assert_eq!(
        sources("T | where a == 1 | where t > ago(1h) | where b == 2"),
        found(&["T"], "['T']\n| count")
    );
    let filter = source_filter("T | where EventID == 1102").unwrap();
    assert!(!filter.count_query.contains("where"));
}

#[test]
fn every_table_the_query_reads_is_counted_once_by_their_union() {
    assert_eq!(
        sources("SecurityEvent | where a == 1 | join (Other | where z) on k | where q"),
        found(
            &["SecurityEvent", "Other"],
            "union ['SecurityEvent'], ['Other']\n| count"
        )
    );
    assert_eq!(
        sources("union A, B | where x"),
        found(&["A", "B"], "union ['A'], ['B']\n| count")
    );
    assert_eq!(
        sources("A | lookup B on k"),
        found(&["A", "B"], "union ['A'], ['B']\n| count")
    );
    assert_eq!(
        sources("T | where a in (U | project a)"),
        found(&["T", "U"], "union ['T'], ['U']\n| count")
    );
    assert_eq!(
        sources("T | where a == toscalar(U | count)"),
        found(&["T", "U"], "union ['T'], ['U']\n| count")
    );
}

#[test]
fn a_table_read_twice_is_one_source() {
    assert_eq!(
        sources("T | where a == 1 | join (T | where b == 2) on k"),
        found(&["T"], "['T']\n| count")
    );
}

#[test]
fn a_table_inside_a_let_is_the_source_and_the_name_it_binds_is_not() {
    assert_eq!(
        sources("let t = Foo | where x == 1; t | take 1"),
        found(&["Foo"], "['Foo']\n| count")
    );
}

#[test]
fn every_name_is_bracket_quoted_so_that_a_keyword_or_an_odd_name_reads_as_a_table() {
    assert_eq!(
        sources("['my-table'] | where a == 1"),
        found(&["my-table"], "['my-table']\n| count")
    );
    assert_eq!(
        sources("['Plain'] | where a"),
        found(&["Plain"], "['Plain']\n| count")
    );
    assert_eq!(
        sources("['print'] | take 1"),
        found(&["print"], "['print']\n| count")
    );
    assert_eq!(
        sources("['9lives']"),
        found(&["9lives"], "['9lives']\n| count")
    );
    assert_eq!(table_name("a b"), Some("['a b']".to_owned()));
}

#[test]
fn a_wildcard_table_or_a_name_that_cannot_be_written_back_names_no_source() {
    for text in [
        "* | take 1",
        "union Sign*, Other",
        "union withsource=T Sign*",
        "search in (T*) \"x\"",
        "Sign* | where a",
        "T | union Sign*",
        "union Sign*, Other | where a",
        "database(\"d\").T | take 1",
        "T | join (database(\"d\").U) on k",
        "stored_fn() | where a",
        "T | join stored_fn() on k",
        "T | join (table(\"U\")) on k",
    ] {
        assert_eq!(sources(text), None, "`{text}`");
    }
    for name in ["*", "Sign*", "a?b", "it's", "back\\slash", "a\nb", ""] {
        assert_eq!(table_name(name), None, "{name:?}");
    }
}

#[test]
fn a_query_that_reads_no_table_has_no_source() {
    assert_eq!(sources("print x = 1"), None);
    assert_eq!(sources("datatable(a:int)[1,2] | where a == 1"), None);
    assert_eq!(sources("range i from 1 to 3 step 1"), None);
}

#[test]
fn text_that_does_not_parse_or_holds_no_query_has_no_source() {
    assert_eq!(sources(""), None);
    assert_eq!(sources("// nothing"), None);
    assert_eq!(sources("T | where (a"), None);
    assert_eq!(sources("let x = 1;"), None);
}

#[test]
fn a_let_function_called_with_an_argument_may_read_a_table_the_shape_does_not_list() {
    for text in [
        "let f = (t:(a:int)) { t | where a == 1 }; f(U) | union T",
        "let f = (t:(a:int)) { t | where a == 1 }; T | join (f(U)) on a",
        "let f = (n:int) { T | where a == n }; union T, f(1)",
    ] {
        assert_eq!(sources(text), None, "`{text}`");
    }
    // A function with no argument reads the tables its body shows, which the shape lists.
    assert_eq!(
        sources("let f = () { T | where a == 1 }; f() | union U"),
        found(&["T", "U"], "union ['T'], ['U']\n| count")
    );
    // A `let` that is not a function does not make a call one.
    assert_eq!(
        sources("let n = 5; T | where a == n"),
        found(&["T"], "['T']\n| count")
    );
}

#[test]
fn an_as_alias_is_not_a_table_and_a_piped_find_reads_tables_the_shape_does_not_list() {
    for text in [
        "T | as t1 | union t1",
        "T | as t1 | where a == 1",
        "T | join (U | as u1 | where a == 1) on a",
        "T | find in (U) where x == 1",
        "T | where a == 1 | find in (U, V) where x == 1",
        "T | AS t1 | union t1",
        "T | As t1 | union t1",
        "T | aS t1 | where a == 1",
    ] {
        assert_eq!(sources(text), None, "`{text}`");
    }
}

#[test]
fn a_source_that_is_read_by_name_or_inside_a_subquery_the_shape_does_not_list_names_none() {
    for text in [
        "T | where a == 1 | union external_table(\"x\")",
        "T | union materialized_view(\"x\")",
        "T | join kind=inner (external_table(\"x\")) on k",
        "T | join (MATERIALIZED_VIEW(\"x\")) on k",
        "T | partition by a ( U | where b == 1 )",
        "T | mv-apply x = a on ( U | where y == x )",
        "let f = (t:(a:int)) { t | where a == 1 }; let g = f; g(U) | union T",
        "let f = (t:(a:int)) { t | where a == 1 }; let g = f; let h = g; h(U) | union T",
    ] {
        assert_eq!(sources(text), None, "`{text}`");
    }
    // The shapes they are mistaken for stay: a partition with braces lists its tables, an alias
    // of a function called with no argument reads what its body shows.
    assert_eq!(
        sources("T | partition by a { U | where b == 1 }"),
        found(&["T", "U"], "union ['T'], ['U']\n| count")
    );
    assert_eq!(
        sources("let f = () { T | where a == 1 }; let g = f; g() | union U"),
        found(&["T", "U"], "union ['T'], ['U']\n| count")
    );
}

#[test]
fn every_function_that_reads_a_source_by_name_is_in_the_list() {
    for name in [
        "cluster",
        "database",
        "external_table",
        "externaldata",
        "materialized_view",
        "table",
    ] {
        assert!(SOURCE_FUNCTIONS.contains(&name), "{name}");
    }
    assert_eq!(SOURCE_FUNCTIONS.len(), 6);
}

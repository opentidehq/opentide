//! The edges of the sources and of what the operators share, as
//! `crate::grammar` states them. The proof holds the parser to the grammar;
//! these hold the grammar to Kusto, whose verdict (12.4.1) each query below
//! has, but where the test says otherwise.

use opentide_kql::inspect::tree_kinds;

#[track_caller]
fn all(queries: &[&str], expected: bool) {
    for query in queries {
        assert_eq!(!tree_kinds(query).0, expected, "{query}");
    }
}

#[test]
fn the_parts_of_a_pattern_touch() {
    all(&["union T, U", "union Sec*", "union *Sec*"], true);
    all(&["union T U", "union Sec *"], false);
}

#[test]
fn a_literal_or_dynamic_is_no_table_to_call() {
    all(&["T | union f(1)"], true);
    all(&["T | union true(1)", "T | union dynamic(1)"], false);
}

#[test]
fn a_range_has_each_of_its_words() {
    all(&["range x from 1 to 2 step 1"], true);
    all(
        &[
            "range x 1 to 2 step 1",
            "range x from 1 to 2 1",
            "range x from 1 2 step 1",
        ],
        false,
    );
}

#[test]
fn a_table_may_have_the_name_of_a_source_operator() {
    all(
        &["let f = () { range }; f()", "__executeAndCache | take 1"],
        true,
    );
}

#[test]
fn externaldata_takes_options_and_at_least_one_place() {
    all(&[r#"externaldata kind=x (a:int)["x"]"#], true);
    // Kusto takes an empty list: refused on purpose (`kql-short-empty-lists`).
    all(&["externaldata(a:int)[]"], false);
}

#[test]
fn find_takes_each_of_its_options() {
    all(
        &[
            "find kind=x where a",
            "find withsource=x where a",
            "find with_source=x where a",
            "find isfuzzy=true where a",
            "find bagexpansion=x where a",
            "find decodeblocks=x where a",
        ],
        true,
    );
}

#[test]
fn the_columns_find_makes_are_names_and_project_smart_is_one_word() {
    all(
        &["find where a project b", "find where a project-smart"],
        true,
    );
    all(
        &[
            "find where a project -smart",
            "find where a project- smart",
            "find where a project-foo",
            "find where a project True",
        ],
        false,
    );
}

#[test]
fn search_takes_a_table_of_another_scope_and_no_call() {
    all(&[r#"search in (database("d").T) "x""#], true);
    // Kusto takes the scope alone: an open difference (#5514).
    all(&[r#"search in (database("d")) "x""#], false);
}

#[test]
fn a_hint_and_a_bracketed_column_are_options() {
    all(
        &[
            "T | join hint.pass_filters_column=a U on a",
            "G | graph-to-table edges with_target_id=['a b']",
            "T | serialize with_itemindex=['a b'] c",
            "T | summarize hint.shufflekey=['a b'] count() by ['a b']",
            "T | join hint.shufflekey=['a b'] U on ['a b']",
            "T | join hint.pass_filters_column=['a b'] U on ['a b']",
            "T | scan with_match_id=['m'] with (step a: b;)",
            "T | mv-expand hint.shufflekey=['a b'] a",
            "T | parse-kv a as (b:int) with (quote=['x'])",
            // After a value the lexer cuts a bracketed name in three.
            "T | where step ['a'] == 1 | join hint.shufflekey=['a b'] U on ['a b']",
        ],
        true,
    );
}

#[test]
fn an_option_takes_one_name_in_brackets() {
    // The last parses, and the analysis refuses it.
    all(
        &[
            "T | join hint.shufflekey=[a] U on a",
            "T | join hint.shufflekey=['a' U on a",
            "T | join hint.shufflekey=['a']['b'] U on a",
            "T | join hint.shufflekey=-['a'] U on a",
        ],
        false,
    );
    all(&["T | join kind=['inner'] U on a"], true);
}

#[test]
fn parse_kv_and_fork_have_no_more_than_their_parts() {
    all(
        &[
            "T | parse-kv x as (a:string)",
            "T | parse-kv tostring(x) as (a: string)",
            r#"T | parse-kv x as (a:string) with (pair_delimiter="a")"#,
            "T | fork (count) (take 1) (take 2)",
        ],
        true,
    );
    all(
        &[
            "T | parse-kv tostring(x) (a: string)",
            r#"T | parse-kv x as (a:string) with (delimiter="a")"#,
            "T | fork (count) (take 1), (take 2)",
        ],
        false,
    );
}

#[test]
fn the_words_of_a_graph_touch_and_an_edge_is_bounded_by_numbers() {
    all(
        &[
            "T | make-graph a --> b partitioned-by p (count)",
            "T | graph-match (a)-[e*1..2]->(b) project a",
        ],
        true,
    );
    all(
        &[
            "T | make-graph a --> b partitioned- by p (count)",
            "T | make-graph a --> b partitioned -by p (count)",
            "T | graph-match (a)-[e*1..2+1]->(b) project a",
        ],
        false,
    );
}

#[test]
fn where_we_and_kusto_still_differ() {
    // Kusto refuses these (#5513).
    all(
        &[
            "T | project-away *1d",
            "T | join print x=1 on x",
            "union kind*",
        ],
        true,
    );
    // Kusto takes these: `reduce` on purpose (`exceptions.toml`), the calls
    // with a blank before the parenthesis not yet (#5514).
    all(
        &[
            "T | reduce threshold=1 by x",
            "T | evaluate bool (x)",
            "T | invoke bool (x)",
            "find datascope=all a",
        ],
        false,
    );
}

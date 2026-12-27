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

/// Beside its stars a pattern has words that an assignment may give and whole
/// numbers: no timespan, no `1.5`, and no word such as `kind` or `long`.
#[test]
fn a_pattern_has_words_and_whole_numbers() {
    all(
        &[
            "T | project-away a*12",
            "T | project-away *0x1e3",
            "T | project-away a*0X1f",
            "T | project-away *1b*2c",
            "T | project-away where*",
            "T | project-away *where*",
            "T | project-away bool*",
            "T | project-reorder a*asc",
            "union where*, *Sec1",
            "search in (*where) 'a'",
        ],
        true,
    );
    all(
        &[
            "T | project-away *1d",
            "T | project-away a*1h",
            "T | project-away a*1.5",
            "T | project-away a*1e3",
            "T | project-away a*12d",
            "T | project-away *long",
            "T | project-away *kind",
            "T | project-away *true",
            "T | project-away long*",
            "T | project-away kind*",
            "T | project-away true*",
            "T | project-away 1*",
            "T | union a*1d",
            "union kind*",
            "union long*",
            "union withsource*",
            "search in (kind*) 'a'",
            "search in (*1d) 'a'",
        ],
        false,
    );
}

/// On its right a `join` or a `lookup` takes an operator that makes a table in
/// parentheses only. `range` that no `from` follows is a table's name.
#[test]
fn a_join_takes_a_source_operator_in_parentheses_only() {
    all(
        &[
            "T | join (print x=1) on x",
            "T | join (union U, V) on x",
            "T | join (range x from 1 to 2 step 1) on x",
            "T | join (search 'a') on x",
            "T | join (find where a) on x",
            "T | join range on x",
            "T | join range where x == 1",
            "let range = T; range",
            "T | lookup range on x",
            "T | join datatable(x:int)[1] on x",
        ],
        true,
    );
    all(
        &[
            "T | join print x=1 on x",
            "T | join union U on x",
            "T | join union(1) on x",
            "T | join range x from 1 to 2 step 1 on x",
            "T | join search 'a' on x",
            "T | join find where a on x",
            "T | lookup print x=1 on x",
            "T | lookup union U on x",
        ],
        false,
    );
}

/// The value of an option is no word that Kusto keeps, unless it is one of the
/// option's own (`kind=relaxed`), a boolean or in brackets.
#[test]
fn an_option_takes_no_word_that_kusto_keeps() {
    all(
        &[
            "T | join hint.remote=true (U) on x",
            "union withsource=['where'] U",
            "T | parse kind=relaxed x with a",
            "T | parse kind=simple x with a",
            "T | parse-where kind=relaxed x with a",
            "find datascope=hotcache where a",
            "T | mv-expand with_itemindex=i x",
        ],
        true,
    );
    all(
        &[
            "T | join kind=where (U) on x",
            "T | join kind=relaxed (U) on x",
            "T | parse kind=where x with a",
            "T | parse flags=relaxed x with a",
            "T | parse kind=kind x with a",
            "T | summarize hint.shufflekey=long count() by x",
            "T | mv-expand bagexpansion=where x",
            "T | mv-expand with_itemindex=kind x",
            "T | getschema kind=relaxed",
            "union isfuzzy=long U",
            "T | as hint.materialized=where X",
            "T | consume decodeblocks=where",
            "T | consume hint.remote=where",
            "T | scan with_match_id=where with (step s: true;)",
            "T | reduce by x with threshold=where",
            "T | parse-kv x as (a:int) with (pair_delimiter=where)",
            "externaldata kind=where (a:int)['x']",
            "find datascope=where where a",
        ],
        false,
    );
}

/// The properties of `externaldata` are named as an assignment names a column,
/// and take the same words.
#[test]
fn a_property_of_externaldata_is_a_name_and_no_hint() {
    let with = |p: &str| format!(r#"externaldata(a:int)["x"] with ({p})"#);
    for (property, expected) in [
        ("format='csv'", true),
        ("foo=1, where=2", true),
        ("format=where", true),
        ("format=true", true),
        ("format=1.5", true),
        ("format=['a b']", true),
        ("format=-1", false),
        ("format=+1", false),
        ("format=1d", false),
        ("format=long", false),
        ("format=kind", false),
        ("kind=1", false),
        ("long=1", false),
        ("true=1", false),
        ("hint.remote=1", false),
    ] {
        all(&[&with(property)], expected);
    }
}

#[test]
fn mv_expand_and_make_series_take_the_hints_kusto_knows() {
    all(
        &[
            "T | mv-expand hint.spread=1 a",
            "T | mv-apply hint.remote=1 a on (take 1)",
        ],
        true,
    );
    all(
        &[
            "T | mv-expand hint.x=1 a",
            "T | mvexpand hint.x=1 a",
            "T | mv-expand hint.Spread=1 a",
            "T | mv-apply hint.x=1 a on (take 1)",
            "T | make-series hint.x=1 count() on t step 1d",
        ],
        false,
    );
}

#[test]
fn a_column_of_parse_has_a_scalar_type() {
    all(
        &[
            "T | parse x with a:long",
            "T | parse x with a:dynamic 'b'",
            "T | parse-where x with * a:string",
        ],
        true,
    );
    all(
        &[
            "T | parse x with a:(x:long)",
            "T | parse x with a:(*)",
            "T | parse x with a:",
            "T | parse x with a:foo",
            "T | parse x with a:float",
            "T | parse-where x with a:(*)",
        ],
        false,
    );
}

/// A title is an expression with no sign. Any other property is a literal, a
/// name or a number, whose sign touches it; `ymin` takes no signed timespan.
#[test]
fn a_property_of_render_takes_a_sign_only_before_its_number() {
    let with = |p: &str| format!("T | render timechart with ({p})");
    for (property, expected) in [
        ("title=1", true),
        ("title=(1)", true),
        ("title=a.b", true),
        ("title=['a']", true),
        ("title=toscalar(1)", true),
        ("xmin=-1", true),
        ("xmin=+1.5", true),
        ("xmin=-1d", true),
        ("xmin=1d", true),
        ("xmin=true", true),
        ("xmin=datetime(2020-01-01)", true),
        ("xmin=dynamic([1])", true),
        ("xmin=typeof(int)", true),
        ("ymin=-1", true),
        ("ymin=1d", true),
        ("xcolumn=['a b']", true),
        ("title=-1", false),
        ("title=+1", false),
        ("xtitle=-1", false),
        ("ytitle=-1", false),
        ("xmin=- 1", false),
        ("xmin=-(1)", false),
        ("xmin=-a", false),
        ("xmin=-1['b']", false),
        ("xmin=-1 .b", false),
        ("xmin=-1 [0]", false),
        ("xmin=(1)", false),
        ("xmin=a.b", false),
        ("xmin=a[0]", false),
        ("xmin=now()", false),
        ("xmin=toscalar(1)", false),
        ("xmin=['f'](1)", false),
        ("xmin=kind", false),
        ("ymin=-1d", false),
        ("ymax=-1d", false),
    ] {
        all(&[&with(property)], expected);
    }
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

//! The edges of the operators on rows, as `crate::grammar` states them: an
//! optional part that is required, a required one that is left out, a list of
//! words one short, a separator dropped. The proof holds the parser to the
//! grammar; these hold the grammar to Kusto, whose verdict (12.4.1) each
//! query below has, but where the test says otherwise.

use opentide_kql::inspect::tree_kinds;

fn parses(query: &str) -> bool {
    !tree_kinds(query).0
}

fn all(queries: &[&str], expected: bool) {
    for query in queries {
        assert_eq!(parses(query), expected, "{query}");
    }
}

#[test]
fn a_list_of_an_operator_is_not_empty_and_has_no_trailing_comma() {
    all(
        &[
            "T | extend a=1",
            "T | extend a=1, b",
            "T | order by a, b desc",
            "T | top 5 by a desc nulls last",
            "T | distinct *",
            "T | distinct a, *",
            "T | distinct *, a",
        ],
        true,
    );
    all(
        &[
            "T | extend",
            "T | extend a=1,",
            "T | sort by",
            "T | sort by a,",
            "T | sort a",
            "T | distinct",
            "T | distinct * = 1",
        ],
        false,
    );
}

#[test]
fn a_count_of_rows_is_one_expression() {
    all(
        &[
            "T | take -1",
            "T | limit 1+1",
            "T | take hint.strategy=shuffle 5",
            "T | sample 5",
            "T | sample hint.strategy=shuffle 5",
            "T | sample-distinct 5 of x",
            "T | top-hitters 5 of x",
            "T | top-hitters 5 of x by y",
        ],
        true,
    );
    all(
        &[
            "T | take",
            "T | take 1 2",
            "T | take hint.x=1 5",
            "T | sample",
            "T | top 5",
            "T | top 5 a",
            "T | top by a",
            "T | top 5 by a, b",
            "T | sample-distinct 5 x",
            "T | sample-distinct 5 of",
            "T | top-hitters 5",
            "T | top-hitters 5 x",
            "T | top-hitters 5 of x by",
            "T | top-hitters hint.strategy=shuffle 5 of x",
        ],
        false,
    );
}

#[test]
fn count_as_takes_a_bare_word_that_is_no_keyword() {
    all(&["T | count", "T | count as Total"], true);
    all(
        &[
            "T | count Total",
            "T | count as",
            "T | count as where",
            "T | count as kind",
            "T | count as with_source",
            "T | count as bool",
            "T | count as guid",
            "T | count as has",
            "T | count as ['a b']",
        ],
        false,
    );
}

#[test]
fn summarize_may_leave_out_its_aggregates_and_its_keys() {
    all(
        &[
            "T | summarize",
            "T | summarize by a",
            "T | summarize count() by a, b",
            "T | summarize hint.strategy=shuffle",
            "T | summarize hint.strategy=shuffle by a",
        ],
        true,
    );
    all(
        &[
            "T | summarize by",
            "T | summarize count() by",
            "T | summarize count(),",
            "T | summarize *",
        ],
        false,
    );
}

#[test]
fn serialize_reads_an_option_of_any_operator_before_its_columns() {
    // Each word Kusto takes there. One that was left out would read as a
    // column that is assigned to.
    for word in [
        "__crossCluster",
        "__crossDB",
        "__id",
        "__isFuzzy",
        "__noWithSource",
        "__packedColumn",
        "__sourceColumnIndex",
        "bagexpansion",
        "cycles",
        "decodeblocks",
        "expandoutput",
        "force_remote",
        "isfuzzy",
        "kind",
        "with_itemindex",
        "with_match_id",
        "with_source",
        "with_step_name",
        "withsource",
    ] {
        let (error, kinds, tree) = tree_kinds(&format!("T | serialize {word}=x a"));
        assert!(
            !error && kinds.contains("operator_option"),
            "{word}\n{tree}"
        );
    }
    let (error, kinds, tree) = tree_kinds("T | serialize foo=1, b");
    assert!(!error && kinds.contains("assignment"), "{tree}");
    assert!(!kinds.contains("operator_option"), "{tree}");
    all(
        &[
            "T | serialize",
            "T | serialize kind=1",
            "T | serialize kind=1 isfuzzy=true",
            "T | serialize a=1, b",
        ],
        true,
    );
    all(&["T | serialize *", "T | serialize kind=1, a"], false);
}

#[test]
fn as_takes_one_hint_and_a_name() {
    all(
        &[
            "T | as T2",
            "T | as ['a']",
            "T | as hint.materialized=true T2",
        ],
        true,
    );
    all(
        &[
            "T | as",
            "T | as where",
            "T | as kind",
            "T | as hint.materialized=true",
            "T | as hint.materialized T2",
        ],
        false,
    );
    // Kusto takes any hint here, and we take one: an open difference.
    all(&["T | as hint.strategy=shuffle T2"], false);
}

#[test]
fn evaluate_takes_a_call_and_the_columns_it_returns() {
    all(
        &[
            "T | evaluate bag_unpack(x)",
            "T | evaluate hint.distribution=per_node f()",
            "T | evaluate ['f']()",
            "T | evaluate bag_unpack(x) : ()",
            "T | evaluate bag_unpack(x) : (a:int,)",
            "T | evaluate bag_unpack(x) : (*)",
            "T | evaluate bag_unpack(x) : (*,)",
            "T | evaluate bag_unpack(x) : (*, a:int)",
            "T | evaluate bag_unpack(x) : (* a:int)",
        ],
        true,
    );
    all(
        &[
            "T | evaluate x",
            "T | evaluate where(1)",
            "T | evaluate bag_unpack(x) :",
            "T | evaluate bag_unpack(x) (*)",
            "T | evaluate bag_unpack(x) : (a:int",
        ],
        false,
    );
}

#[test]
fn invoke_takes_calls_joined_by_dots_and_nothing_else() {
    all(
        &[
            "T | invoke f()",
            "T | invoke ['f']()",
            "T | invoke f(1).g()",
            "T | invoke database(\"d\").f()",
            "T | invoke database(\"d\").['f'](1)",
        ],
        true,
    );
    all(
        &[
            "T | invoke f",
            "T | invoke f() + 1",
            "T | invoke f()[0]",
            "T | invoke f().g",
            "T | invoke f().g[0]",
            "T | invoke f(), g()",
            // One token, a literal.
            "T | invoke bool(x)",
            "T | invoke guid(x)",
            "T | invoke long(x)",
            "T | invoke where(x)",
            "T | invoke toscalar(x)",
            "T | invoke dynamic(x)",
            "T | invoke materialize(x)",
        ],
        false,
    );
}

#[test]
fn getschema_takes_one_option_and_consume_any_number() {
    all(
        &[
            "T | getschema",
            "T | getschema kind=csl",
            "T | getschema kind=['a']",
            "T | consume",
            "T | consume decodeblocks=true",
            "T | consume decodeblocks=true hint.strategy=shuffle",
        ],
        true,
    );
    all(
        &[
            "T | getschema foo=1",
            "T | getschema kind=csl kind=csl",
            "T | consume decodeblocks",
            "T | consume decodeblocks=true, decodeblocks=false",
        ],
        false,
    );
    // Kusto takes `kind` here too: an open difference.
    all(&["T | consume kind=1"], false);
}

#[test]
fn a_word_that_names_no_operator_is_read_with_its_expression() {
    // Kusto refuses the word, and the analysis reports it (`kql_unknown_operator`
    // or its like): the parser reads it, so that nothing after it is noise.
    all(&["T | foo", "T | foo 1", "T | foo a", "T | print 1"], true);
    all(&["T | foo 1, 2", "T | foo a=1", "T | print"], false);
}

#[test]
fn the_project_family_takes_lists_of_its_own_items() {
    all(
        &[
            "T | project a, b=c",
            "T | project-away a, *Id",
            "T | project-keep a*, b",
            "T | project-reorder a desc, * asc, b granny-asc, c granny-desc",
            "T | project-rename a=b, c=d",
            "T | where a",
            "T | filter a",
        ],
        true,
    );
    all(
        &[
            "T | project a,",
            "T | project-away a,",
            "T | project-keep a b",
            "T | project-away a desc",
            "T | project-reorder a,",
            "T | project-rename a=b,",
            "T | where a, b",
        ],
        false,
    );
    // Kusto takes these: open differences.
    all(
        &[
            "T | project",
            "T | project-away",
            "T | project-reorder",
            "T | project-rename a",
            "T | project-rename a=1",
        ],
        false,
    );
}

#[test]
fn hints_are_optional_and_stand_before_what_the_operator_takes() {
    all(
        &[
            "T | sort hint.strategy=shuffle by a",
            "T | top hint.strategy=shuffle 5 by a",
            "T | take hint.strategy=shuffle hint.remote=left 5",
            "T | distinct hint.strategy=shuffle a",
            "T | sample-distinct hint.strategy=shuffle 5 of x",
            "T | as hint.materialized=true hint.materialized=false T2",
        ],
        true,
    );
    all(
        &[
            "T | sort by hint.strategy=shuffle a",
            "T | top 5 hint.strategy=shuffle by a",
            "T | distinct hint.strategy=shuffle",
            "T | sample hint.strategy=shuffle",
            "T | summarize by a hint.strategy=shuffle",
        ],
        false,
    );
}

#[test]
fn invoke_follows_any_number_of_dots() {
    all(&["T | invoke f().g().h()"], true);
    all(
        &[
            "T | invoke f().g().h",
            "T | invoke f() == 1",
            "T | invoke f() in (1)",
        ],
        false,
    );
    // Kusto takes `null` as a function's name: an open difference.
    all(&["T | invoke null(x)"], false);
}

#[test]
fn where_we_and_kusto_still_differ_on_rows() {
    // Kusto takes these, and we refuse them.
    all(
        &[
            "T | count as matches",
            "T | count as not",
            "T | serialize hint.strategy=shuffle",
            "T | print x=1",
        ],
        false,
    );
}

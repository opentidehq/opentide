//! Kusto: what an unnamed column is called, and what `dcount()` reads as its accuracy.

use opentide_kql::Dialect;
use opentide_lower::kql::lower;

/// The module of a query that is lowered without giving up.
fn module(query: &str) -> String {
    let lowered = lower(query, Dialect::Sentinel).unwrap_or_else(|e| panic!("{query}: {e}"));
    assert_eq!(lowered.gave_up, None, "{query}");
    lowered.module.write()
}

/// The accuracy of `dcount()` is a number or the name of one; anything else is read by nobody, so the
/// call is a box. A number in parentheses is an expression, and not a literal.
#[test]
fn the_accuracy_of_dcount_is_a_literal_or_a_name() {
    let boxed = |accuracy: &str| {
        module(&format!("T | summarize dcount(a, {accuracy})")).contains("\"box\":\"dcount\"")
    };
    assert!(!boxed("2"));
    assert!(boxed("(2)"));
}

/// A column that has no name of its own is named for what it is made of: an index of a literal key,
/// or the literal that a function asks for.
#[test]
fn an_unnamed_column_is_named_for_its_literal() {
    let made = module("T | project a['b']");
    assert!(made.contains("\"set\":[[\"a_b\","), "{made}");
    let made = module("T | project column_ifexists('x', 1)");
    assert!(made.contains("\"set\":[[\"x\","), "{made}");
}

/// `count` `let`s, each of a number.
fn lets(count: usize) -> String {
    let each: Vec<String> = (0..count).map(|k| format!("let a{k} = {k};\n")).collect();
    each.concat()
}

/// Whether the whole query is one box, for what its names stand for.
fn is_one_box(query: &str) -> bool {
    module_of_any(query).contains("\"box\":\"kql\"")
}

/// The module of a query, however it was lowered.
fn module_of_any(query: &str) -> String {
    let lowered = lower(query, Dialect::Sentinel).unwrap_or_else(|e| panic!("{e}"));
    lowered.module.write()
}

/// Each `let` looks for itself among those of the query: one part for each, and one more for each
/// eight that it is looked for among. A query that makes two million parts is one box: 3999 `let`s
/// make 1,999,500 and 4000 make 2,004,000.
#[test]
fn each_let_is_counted_by_the_number_that_it_is_looked_for_among() {
    assert!(!is_one_box(&(lets(3999) + "print 1")));
    assert!(is_one_box(&(lets(4000) + "print 1")));
}

/// Each `let` that a box names is nine parts more, and one for each eight `let`s that were looked
/// through for it, beside one for each 64 bytes of its text, of which these have none. With all of
/// them in one box, 2808 `let`s make 1,999,296 parts and 2809 make 2,000,008.
#[test]
fn the_lets_that_a_box_names_are_counted_by_their_number_and_their_text() {
    let named = |count: usize| {
        let names: Vec<String> = (0..count).map(|k| format!("a{k}")).collect();
        format!("{}T | evaluate foo('{}')", lets(count), names.join(" "))
    };
    assert!(!is_one_box(&named(2808)));
    assert!(is_one_box(&named(2809)));
}

/// How many of its rows a query keeps, where the query says it or a `let` does. Of any other
/// count the stage is a box: Kusto takes `take -1` for no rows and `take 5000000000` for all,
/// and neither is a count that a `keep` can have.
#[test]
fn a_count_that_the_query_writes_is_kept_and_any_other_is_a_box() {
    for query in [
        "T | take 2",
        "T | limit 2",
        "T | sample 2",
        "let n = 2; T | take n",
    ] {
        let made = module(query);
        assert!(
            made.contains("\"node\":\"keep\"") && made.contains("\"n\":2"),
            "{made}"
        );
    }
    for query in [
        "T | take 1 + 1",
        "T | take -1",
        "T | take 5000000000",
        "T | top -1 by a",
        "T | top 1 + 1 by a",
    ] {
        let made = module(query);
        assert!(
            made.contains("\"node\":\"box\"") && !made.contains("\"node\":\"keep\""),
            "{made}"
        );
    }
}

/// `top` keeps the first rows by a column of its own, which goes again: nothing after it reads
/// the order. Where the query does not say, a null is last down and first up.
#[test]
fn a_top_keeps_rows_by_a_key_that_goes_again() {
    for (by, dir, missing) in [
        ("a", "desc", "last"),
        ("a asc", "asc", "first"),
        ("a asc nulls last", "asc", "last"),
        ("a nulls first", "desc", "first"),
    ] {
        let made = module(&format!("T | top 2 by {by}"));
        let order = format!("\"dir\":\"{dir}\",\"missing\":\"{missing}\"");
        assert!(made.contains(&order), "{by}: {made}");
        assert!(made.contains("\"n\":2"), "{by}: {made}");
        assert!(made.contains("\"drop\":[\"order::1\"]"), "{by}: {made}");
    }
    // A later stage that reads the order goes by the same key.
    let made = module("T | top 2 by a | take 1");
    let by_the_key = "\"order\":[{\"by\":{\"field\":\"order::1\"}";
    assert_eq!(made.matches(by_the_key).count(), 2, "{made}");
}

/// A sort that nothing reads after it is no part of the module; a `take` reads it.
#[test]
fn a_sort_is_left_out_where_nothing_reads_it() {
    assert!(!module("T | sort by a | where b == 1").contains("order::"));
    assert!(module("T | sort by a | take 3").contains("order::1"));
    assert!(module("T | sort by a | extend c = prev(a)").contains("order::1"));
}

/// The rows so far have a plan of their own where a later part reads their name.
#[test]
fn rows_with_a_name_that_is_read_are_a_plan_of_their_own() {
    let made = module("T | as X | union X");
    assert_eq!(
        made.matches("{\"node\":\"ref\",\"plan\":\"as::X::1\"}")
            .count(),
        2,
        "{made}"
    );
    assert!(!module("T | as X").contains("as::X"));
}

/// `distinct` is a group by the columns it lists, or by all where they are known.
#[test]
fn a_distinct_is_a_group_by_its_columns() {
    let made = module("SigninLogs | distinct AppId, UserId");
    let keys = "\"keys\":[[\"AppId\",{\"field\":\"AppId\"}],[\"UserId\",{\"field\":\"UserId\"}]],\"missing_key\":\"same\",\"aggs\":[]";
    assert!(made.contains(keys), "{made}");
    let made = module("SigninLogs | project AppId, UserId | distinct *");
    assert!(made.contains(keys), "{made}");
    assert!(module("T | distinct *").contains("\"box\":\"distinct\""));
}

/// `summarize` is a group by its keys, whose rows it counts. Without a key there is one row, also
/// of no rows.
#[test]
fn a_summarize_is_a_group_by_its_keys() {
    let made = module("SigninLogs | summarize count() by AppId, who = tolower(UserId)");
    for part in ["\"keys\":[[\"AppId\",{\"field\":\"AppId\"", "[\"who\",{"] {
        assert!(made.contains(part), "{part}: {made}");
    }
    assert!(made.contains("\"missing_key\":\"same\""), "{made}");
    assert!(made.contains("\"name\":\"count_\""), "{made}");
    assert!(!made.contains("on_empty"), "{made}");
    let made = module("SigninLogs | summarize n = count()");
    assert!(made.contains("\"name\":\"n\""), "{made}");
    assert!(made.contains("\"on_empty\":\"row\""), "{made}");
}

/// `countif` counts the rows that its test is true of, and no other aggregate has the test.
#[test]
fn a_countif_counts_where_its_test_is_true() {
    let made =
        module("SigninLogs | summarize all = count(), bad = countif(AppId == 'a') by UserId");
    let bad = made.find("\"name\":\"bad\"").expect("a column");
    let (all, bad) = made.split_at(bad);
    assert!(!all.contains("\"where\""), "{all}");
    assert!(
        bad.contains("\"agg\":\"count\"") && bad.contains("\"where\""),
        "{bad}"
    );
    // Of more than its test it is a box, as Kusto refuses it.
    assert!(module("T | summarize n = countif(a == 1, 2)").contains("\"box\""));
}

/// Each of these aggregates is one of the module's, with its test and its limit, and who says so.
#[test]
fn an_aggregate_has_its_value_its_test_and_its_limit() {
    let aggs = |asked: &str| {
        let made = module(&format!("SigninLogs | summarize x = {asked}"));
        let (_, aggs) = made.split_once("\"aggs\":").expect("a group");
        aggs.to_owned()
    };
    for (asked, parts) in [
        (
            "dcount(AppId)",
            &["\"agg\":\"distinct\"", "\"typical\":0.8"][..],
        ),
        ("count_distinct(AppId)", &["\"agg\":\"distinct\""]),
        (
            "make_set_if(AppId, UserId == 'a', 5)",
            &[
                "\"agg\":\"set\"",
                "\"max\":5,",
                "\"where\":{\"test\":{\"field\":\"UserId\"",
            ],
        ),
        (
            "make_list(AppId)",
            &[
                "\"agg\":\"list\"",
                "\"max\":{\"value\":1048576,\"from\":\"default\"}",
            ],
        ),
        (
            "makelist(AppId)",
            &[
                "\"agg\":\"list\"",
                "\"max\":{\"value\":128,\"from\":\"default\"}",
            ],
        ),
        (
            "makeset(AppId)",
            &[
                "\"agg\":\"set\"",
                "\"max\":{\"value\":128,\"from\":\"default\"}",
            ],
        ),
        (
            "sumif(DurationMs, UserId == 'a')",
            &[
                "\"agg\":\"sum\"",
                "\"empty\":0",
                "\"where\":{\"test\":{\"field\":\"UserId\"",
            ],
        ),
        (
            "max(TimeGenerated)",
            &["\"agg\":\"max\"", "\"field\":\"TimeGenerated\""],
        ),
    ] {
        let made = aggs(asked);
        for part in parts {
            assert!(made.contains(part), "{asked}: {part}: {made}");
        }
    }
    assert!(!aggs("count_distinct(AppId)").contains("estimate"));
}

/// Of a key, the least of no text is the empty text, which the stage makes after its group. It reads the
/// least from an aggregate of its own, last in the group, that no one sees.
#[test]
fn the_least_text_is_made_after_the_group() {
    let made = module("SigninLogs | summarize x = min(AppId), n = count() by UserId");
    let (n, hidden) = (
        made.find("\"name\":\"n\""),
        made.find("\"name\":\"agg::1\""),
    );
    assert!(n.is_some() && n < hidden, "{made}");
    for part in [
        "\"set\":[[\"x\",{\"call\":\"coalesce\",\"args\":[{\"field\":\"agg::1\"},{\"const\":\"\"}],\"at\":[27,37]}]]",
        "\"drop\":[\"agg::1\"]",
    ] {
        assert!(made.contains(part), "{part}: {made}");
    }
}

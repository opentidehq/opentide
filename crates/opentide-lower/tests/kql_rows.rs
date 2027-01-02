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

/// `parse-kv` writes only the columns that it declares, so a table whose columns are all known
/// stays so, and `distinct *` after it is still a group.
#[test]
fn a_parse_kv_of_a_closed_table_leaves_it_closed() {
    let made = module("SigninLogs | project AppId | parse-kv AppId as (k:string) | distinct *");
    assert!(made.contains("\"box\":\"parse-kv\""), "{made}");
    assert!(!made.contains("\"box\":\"distinct\""), "{made}");
    assert!(made.contains("[\"k\",{\"field\":\"k\"}]"), "{made}");
}

/// A `datatable` is the rows that it writes, as Kusto takes them: whole rows of columns that each
/// have a name of their own, or nothing at all. It refuses any other, so that is a box.
#[test]
fn a_datatable_is_whole_rows_of_columns_with_a_name_each() {
    let made = module(r#"datatable(a: string, b: real)["x", 1, "", 2]"#);
    assert!(made.contains(r#""columns":["a","b"]"#), "{made}");
    assert!(!made.contains("\"box\""), "{made}");
    assert!(!module("datatable()[]").contains("\"box\""));
    assert!(!module("datatable(a: long)[]").contains("\"box\""));
    for refused in [
        r#"datatable(a: string, b: long)["x", 1, "y"]"#,
        r#"datatable(a: string, a: long)["x", 1]"#,
        "datatable()[1]",
    ] {
        let made = module(refused);
        assert!(made.contains("\"box\":\"datatable\""), "{refused}: {made}");
    }
}

/// A `union` is the rows of each of its tables, each text that the query names being "" where
/// a table has none.
#[test]
fn a_union_is_the_rows_of_its_tables_with_every_text_there() {
    for query in [
        "SigninLogs | project AppId | union (SigninLogs | project UserId)",
        "union (SigninLogs | project AppId), (SigninLogs | project UserId)",
        "let a = SigninLogs | project AppId; let b = SigninLogs | project UserId; union a, b",
    ] {
        let made = module(query);
        assert_eq!(made.matches("\"node\":\"union\"").count(), 1, "{made}");
        let texts = "\"set\":[[\"AppId\",{\"call\":\"coalesce\",\"args\":[{\"field\":\"AppId\"},{\"const\":\"\"}]}],[\"UserId\",{\"call\":\"coalesce\",\"args\":[{\"field\":\"UserId\"},{\"const\":\"\"}]}]]";
        assert!(made.contains(texts), "{made}");
    }
    assert!(!module("union (SigninLogs | project AppId)").contains("\"node\":\"union\""));
}

/// A column of two types is two, `kind=inner` keeps what every table has, and `withsource`
/// says which table a row is of.
#[test]
fn a_union_of_other_columns_names_them_as_kusto_does() {
    let made = module("SigninLogs | project a = 1 | union (SigninLogs | project a = 'x')");
    assert!(
        made.contains("[\"a_long\",{\"field\":\"a\"}]")
            && made.contains("[\"a_string\",{\"field\":\"a\"}]"),
        "{made}"
    );
    let made = module(
        "SigninLogs | project AppId, a = 1 | union kind=inner withsource=t (SigninLogs | project AppId, b = 2)",
    );
    assert!(made.contains("\"keep\":[\"t\",\"AppId\"]"), "{made}");
    assert!(
        made.contains("[\"t\",{\"const\":\"union_arg0\"}]")
            && made.contains("[\"t\",{\"const\":\"union_arg1\"}]"),
        "{made}"
    );
}

/// A text of a name of two types is "" in the rows of the other table, also where the query
/// writes the name alone; a column of a type that nobody knows adds none.
#[test]
fn a_union_of_a_name_of_two_types_has_its_text_there() {
    let two = "SigninLogs | project a = 1 | union (SigninLogs | project a = 'x')";
    let unknown = format!("{two}, (MyTable_CL | project a)");
    for query in [two, unknown.as_str()] {
        let made = module(query);
        assert!(
            made.contains("[\"a_long\",{\"field\":\"a\"}]")
                && made.contains("[\"a_string\",{\"field\":\"a\"}]")
                && made.contains("[\"a_string\",{\"call\":\"coalesce\",\"args\":[{\"field\":\"a_string\"},{\"const\":\"\"}]}]"),
            "{made}"
        );
    }
}

#[test]
fn a_union_of_one_table_with_kind_inner_keeps_its_columns() {
    let made = module("union kind=inner (SigninLogs | project AppId, UserId)");
    assert!(made.contains("\"keep\":[\"AppId\",\"UserId\"]"), "{made}");
    assert!(!made.contains("\"node\":\"union\""), "{made}");
}

/// `withsource` has the name of a table, or the number of one that has none, in a column before
/// the others. The table before a `union` has the number 0.
#[test]
fn a_union_says_which_table_a_row_is_of() {
    let named = |query: &str| {
        let made = module(query);
        made.split("[\"t\",{\"const\":\"")
            .skip(1)
            .map(|rest| rest.split('"').next().unwrap_or_default().to_owned())
            .collect::<Vec<_>>()
    };
    assert_eq!(
        named("union withsource=t SigninLogs, (SigninLogs | take 1), AuditLogs"),
        ["SigninLogs", "union_arg1", "AuditLogs"]
    );
    assert_eq!(
        named("SigninLogs | union withsource=t AuditLogs, (SigninLogs | take 1)"),
        ["union_arg0", "AuditLogs", "union_arg2"]
    );
}

/// No module says a column with no name, so a `union` that asks for one is a box: over the rows
/// before it, or alone where a query begins with it.
#[test]
fn a_union_that_names_its_tables_in_a_column_of_no_name_is_a_box() {
    let made = module("SigninLogs | project AppId | union withsource='' SigninLogs");
    assert!(made.contains("\"box\":\"union\""), "{made}");
    assert!(!made.contains("\"node\":\"union\""), "{made}");
    assert_eq!(made.matches("\"node\":\"source\"").count(), 1, "{made}");
    let made = module("union withsource='' SigninLogs");
    assert!(made.contains("\"box\":\"union\""), "{made}");
    assert_eq!(made.matches("\"node\":\"source\"").count(), 0, "{made}");
}

/// A `union` keeps a column under the name it has in each table, one with a `.` or a `$` too,
/// which a module writes twice.
#[test]
fn a_union_keeps_a_column_of_an_odd_name() {
    let made = module(
        "SigninLogs | project ['a.b'] = AppId | union (SigninLogs | project ['a.b'] = AppId) | where ['a.b'] == 'x'",
    );
    assert!(
        made.contains("[\"a.b\",{\"field\":\"") && made.contains("{\"field\":\"a.b\"}"),
        "{made}"
    );
    let made = module(
        "SigninLogs | project ['$a'] = AppId | union (SigninLogs | project ['$a'] = AppId) | where ['$a'] == 'x'",
    );
    assert_eq!(
        made.matches("\"set\":[[\"$$a\",{\"field\":\"AppId\"")
            .count(),
        2,
        "{made}"
    );
    assert!(made.contains("\"test\":{\"field\":\"$$a\""), "{made}");
}

/// A `join` that keeps the rows of one side reads the other for its keys alone. The side that is
/// kept is the module's left one.
#[test]
fn a_join_keeps_the_rows_of_the_side_that_its_kind_says() {
    let of = |kind: &str| {
        module(&format!(
            "SigninLogs | project a = AppId | join kind={kind} (AuditLogs | project b = OperationName) on $left.a == $right.b"
        ))
    };
    for (kind, word, on) in [
        ("leftsemi", "semi", "[{\"field\":\"a\"},{\"field\":\"b\"}]"),
        ("rightsemi", "semi", "[{\"field\":\"b\"},{\"field\":\"a\"}]"),
        ("leftanti", "anti", "[{\"field\":\"a\"},{\"field\":\"b\"}]"),
        ("anti", "anti", "[{\"field\":\"a\"},{\"field\":\"b\"}]"),
        (
            "leftantisemi",
            "anti",
            "[{\"field\":\"a\"},{\"field\":\"b\"}]",
        ),
        ("rightanti", "anti", "[{\"field\":\"b\"},{\"field\":\"a\"}]"),
        (
            "rightantisemi",
            "anti",
            "[{\"field\":\"b\"},{\"field\":\"a\"}]",
        ),
    ] {
        let made = of(kind);
        assert!(
            made.contains(&format!("\"kind\":\"{word}\"")),
            "{kind}: {made}"
        );
        assert!(made.contains(&format!("\"on\":[{on}]")), "{kind}: {made}");
    }
}

/// A `join` whose `on` compares other than by equality is a box over both sides.
#[test]
fn a_join_that_pairs_no_columns_is_a_box() {
    let made = module(
        "SigninLogs | project a = AppId | join kind=leftsemi (AuditLogs) on $left.a > $right.b",
    );
    assert!(made.contains("\"box\":\"join\""), "{made}");
    assert_eq!(made.matches("\"node\":\"source\"").count(), 2, "{made}");
}

/// The table of a `let` is made once and read by its name wherever the query names it.
#[test]
fn a_let_that_is_read_twice_is_one_plan() {
    let made = module("let a = SigninLogs | project AppId; a | where AppId == 'x' | union a");
    assert_eq!(
        made.matches("{\"node\":\"ref\",\"plan\":\"let::a\"")
            .count(),
        2,
        "{made}"
    );
    assert_eq!(made.matches("\"node\":\"source\"").count(), 1, "{made}");
}

/// The table of a `materialize` is made once too, wherever its name is read.
#[test]
fn a_materialize_that_is_read_twice_is_one_plan() {
    let made =
        module("let a = materialize(SigninLogs | project AppId); a | where AppId == 'x' | union a");
    let reads = |plan: &str| made.matches(&format!("\"plan\":\"{plan}\"")).count();
    assert_eq!((reads("let::a"), reads("materialize::1")), (2, 1), "{made}");
    assert_eq!(made.matches("\"node\":\"source\"").count(), 1, "{made}");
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

/// Of a key, the least of no text is the empty text, and the aggregate says so itself.
#[test]
fn the_least_text_is_made_by_the_group_alone() {
    let made = module("SigninLogs | summarize x = min(AppId), n = count() by UserId");
    let least = r#"{"name":"x","agg":"min","of":{"call":"coalesce","args":[{"field":"AppId","at":[31,36]}],"empty":true},"empty":"""#;
    assert!(made.contains(least), "{made}");
    assert!(!made.contains("agg::"), "{made}");
    assert!(!made.contains(r#"[["x","#), "{made}");
}

/// `mv-expand` makes a row of each element of its lists, side by side, under the names that the
/// query gives them. A row whose list is null stays, and one whose list is empty goes.
#[test]
fn an_expand_reads_its_lists_by_their_columns() {
    let made = module(
        "SigninLogs | mv-expand with_itemindex=i p = ConditionalAccessPolicies, DeviceDetail",
    );
    assert!(
        made.contains(
            "\"columns\":[[\"ConditionalAccessPolicies\",\"p\"],[\"DeviceDetail\",\"DeviceDetail\"]],\"index\":\"i\",\"missing\":\"keep\",\"empty\":\"drop\",\"maps\":\"entries\""
        ),
        "{made}"
    );
    assert!(!made.contains("\"node\":\"map\""), "{made}");
}

/// A column set to another as the row has it has the lists itself, and is spread from its own
/// value.
#[test]
fn an_expand_of_a_copy_reads_the_lists_that_the_copy_has() {
    for copy in [
        "extend b = ConditionalAccessPolicies",
        "project b = ConditionalAccessPolicies, ConditionalAccessPolicies",
    ] {
        let made = module(&format!("SigninLogs | {copy} | mv-expand b"));
        assert!(
            made.contains(r#"["b",{"held":"ConditionalAccessPolicies""#),
            "{made}"
        );
        assert!(made.contains(r#""columns":[["b","b"]]"#), "{made}");
    }
}

/// An element that is asked as a type is made that after its row is there, by the profile's row
/// of the type, and as any type it stays what it is.
#[test]
fn an_expand_makes_its_elements_the_types_that_are_asked() {
    let made = module(
        "SigninLogs | mv-expand ConditionalAccessPolicies to typeof(long), DeviceDetail to typeof(dynamic)",
    );
    let (_, after) = made
        .split_once("\"maps\":\"entries\"")
        .expect("an `expand`");
    assert!(
        after.contains("\"set\":[[\"ConditionalAccessPolicies\",{"),
        "{made}"
    );
    assert!(!after.contains("[\"DeviceDetail\""), "{made}");
}

/// A `range` of a few points is written out; one of more than 10,000 is a box.
#[test]
fn a_range_of_few_points_is_written_out() {
    let boxed = |range: &str| module(range).contains("\"box\":\"range\"");
    assert!(!boxed("range x from 1 to 10000 step 1"));
    assert!(boxed("range x from 1 to 10001 step 1"));
    assert!(boxed(
        "range x from -9223372036854775807 to 9223372036854775807 step 1"
    ));
    assert!(boxed("range x from 1 to 5 step 0"));
    assert!(!boxed("range x from 5 to -9223372036854775807 step 1"));
}

/// An aggregate that no name is given has Kusto's: its own and its argument's, as measured.
#[test]
fn an_aggregate_with_no_name_has_the_one_that_kusto_gives_it() {
    let made = module(
        "SigninLogs | summarize count(), dcount(AppId), make_set(AppId), countif(AppId == 'a'), max(TimeGenerated) by UserId",
    );
    for name in [
        "count_",
        "dcount_AppId",
        "set_AppId",
        "countif_",
        "max_TimeGenerated",
    ] {
        assert!(
            made.contains(&format!(r#"{{"name":"{name}","agg":"#)),
            "{name}: {made}"
        );
    }
    assert!(!made.contains("agg::"), "{made}");
}

/// The mean of no number is NaN, which no constant writes: a box says so, and never a number. A
/// mean of times is null there, and needs none.
#[test]
fn the_mean_of_no_number_is_a_box_that_says_so() {
    let made = module("SigninLogs | summarize x = avg(strlen(AppId)) by UserId");
    let says = r#"{"field":"x"},"op":"eq","values":[{"const":"nothing"}]"#;
    assert!(made.contains(says), "{made}");
    assert!(made.contains(r#""box":"the mean of no value""#), "{made}");
    let times = module("SigninLogs | summarize x = avg(TimeGenerated) by UserId");
    assert!(!times.contains("the mean of no value"), "{times}");
}

/// The row that `arg_max(t, *)` and `arg_min(t, *)` pick has the keys first, then the column it
/// is picked by, then the others as the table has them: `distinct *` groups by them in turn.
#[test]
fn a_picked_row_has_its_keys_and_its_value_first() {
    let table = "datatable(b:long,a:string,c:long,t:long)[1,'x',10,5]";
    for agg in ["arg_max", "arg_min"] {
        let made = module(&format!(
            "{table} | summarize {agg}(t, *) by a | distinct *"
        ));
        let (_, keys) = made.split_once("\"node\":\"keep\"").expect("a keep");
        let (_, keys) = keys.split_once("\"keys\":").expect("a group");
        let at: Vec<usize> = ["a", "t", "b", "c"]
            .iter()
            .map(|name| keys.find(&format!("[\"{name}\",")).expect("a key"))
            .collect();
        assert!(at.is_sorted(), "{made}");
    }
}

/// Of a table whose columns are not all known, `*` gives what nobody names as it is. A column that
/// is given under another name goes, and so does a key's: `*` leaves it out.
#[test]
fn a_star_over_unknown_columns_lets_go_what_has_another_name() {
    for (query, set, drop) in [
        (
            "T | summarize arg_max(b, y=c, *) by z=a",
            &["z", "y"][..],
            r#""drop":["a","c"]"#,
        ),
        (
            "T | summarize arg_min(y=b, *) by a",
            &["y"],
            r#""drop":["b"]"#,
        ),
        (
            "T | summarize n=count(), take_any(*) by z=a",
            &["z", "n"],
            r#""drop":["agg::1","a"]"#,
        ),
    ] {
        let made = module(query);
        assert!(!made.contains("\"box\""), "{query}: {made}");
        assert!(made.contains(drop), "{query}: {made}");
        for name in set {
            assert!(made.contains(&format!("[\"{name}\",{{")), "{query}: {made}");
        }
    }
    // A column that is named again after `*` is among those of the table: nothing is set or goes.
    for again in [
        "arg_max(b, *, y=c)",
        "arg_max(b, *, c, *)",
        "take_any(*, y=c)",
    ] {
        let made = module(&format!("T | summarize {again} by a"));
        assert!(
            !made.contains("\"set\"") && !made.contains("\"drop\"") && !made.contains("\"box\""),
            "{again}: {made}"
        );
    }
    // Beside `*` a column is given once, under the first of its names.
    let once = module("T | summarize arg_max(b, y=b, *) by a");
    assert!(
        !once.contains("\"y\"") && !once.contains("\"drop\""),
        "{once}"
    );
}

/// What Kusto refuses, and what of a table of unknown columns nobody can tell, is a box.
#[test]
fn a_picked_row_that_cannot_be_told_is_a_box() {
    for query in [
        "T | summarize a=arg_max(b, *) by a",
        "T | summarize (m, m)=arg_max(b, *) by a",
        "T | summarize arg_max(*, b) by a",
        "T | summarize arg_max(b, *), arg_min(b, *) by a",
        "T | summarize arg_max(b, *)",
        "datatable(a:string,b:long)['x',1] | summarize (m, n)=arg_max(b, *) by a",
        // Which column a name goes to, and the place that a name is made of, are not known.
        "T | extend z=1 | summarize m=take_any(*) by a",
        "T | extend z=1 | summarize (m, n)=arg_max(b, *) by a",
        "T | summarize (m, n)=arg_max(b, *, y=c*2) by a",
        "T | summarize arg_max(b, *, c*2) by a",
    ] {
        let made = module(query);
        assert!(made.contains("\"box\":\"summarize\""), "{query}: {made}");
    }
}

/// Kusto orders no `guid`: it refuses one as what an aggregate compares, and gives one beside it.
#[test]
fn no_aggregate_compares_a_guid() {
    let boxed = |call: &str, name: &str| {
        let table = "datatable(k:long,x:guid)[]";
        module(&format!("{table} | summarize {call} by k")).contains(&format!("\"box\":\"{name}\""))
    };
    assert!(boxed("max(x)", "max"));
    assert!(boxed("min(x)", "min"));
    assert!(boxed("maxif(x, k > 0)", "max"));
    assert!(boxed("arg_max(x, k)", "arg_max"));
    assert!(boxed("arg_min(x, *)", "summarize"));
    assert!(!boxed("arg_max(tostring(x), x)", "arg_max"));
    assert!(!boxed("take_any(x)", "take_any"));
}

/// An `mv-apply` that ends in a `project` of new names sets them in one `map`, which drops the
/// list.
#[test]
fn an_apply_that_ends_in_a_project_sets_and_drops_in_one_map() {
    let made =
        module("datatable(l:dynamic)[] | mv-apply x = l on (where x.a == 1 | project b = x.c)");
    assert!(made.contains(r#""drop":["x"]"#), "{made}");
    assert!(made.contains(r#""set":[["b","#), "{made}");
}

/// Each list of an `mv-expand` is read of the row as it came: a type is that of the elements,
/// so the text of a list is not that of a text.
#[test]
fn an_expand_reads_every_list_before_it_types_one() {
    let made = module(
        "SigninLogs | mv-expand ConditionalAccessPolicies to typeof(string), b = split(strcat(ConditionalAccessPolicies, \"\"), \",\")",
    );
    let applied = module(
        "SigninLogs | mv-apply ConditionalAccessPolicies to typeof(string), b = split(strcat(ConditionalAccessPolicies, \"\"), \",\") on (project b)",
    );
    // `mv-apply` names its hidden list for the column, `mv-expand` by its number.
    for (made, second) in [(made, "\"list::2\","), (applied, "\"list::b\",")] {
        let (_, before) = made.split_once(second).expect("the second list");
        let (list, _) = before.split_once("]]").expect("the end of the list");
        assert!(list.contains("\"box\":\"tostring\""), "{made}");
    }
}

/// A list that the query computes has a column of its own until its elements are out. One that
/// may be a column itself is read where it is, so that a list of one in it stays a list.
#[test]
fn a_computed_list_of_an_expand_leaves_no_column_behind() {
    let split = module(r#"T | mv-expand p = split(s, ",") to typeof(string), n = split(s, " ")"#);
    assert!(split.contains(r#""drop":["list::p","list::n"]"#), "{split}");
    let own = module("T | mv-expand p = a");
    assert!(!own.contains("list::"), "{own}");
}

/// `mv-apply` of one column that does not tell a list of one from its element, as one that is
/// computed, sets the list in a column named for it until its elements are out: what
/// `applied_column` makes, whose proof is of it. A column as the source has it is expanded where
/// it is, also after a join (#6078), and so is the element of an `mv-expand`, which stands in its
/// column as it is.
#[test]
fn an_apply_over_one_column_names_its_hidden_list_for_the_column() {
    let stages = "mv-apply n on (where isnotempty(n))";
    let computed = module(&format!("SigninLogs | extend n = 1 + 1 | {stages}"));
    assert!(computed.contains(r#""drop":["list::n"]"#), "{computed}");
    // A computed column is its value, so nothing of it is read as it stands.
    assert!(!computed.contains(r#""held""#), "{computed}");
    let named = "SigninLogs | extend n = 1 + 1 | mv-apply x=n on (where isnotempty(x))";
    let named = module(named);
    assert!(!named.contains(r#""held""#), "{named}");
    let stages =
        "mv-apply ConditionalAccessPolicies on (where isnotempty(ConditionalAccessPolicies))";
    let source = module(&format!("SigninLogs | {stages}"));
    assert!(!source.contains("list::"), "{source}");
    let joined = module(&format!(
        "SigninLogs | join kind=inner (SigninLogs | project CorrelationId) on CorrelationId | {stages}"
    ));
    assert!(!joined.contains("list::"), "{joined}");
    let expanded = module(&format!(
        "SigninLogs | mv-expand ConditionalAccessPolicies | {stages}"
    ));
    assert!(!expanded.contains("list::"), "{expanded}");
}

/// The hidden list of `mv-apply` reads its column at the place where the query writes it, and
/// takes no name that the table has.
#[test]
fn a_hidden_list_keeps_the_place_and_takes_no_column() {
    let computed = "SigninLogs | extend n = 1 + 1";
    let stages = "mv-apply n on (where isnotempty(n))";
    let placed = module(&format!("{computed} | {stages}"));
    let (_, list) = placed.split_once("[\"list::n\",").expect("the hidden list");
    let (list, _) = list.split_once("]]").expect("the end of the list");
    assert!(list.contains(r#"{"field":"n","at":["#), "{placed}");

    let taken = module(&format!("{computed} | extend ['list::n']=1 | {stages}"));
    let hidden = r#""drop":["list::list::n"]"#;
    assert!(taken.contains(hidden), "{taken}");
    assert!(!taken.contains(r#""drop":["list::n"]"#), "{taken}");
}

/// `mv-apply` reads a copy as `mv-expand` does.
#[test]
fn an_apply_over_a_copy_reads_the_lists_that_the_copy_has() {
    let stages = "mv-apply c on (where isnotempty(c))";
    let copy = module(&format!(
        "SigninLogs | extend c = ConditionalAccessPolicies | {stages}"
    ));
    assert!(
        copy.contains(r#"["c",{"held":"ConditionalAccessPolicies""#),
        "{copy}"
    );
    assert!(copy.contains(r#""columns":[["c","c"]]"#), "{copy}");
}

/// A computed list is set in `list::` and its name for a while, and a column of the table that
/// has that name already keeps its value.
#[test]
fn a_computed_list_leaves_a_column_of_that_name_alone() {
    let expand = "mv-expand x = TargetResources[0].modifiedProperties";
    let free = module(&format!("AuditLogs | {expand}"));
    assert!(free.contains(r#""drop":["list::x"]"#), "{free}");
    let taken = module(&format!("AuditLogs | extend ['list::x'] = 1 | {expand}"));
    assert!(taken.contains(r#"[["list::x","#), "{taken}");
    assert!(!taken.contains(r#""drop":["list::x"]"#), "{taken}");
}

/// Where only a limit asks for the number of each element, it is taken away again, and where the
/// query names it, it stays.
#[test]
fn a_limit_of_an_expand_leaves_no_number_behind() {
    // The list of elements that are asked as a type goes with it.
    for (to, drop) in [
        ("", r#""drop":["index::1"]"#),
        (" to typeof(long)", r#""drop":["list::a","index::1"]"#),
    ] {
        let hidden = module(&format!("T | mv-expand a{to} limit 2"));
        assert!(hidden.contains("\"index\":\"index::1\""), "{hidden}");
        assert!(hidden.contains(drop), "{hidden}");
    }
    let named = module("T | mv-expand with_itemindex=i a limit 2");
    assert!(named.contains("\"index\":\"i\""), "{named}");
    assert!(!named.contains("index::1"), "{named}");
    let all = module("T | mv-expand a");
    assert!(!all.contains("index::1"), "{all}");
}

/// A list that is a column by its name shows that the table has it, also where its columns are not
/// known: a later list of the name writes that column again, and no `a1` is made.
#[test]
fn a_list_twice_writes_its_column_twice_in_a_table_of_unknown_columns() {
    let made = module("MyTable_CL | mv-expand a, a");
    assert!(
        made.contains("\"columns\":[[\"a\",\"a\"],[\"a\",\"a\"]]"),
        "{made}"
    );
    let made = module("MyTable_CL | mv-expand x = a, x = b");
    assert!(
        made.contains("\"columns\":[[\"a\",\"x\"],[\"b\",\"x1\"]]"),
        "{made}"
    );
}

/// In a table of unknown columns a name that a list or the number gets for the first time says
/// of no column that the table has it, whatever its ending and whatever reads it later. One that
/// the query reads before, or in a list, does.
/// The number of an `mv-expand` makes way for a column only where the query reads that column of
/// the same rows, and where it is still there.
#[test]
fn only_the_rows_of_an_expand_show_which_columns_it_has() {
    const EXPAND: &str = "mv-expand with_itemindex=k a";
    for (before, number) in [
        ("A_CL | where k > 0", "k1"),
        ("A_CL | where a.k > 0", "k"),
        ("A_CL | where k() > 0", "k"),
        ("A_CL | where k > 0 | project-away k*", "k"),
        ("A_CL | where k > 0 | project-away j*", "k1"),
        ("A_CL | where k > 0 | project-keep j*, a", "k"),
        ("A_CL | where k > 0 | project-keep k*, a", "k1"),
        ("A_CL | where j in (B_CL | where k > 0 | project j)", "k"),
        ("A_CL | where k in (B_CL | project j)", "k1"),
        (
            "A_CL | where k > 0 | join kind=inner (B_CL | project-away k) on id",
            "k1",
        ),
        ("A_CL | join kind=inner (B_CL | where k > 0) on id", "k1"),
        ("A_CL | join kind=leftsemi (B_CL | where k > 0) on id", "k"),
        (
            "A_CL | join kind=leftanti (B_CL) on $left.k == $right.id",
            "k1",
        ),
        (
            "A_CL | join kind=leftanti (B_CL) on $left.id == $right.k",
            "k",
        ),
        ("A_CL | where k > 0 | join kind=rightsemi (B_CL) on id", "k"),
        (
            "A_CL | where k > 0 | lookup (B_CL | project-away k) on id",
            "k1",
        ),
        ("A_CL | where k > 0 | union (B_CL | project-away k)", "k1"),
        ("union (A_CL | where k > 0), B_CL", "k1"),
        ("(A_CL | where k > 0)", "k1"),
        ("let t = A_CL | where k > 0; t", "k1"),
        ("let t = A_CL | where k > 0; let u = t; u", "k1"),
        ("let t = materialize(A_CL | where k > 0); t", "k1"),
        ("let t = () { A_CL | where k > 0 }; t()", "k1"),
        ("let t = A_CL | where k > 0 | project-away k; t", "k"),
        ("let t = B_CL | where k > 0; A_CL", "k"),
        ("let t = B_CL | project-away k; A_CL | where k > 0", "k1"),
        ("let k = 5; A_CL | where j > k", "k"),
        ("A_CL | mv-apply b on (where k > b)", "k1"),
        ("A_CL | where k > 0 | mv-expand b = split(c, \",\")", "k1"),
    ] {
        let lowered = module(&format!("{before} | {EXPAND}"));
        let index = format!("\"index\":\"{number}\"");
        assert!(lowered.contains(&index), "{before}: {lowered}");
    }
    for (query, number) in [
        (
            "A_CL | where k > 0 | project-away k | mv-expand with_itemindex=k x = split(s, \",\")",
            "k",
        ),
        (
            "A_CL | mv-expand with_itemindex=k x = split(k, \",\")",
            "k1",
        ),
        (
            "A_CL | where k > 0 | mv-apply b on (mv-expand with_itemindex=k a)",
            "k1",
        ),
    ] {
        let lowered = module(query);
        let index = format!("\"index\":\"{number}\"");
        assert!(lowered.contains(&index), "{query}: {lowered}");
    }
}

#[test]
fn a_name_that_an_expand_makes_is_no_column_of_a_table_of_unknown_columns() {
    for (query, has) in [
        (
            "mv-expand with_itemindex=n_d x = split(Raw_s, \",\") | where n_d > 0",
            "\"index\":\"n_d\"",
        ),
        (
            "mv-apply with_itemindex=n_d x = split(Raw_s, \",\") on (where n_d == 0)",
            "\"index\":\"n_d\"",
        ),
        (
            "where n_d > 0 | mv-expand with_itemindex=n_d x = split(Raw_s, \",\")",
            "\"index\":\"n_d1\"",
        ),
        (
            "where k > 0 | mv-expand with_itemindex=k a",
            "\"index\":\"k1\"",
        ),
        (
            "where k > 0 | mv-expand with_itemindex=k x = split(Raw_s, \",\")",
            "\"index\":\"k1\"",
        ),
        (
            "where k > 0 | extend a = todynamic(Raw_s) | mv-expand with_itemindex=k a",
            "\"index\":\"k1\"",
        ),
        (
            "where k > 0 | mv-apply with_itemindex=k a on (where k1 == 0)",
            "\"index\":\"k1\"",
        ),
        (
            "where k > 0 | mv-apply with_itemindex=k a on (top 1 by k1)",
            "\"index\":\"k1\"",
        ),
        (
            "where k > 0 | project-away k | mv-expand with_itemindex=k a",
            "\"index\":\"k\"",
        ),
        (
            "where k > 0 | project-rename n = k | mv-apply with_itemindex=k a on (where k == 0)",
            "\"index\":\"k\"",
        ),
        (
            "project-rename k = n | mv-expand with_itemindex=k a",
            "\"index\":\"k1\"",
        ),
        (
            "where x > 0 | project-away x | mv-expand x = a, x = b",
            "\"columns\":[[\"a\",\"x\"],[\"b\",\"x1\"]]",
        ),
        (
            "where kind > 0 | mv-expand with_itemindex=k a",
            "\"index\":\"k\"",
        ),
        (
            "extend a = todynamic(Raw_s) | mv-expand with_itemindex=k a | where k > 0",
            "\"index\":\"k\"",
        ),
        (
            "mv-expand x_s = a, x_s = b | project x_s, x_s1",
            "\"columns\":[[\"a\",\"x_s\"],[\"b\",\"x_s1\"]]",
        ),
        (
            "where isnotempty(x_s) | mv-expand x_s = a, x_s = b",
            "\"columns\":[[\"a\",\"x_s\"],[\"b\",\"x_s\"]]",
        ),
        (
            "where isnotempty(x) | mv-expand x = a, x = b",
            "\"columns\":[[\"a\",\"x\"],[\"b\",\"x\"]]",
        ),
        (
            "mv-expand a = b, a = a",
            "\"columns\":[[\"b\",\"a\"],[\"a\",\"a\"]]",
        ),
    ] {
        let made = module(&format!("MyTable_CL | {query}"));
        assert!(made.contains(has), "{query}: {made}");
    }
}

/// The number of each element goes under the name that the query writes, and where a column or a
/// list has that name, under the first of it with a number after it that is free: of `mv-expand`
/// by its columns' names, of computed lists, with a limit, and of `mv-apply`, row by row and as
/// a pipeline of its own.
#[test]
fn the_number_of_an_expand_takes_a_name_that_is_free() {
    for (query, index) in [
        ("T | mv-expand with_itemindex=a a", "a1"),
        ("T | mv-expand with_itemindex=a a1=a, a", "a2"),
        (
            "T | mv-expand with_itemindex=k p = split(s, \",\"), k = split(s, \" \")",
            "k1",
        ),
        (
            "SigninLogs | mv-expand with_itemindex=AppId ConditionalAccessPolicies",
            "AppId1",
        ),
        (
            "SigninLogs | mv-expand with_itemindex=AppId ConditionalAccessPolicies limit 2",
            "AppId1",
        ),
        (
            "SigninLogs | mv-apply with_itemindex=AppId ConditionalAccessPolicies on (project AppId1)",
            "AppId1",
        ),
        (
            "SigninLogs | mv-apply with_itemindex=AppId ConditionalAccessPolicies on (summarize n = max(AppId))",
            "AppId1",
        ),
        // A name in another case is not taken.
        (
            "SigninLogs | mv-expand with_itemindex=appid ConditionalAccessPolicies",
            "appid",
        ),
        ("T | mv-expand with_itemindex=i a", "i"),
    ] {
        let made = module(query);
        assert!(
            made.contains(&format!("\"index\":\"{index}\"")),
            "{query}: {made}"
        );
    }
}

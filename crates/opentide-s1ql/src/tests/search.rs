//! The profile `search`: a hunt, which is a PowerQuery pipeline. One section per code a hunt has,
//! each with what reports it and what must not, then the codes a rule body shares with a hunt,
//! where their scope differs.

use super::*;
use opentide_core::CompletionKind;

/// The code, the severity and the text of each finding of the hunt `source`, in order.
fn hunt(source: &str) -> Vec<(&'static str, Severity, &str)> {
    findings(source, &Context::SEARCH)
        .into_iter()
        .map(|f| (f.code, f.severity, &source[f.span.start..f.span.end]))
        .collect()
}

/// Asserts that the hunt `source` has exactly `expected`: a code and the text it stands on.
#[track_caller]
fn has(source: &str, severity: Severity, expected: &[(&str, &str)]) {
    let expected: Vec<_> = expected.iter().map(|&(c, at)| (c, severity, at)).collect();
    assert_eq!(hunt(source), expected, "{source:?}");
}

#[track_caller]
fn refused(source: &str, code: &str, at: &str) {
    has(source, Severity::Error, &[(code, at)]);
}

#[track_caller]
fn accepted(source: &str) {
    assert_eq!(hunt(source), [], "{source:?}");
}

/// The one finding of the hunt `source`.
#[track_caller]
fn only(source: &str) -> check::Finding {
    let mut found = findings(source, &Context::SEARCH);
    assert_eq!(found.len(), 1, "{source:?}: {found:?}");
    found.remove(0)
}

// ---- s1ql_parse_error ----------------------------------------------------------------------

#[test]
fn every_documented_command_parses() {
    for source in [
        "",
        "a = 1",
        "| limit",
        "a = 1 | filter b = 2 | limit 10 | nolimit",
        "a = 1 |filter(b = 2)",
        "a = 1 | WHERE b = 2",
        "a = 1 | columns a, b = c, \"Pretty Name\" = d + 1",
        "a = 1 | let x = a ? 1 : 2, y = lower(b)",
        "a = 1 | group count(), n = sum(b where c = 1) by d, e = lower(f)",
        "a = 1 | group 1 by d",
        "a = 1 | sort -a, +b, c",
        "a = 1 | parse 'user=$name$' from message",
        "a = 1 | parse 'user=$name$'",
        "a = 1 | parse from message 'user=$name$'",
        "a = 1 | lookup owner, label = tag from assets by host = a",
        "a = 1 | lookup owner from assets.csv by net =:cidr a, host =:anycase b",
        "a = 1 | lookup owner from 'my assets' by a",
        "| dataset 'config://datatables/x' | limit 5",
        "a = 1 | savelookup 'x', 'merge'",
        "| datasource alerts from sentinelone",
        "| join a = (x = 1 | columns k), b = (y = 1 | columns k) on a.k = b.k",
        "| sql left join (x = 1), (y = 1) on k",
        "| inner join (x = 1), (y = 1) on k",
        "| union (x = 1), (y = 1 | limit 3) | limit 5",
        "a = 1 | group n = count() by t, h | transpose h on t with_totals limit 5",
        "a = 1 | group n = count() by t | compare timeshift('-1d')",
        // SentinelOne's reference allows one `timeshift` a query; no refusal of a second is
        // measured, so a list is read and not reported.
        "a = 1 | group n = count() by t | compare timeshift('-1d'), w = timeshift('-7d')",
        "a = 1 | top 5 count() by b",
        "a = 1 | let x = array_filter(b, func(e) -> e > 1)",
        "a = 1 | let x = (a + b).len(), y = lower(c).substr(1).len()",
        "$name = 'x' | columns $name",
        "a in (b = 1 | columns a)",
        "a in:anycase (b = 1 | columns a)",
    ] {
        assert_eq!(
            hunt(source)
                .iter()
                .filter(|(_, severity, _)| *severity == Severity::Error)
                .count(),
            0,
            "{source:?}: {:?}",
            hunt(source)
        );
    }
}

/// The words of a stage are names wherever a stage does not read them.
#[test]
fn a_word_of_a_stage_is_a_name_elsewhere() {
    for source in [
        "by = 1 from = 2 on = 3 where = 4 limit = 5",
        "filter = 1 | filter filter = 1",
        "a = 1 | group by = count() by by",
        "a = 1 | group (by) by c",
        "a = 1 | let left = 1, join = 2 | columns left, join",
        "a = 1 | columns in = b, contains = c",
        "a = 1 | sort asc, -desc",
    ] {
        accepted(source);
    }
}

#[test]
fn a_hunt_that_does_not_parse_has_one_finding() {
    for source in [
        "a = 1 |",
        "a = 1 | | limit 1",
        "a = 1 | filter",
        "a = 1 | columns",
        "a = 1 | columns a,",
        "a = 1 | let x =",
        "a = 1 | group",
        "a = 1 | group count() by",
        "a = 1 | sort",
        "a = 1 | limit x",
        "a = 1 | limit 1 2",
        "a = 1 | nolimit 5",
        "a = 1 | parse message",
        "a = 1 | parse from message",
        "a = 1 | parse message, 'x=$y$'",
        "a = 1 | lookup x",
        "a = 1 | lookup from t",
        "a = 1 | lookup x from t by",
        "| dataset",
        "| dataset bare",
        "a = 1 | savelookup",
        "| datasource",
        "| join",
        "| join x = 1",
        "| join (a = 1), (b = 1) on",
        "| union (a = 1",
        "a = 1 | transpose",
        "a = 1 | transpose b limit x",
        "a = 1 | compare",
        "a = 1 | top count() by a",
        "a = 1 | let f = func(x) ->",
        "a = 1 )",
        "a in (b = 1 | columns a",
        // Parentheses that hold neither a list of literals nor a pipeline.
        "a in (b = 1)",
        // The left side of a subquery is one field.
        "any(a, b) in (c = 1 | columns a)",
        "lower(a) in (c = 1 | columns a)",
        "'x' in (c = 1 | columns a)",
        // A pipe in a group is no stage.
        "(a = 1 | limit 5)",
        // Two mistakes, one finding.
        "a = 1 | head 5 | sort b desc | columns *,",
    ] {
        let found = hunt(source);
        assert_eq!(found.len(), 1, "{source:?}: {found:?}");
        assert_eq!(found[0].0, codes::S1QL_PARSE_ERROR, "{source:?}");
        assert_eq!(found[0].1, Severity::Error, "{source:?}");
    }
}

/// A list of negative numbers starts with a `-`, as a subquery's filter can.
#[test]
fn a_list_of_negative_numbers_is_no_subquery() {
    accepted("a = 1 | filter x in (-1)");
    accepted("a = 1 | filter x in (-1, -2)");
}

/// A text search can be a negative number: what follows it tells the query from the list.
#[test]
fn a_subquery_can_start_with_a_negative_number() {
    accepted("a = 1 | filter x in (-1 and b = 2 | columns x)");
}

/// One name, or `null`, in the parentheses is a list that holds no literal, not a subquery that
/// lacks its `|`.
#[test]
fn a_list_of_one_name_or_null_is_reported_at_it() {
    for (source, at) in [
        ("a = 1 | filter x in (y)", "y"),
        ("a = 1 | filter x in (null)", "null"),
    ] {
        let found = only(source);
        assert_eq!(&source[found.span.start..found.span.end], at, "{source:?}");
        assert!(found.message.contains("holds literals only"), "{source:?}");
    }
}

#[test]
fn a_hunt_names_what_is_wrong_with_a_token_it_cannot_read() {
    for (source, at, says) in [
        ("a = 'abc", "'", "the string is never closed"),
        ("a = r'abc", "r", "the raw string is never closed"),
        ("a = 1 | filter @", "@", "a character no S1QL token holds"),
        ("$ name = 1", "$", "a `$` stands only"),
        (
            "a -> b",
            "->",
            "a lambda is written `func(x) -> expression`",
        ),
    ] {
        let found = only(source);
        assert_eq!(found.code, codes::S1QL_PARSE_ERROR, "{source:?}");
        assert_eq!(&source[found.span.start..found.span.end], at, "{source:?}");
        assert!(
            found.message.contains(says),
            "{source:?}: {}",
            found.message
        );
    }
}

/// `|` is a rule body's syntax error, with its own code, and nothing in a hunt.
#[test]
fn a_pipe_is_refused_in_a_rule_body_only() {
    let source = "a = 1 | limit 5";
    accepted(source);
    assert_error(source, codes::S1QL_PIPE_IN_RULE);
    assert!(parses_search(source));
    assert!(!parses(source));
    assert!(!parses_search("a = 1 |"));
}

// ---- s1ql_unknown_command ------------------------------------------------------------------

#[test]
fn an_unknown_command_names_the_one_meant() {
    for (source, at, meant) in [
        ("a = 1 | head 10", "head", Some("limit")),
        ("a = 1 | TAKE 10", "TAKE", Some("limit")),
        ("a = 1 | colums a", "colums", Some("columns")),
        ("a = 1 | gruop count() by a", "gruop", Some("group")),
        ("a = 1 | zzzzzzzz a", "zzzzzzzz", None),
    ] {
        let found = only(source);
        assert_eq!(found.code, codes::S1QL_UNKNOWN_COMMAND, "{source}");
        assert_eq!(found.severity, Severity::Error, "{source}");
        assert_eq!(&source[found.span.start..found.span.end], at);
        assert_eq!(found.suggestion.as_deref(), meant, "{source}");
        assert_eq!(found.message.contains("did you mean"), meant.is_some());
    }
}

/// The body of an unknown command is not read, up to the next `|` of its depth.
#[test]
fn an_unknown_command_hides_its_body_only() {
    refused(
        "a = 1 | head = ] 'x | y' (a | b) @ | limit 5",
        codes::S1QL_UNKNOWN_COMMAND,
        "head",
    );
    has(
        "a = 1 | head 5 | columns * | tail 5",
        Severity::Error,
        &[
            (codes::S1QL_UNKNOWN_COMMAND, "head"),
            (codes::S1QL_COLUMNS_STAR, "*"),
            (codes::S1QL_UNKNOWN_COMMAND, "tail"),
        ],
    );
    // It ends at the `)` of the query it is in.
    refused(
        "a in (b = 1 | head 5) | limit 5",
        codes::S1QL_UNKNOWN_COMMAND,
        "head",
    );
}

#[test]
fn a_command_in_any_case_and_a_write_command_are_known() {
    for source in [
        "a = 1 | FILTER b = 2 | Columns b",
        "a = 1 | where b = 2",
        "a = 1 | deletelookup 'x'",
        "a = 1 | appendlookup 'x'",
        "a = 1 | outputlookup 'x'",
        "a = 1 | writelookup 'x'",
        "a = 1 | SaveDataset 'x'",
    ] {
        accepted(source);
    }
}

// ---- s1ql_sort_direction -------------------------------------------------------------------

#[test]
fn a_direction_after_a_sort_key_is_refused() {
    refused("a = 1 | sort b desc", codes::S1QL_SORT_DIRECTION, "desc");
    refused("a = 1 | sort b ASC", codes::S1QL_SORT_DIRECTION, "ASC");
    refused("a = 1 | sort -b desc", codes::S1QL_SORT_DIRECTION, "desc");
    has(
        "a = 1 | sort b desc, c, d asc",
        Severity::Error,
        &[
            (codes::S1QL_SORT_DIRECTION, "desc"),
            (codes::S1QL_SORT_DIRECTION, "asc"),
        ],
    );
    accepted("a = 1 | sort -b, +c, d");
    accepted("a = 1 | columns desc | sort desc");
}

// ---- s1ql_columns_star ---------------------------------------------------------------------

#[test]
fn a_star_is_no_column() {
    refused("a = 1 | columns *", codes::S1QL_COLUMNS_STAR, "*");
    refused("a = 1 | columns b, *", codes::S1QL_COLUMNS_STAR, "*");
    accepted("a = 1 | columns b * c");
    accepted("a = 1 | group count(*) by b");
}

// ---- s1ql_command_position -----------------------------------------------------------------

#[test]
fn join_and_union_start_their_query() {
    for (source, at) in [
        ("a = 1 | union (b = 1), (c = 1)", "union"),
        ("a = 1 | join (b = 1), (c = 1) on d", "join"),
        ("| limit 5 | left join (b = 1), (c = 1) on d", "join"),
        ("| dataset 'x' | Union (b = 1), (c = 1)", "Union"),
        ("| union (a = 1 | union (b = 1), (c = 1))", "union"),
        ("a in (b = 1 | union (c = 1), (d = 1))", "union"),
    ] {
        refused(source, codes::S1QL_COMMAND_POSITION, at);
    }
    accepted("| union (a = 1), (b = 1) | limit 5");
    accepted("| join (| union (a = 1), (b = 1)), (c = 1) on d");
}

#[test]
fn transpose_and_compare_end_their_query() {
    for (source, at) in [
        ("a = 1 | transpose b | limit 5", "transpose"),
        ("a = 1 | transpose b | nolimit", "transpose"),
        ("a = 1 | compare timeshift('-1d') | sort b", "compare"),
        ("a = 1 | transpose b | transpose c", "transpose"),
        // Said once, however many stages follow.
        ("a = 1 | Transpose b | limit 5 | limit 6", "Transpose"),
        (
            "| union (a = 1 | transpose b | limit 5), (c = 1)",
            "transpose",
        ),
    ] {
        refused(source, codes::S1QL_COMMAND_POSITION, at);
    }
    accepted("a = 1 | nolimit | transpose b");
    accepted("| union (a = 1 | transpose b), (c = 1 | transpose b) | limit 5");
}

// ---- s1ql_duplicate_let --------------------------------------------------------------------

#[test]
fn a_name_is_let_once_in_a_pipeline() {
    refused(
        "a = 1 | let x = 1 | let x = 2",
        codes::S1QL_DUPLICATE_LET,
        "x",
    );
    refused("a = 1 | let x = 1, x = 2", codes::S1QL_DUPLICATE_LET, "x");
    let source = "a = 1 | let x = 1 | limit 5 | let y = 2, x = 3";
    assert_eq!(only(source).span.start, source.rfind("x =").expect("x"));
    // Another case is another name; `columns` and `group` make a new record.
    accepted("a = 1 | let x = 1 | let X = 2");
    accepted("a = 1 | let x = 1 | columns x = 2");
    accepted("a = 1 | let x = 1 | group x = count() by b");
    accepted("a = 1 | columns x = 1, x = 2");
    accepted("a = 1 | let 'x' = 1, 'x' = 2");
    // Each query in parentheses is a pipeline of its own.
    accepted("a in (b = 1 | let x = 1 | columns a) | let x = 2");
    accepted("| union (a = 1 | let x = 1), (b = 1 | let x = 1) | let x = 2");
    refused(
        "| union (a = 1 | let x = 1 | let x = 2), (b = 1)",
        codes::S1QL_DUPLICATE_LET,
        "x",
    );
}

// ---- s1ql_ambiguous_hyphen -----------------------------------------------------------------

#[test]
fn a_hyphen_next_to_a_used_name_is_ambiguous() {
    for (source, at, fixed) in [
        (
            "a = 1 | let total = 5 | let x = total-min",
            "total-min",
            "total - min",
        ),
        // The second part, and a name of the initial filter.
        ("a = 1 | columns x = b-a", "b-a", "b - a"),
        // Earlier in the same stage.
        (
            "a = 1 | let total = 5, x = total-min",
            "total-min",
            "total - min",
        ),
        ("a = 1 | group sum(a-b) by c", "a-b", "a - b"),
        // Only the first two parts are read, and the first hyphen spaced.
        ("a = 1 | let x = c-a-d", "c-a-d", "c - a-d"),
    ] {
        let found = only(source);
        assert_eq!(found.code, codes::S1QL_AMBIGUOUS_HYPHEN, "{source}");
        assert_eq!(found.severity, Severity::Error, "{source}");
        assert_eq!(&source[found.span.start..found.span.end], at, "{source}");
        assert_eq!(found.suggestion.as_deref(), Some(fixed), "{source}");
    }
}

#[test]
fn a_hyphenated_name_is_one_name() {
    for source in [
        // No part is a name used before.
        "a = 1 | let x = c-d",
        // Used after, not before.
        "a = 1 | let x = c-d, y = c",
        // The third part is not read.
        "a = 1 | let x = c-d-a",
        // In a filter, a sort key and a transpose SentinelOne reads the name.
        "a = 1 | filter a-b = 1",
        "a = 1 | sort a-b",
        // The name is defined whole.
        "a = 1 | let a-b = 1 | columns a-b",
        // A function's name is no value's.
        "a = 1 | let x = lower(c) | let y = lower-d",
        // An escaped hyphen, and a part that starts with a digit.
        "a = 1 | columns a\\-b",
        "a = 1 | columns a-1",
        // Another pipeline's names.
        "a in (total = 1 | columns a) | let x = total-min",
    ] {
        accepted(source);
    }
}

// ---- s1ql_named_subquery -------------------------------------------------------------------

#[test]
fn a_query_in_parentheses_has_no_name() {
    refused(
        "a = 1 | let x = (b = 1 | columns c)",
        codes::S1QL_NAMED_SUBQUERY,
        "(b = 1 | columns c)",
    );
    refused(
        "a = 1 | columns x = (b = 1 | columns c)",
        codes::S1QL_NAMED_SUBQUERY,
        "(b = 1 | columns c)",
    );
    refused(
        "a = 1 | group x = (b = 1 | columns c)",
        codes::S1QL_NAMED_SUBQUERY,
        "(b = 1 | columns c)",
    );
    // It is a member's query after `in` alone, not after another operator.
    for source in [
        "a = 1 | group n = b = (x | limit 1)",
        "a = 1 | group n = (x | limit 1) = b",
        "a = 1 | group n = count(b = (x | limit 1))",
        "a = 1 | let n = b = (x | limit 1)",
        "a = 1 | limit 5 | columns n = b > (x | limit 1)",
    ] {
        refused(source, codes::S1QL_NAMED_SUBQUERY, "(x | limit 1)");
    }
    accepted("a = 1 | let x = b in:anycase (c = 1 | columns b)");
    accepted("a = 1 | let x = (b + 1)");
    accepted("| join x = (b = 1 | columns c), y = (d = 1 | columns c) on c");
}

// ---- s1ql_first_last_without_sort ----------------------------------------------------------

#[test]
fn first_and_last_need_a_sort() {
    refused(
        "a = 1 | group first(b) by c",
        codes::S1QL_FIRST_LAST_WITHOUT_SORT,
        "first",
    );
    refused(
        "a = 1 | group x = LAST(b) by c",
        codes::S1QL_FIRST_LAST_WITHOUT_SORT,
        "LAST",
    );
    // A sort after it, or in another pipeline, is not before it.
    refused(
        "a = 1 | group first(b) by c | sort c",
        codes::S1QL_FIRST_LAST_WITHOUT_SORT,
        "first",
    );
    refused(
        "a in (b = 1 | sort c | columns a) | group first(b) by c",
        codes::S1QL_FIRST_LAST_WITHOUT_SORT,
        "first",
    );
    accepted("a = 1 | sort d | group first(b), last(b) by c");
    accepted("a = 1 | sort d | limit 5 | group first(b) by c");
    accepted("a = 1 | group min_by(b, d), max_by(b, d) by c");
    // A field of that name.
    accepted("a = 1 | group count() by first, last");
}

// ---- s1ql_nolimit_subquery -----------------------------------------------------------------

#[test]
fn nolimit_and_a_subquery_exclude_each_other() {
    refused(
        "a in (b = 1 | columns a) | nolimit",
        codes::S1QL_NOLIMIT_SUBQUERY,
        "nolimit",
    );
    refused(
        "b = 1 | nolimit | filter a in (b = 1 | columns a)",
        codes::S1QL_NOLIMIT_SUBQUERY,
        "nolimit",
    );
    // One finding, on the first of several.
    let source = "a in (b = 1 | columns a) | nolimit | nolimit";
    assert_eq!(only(source).span.start, source.find("nolimit").expect("it"));
    accepted("a = 1 | nolimit");
    accepted("a in (b = 1 | columns a) | limit 5");
    accepted("a in ('x', 'y') | nolimit");
    accepted("| join (a = 1), (b = 1) on c | nolimit");
}

// ---- s1ql_dot_quote ------------------------------------------------------------------------

#[test]
fn a_quoted_key_is_refused_where_values_are_computed() {
    for stage in [
        "columns a.\"b c\"",
        "let x = a.\"b c\"",
        "group count() by a.\"b c\"",
    ] {
        refused(
            &format!("a = 1 | {stage}"),
            codes::S1QL_DOT_QUOTE,
            "\"b c\"",
        );
    }
    accepted("a.\"b c\" = 1 | filter a.\"b c\" = 1 | sort a.\"b c\"");
}

// ---- s1ql_presence_in_expression -----------------------------------------------------------

#[test]
fn presence_is_a_filters() {
    for (stage, at) in [
        ("group count(b = *) by c", "b = *"),
        ("group count(!(b = *)) by c", "b = *"),
        ("top 5 count(b == *) by c", "b == *"),
        ("let x = b = * ? 1 : 2", "b = *"),
        ("let x = lower(b = *)", "b = *"),
        ("columns x = (b = *)", "b = *"),
        ("let x = *", "*"),
        ("columns x = *", "*"),
    ] {
        refused(
            &format!("a = 1 | {stage}"),
            codes::S1QL_PRESENCE_IN_EXPRESSION,
            at,
        );
    }
    for source in [
        "a = * | filter !(b = *)",
        "a = * | group count(b where c = *) by d",
        "a = 1 | group count(b != null) by c",
        "a = 1 | let x = b * 2",
        "a = 1 | let x = b in (1, 2)",
    ] {
        accepted(source);
    }
}

// ---- s1ql_subquery_position ----------------------------------------------------------------

#[test]
fn a_subquery_comes_before_group_sort_and_limit() {
    let subquery = "(b = 1 | group count() by a | sort a | limit 5)";
    for stage in ["group count() by a", "sort a", "limit 5"] {
        refused(
            &format!("a = 1 | {stage} | filter a in {subquery}"),
            codes::S1QL_SUBQUERY_POSITION,
            subquery,
        );
    }
    for stage in ["filter c = 1", "let c = 1", "columns a"] {
        accepted(&format!("a = 1 | {stage} | filter a in {subquery}"));
    }
    accepted(&format!("a in {subquery} | group count() by a"));
}

// ---- The codes of a rule body, in a hunt ---------------------------------------------------

#[test]
fn a_bare_star_is_judged_in_each_initial_filter() {
    refused("*", codes::S1QL_BARE_STAR, "*");
    refused("* | limit 5", codes::S1QL_BARE_STAR, "*");
    refused("a in (* | columns a)", codes::S1QL_BARE_STAR, "*");
    refused("| union (*), (a = 1)", codes::S1QL_BARE_STAR, "*");
    // A search of every field: slow in a rule, and no finding of a hunt.
    accepted("* contains 'x' | filter * matches 'y'");
    assert_warning("* contains 'x'", codes::S1QL_ALL_FIELD_SEARCH);
}

#[test]
fn a_shortcut_stands_before_the_first_pipe() {
    accepted("#hash = 'x' | limit 5");
    accepted("a = 1 and #ip contains '10.' | columns a");
    refused(
        "a = 1 | filter #hash = 'x'",
        codes::S1QL_SHORTCUT_FIELD,
        "#hash",
    );
    refused(
        "a = 1 | group count() by #name",
        codes::S1QL_SHORTCUT_FIELD,
        "#name",
    );
    assert_error("#hash = 'x'", codes::S1QL_SHORTCUT_FIELD);
}

#[test]
fn null_is_refused_in_a_filter_of_the_events() {
    for source in [
        "a = null",
        "a = null | limit 5",
        "b = 1 | filter a = null",
        "b = 1 | let c = 1 | sort c | filter a = null",
        "b = 1 | columns a | filter a = null",
        "| limit 5 | group count() by x | filter a in (a = null | columns a)",
    ] {
        assert!(
            hunt(source).contains(&(codes::S1QL_NULL_COMPARISON, Severity::Error, "a = null")),
            "{source}"
        );
    }
    for source in [
        "b = 1 | limit 5 | filter a = null",
        "b = 1 | group count() by a | filter a = null",
        "b = 1 | lookup a from t by b | filter a = null",
        "| join (b = 1), (c = 1) on d | filter a = null",
        "b = 1 | let c = a = null ? 1 : 2",
        "b = 1 | columns c = (a = null)",
        "b = 1 | group count(a == null) by b",
        "b = 1 | filter bool(a = null)",
        "a != null",
    ] {
        accepted(source);
    }
}

#[test]
fn a_negated_field_is_judged_as_a_term_of_a_filter() {
    refused(
        "!a = 1 | limit 5",
        codes::S1QL_UNPARENTHESISED_NEGATION,
        "!a",
    );
    refused(
        "b = 1 | filter c = 1 and !a contains 'x'",
        codes::S1QL_UNPARENTHESISED_NEGATION,
        "!a",
    );
    refused(
        "b = 1 | filter (!a)",
        codes::S1QL_UNPARENTHESISED_NEGATION,
        "!a",
    );
    accepted("b = 1 | let c = !a | columns d = !c");
    accepted("b = 1 | group count(!a) by b");
    accepted("b = 1 | filter bool(!a)");
    accepted("b = 1 | filter c = !a");
    accepted("b = 1 | filter !(a contains 'x')");
    // `not` before a comparison, and `not in`, are wrong in every stage.
    for stage in ["filter", "let c =", "columns c ="] {
        refused(
            &format!("b = 1 | {stage} not a = 1"),
            codes::S1QL_UNPARENTHESISED_NEGATION,
            "not a",
        );
        refused(
            &format!("b = 1 | {stage} a not in ('x')"),
            codes::S1QL_UNPARENTHESISED_NEGATION,
            "not in",
        );
    }
}

#[test]
fn anycase_equality_is_a_filters_and_a_lookup_keys() {
    refused("a =:anycase 'x'", codes::S1QL_ANYCASE_EQ, "=:anycase");
    refused(
        "b = 1 | filter a ==:anycase 'x'",
        codes::S1QL_ANYCASE_EQ,
        "==:anycase",
    );
    accepted("b = 1 | lookup c from t by d =:anycase b");
}

#[test]
fn a_contradiction_is_judged_in_each_initial_filter() {
    refused(
        "a = 1 b = 2 a = 3 | limit 5",
        codes::S1QL_CONTRADICTION,
        "a = 3",
    );
    refused(
        "a in (b = 1 b = 2 | columns a) a = 1",
        codes::S1QL_CONTRADICTION,
        "b = 2",
    );
    refused(
        "| union (a = 1 a = 2), (a = 1 or a = 2)",
        codes::S1QL_CONTRADICTION,
        "a = 2",
    );
    // An `or` of a later stage or another pipeline does not excuse it.
    refused(
        "a = 1 a = 2 | filter b = 1 or c = 1",
        codes::S1QL_CONTRADICTION,
        "a = 2",
    );
    accepted("a = 1 | filter a = 2");
    accepted("a = 1 a = 2 or b = 1");
    accepted("a = 1 a = 2 and (b = 1 or c = 1)");
    refused(
        "a = 1 a = 2 b in (c = 1 or d = 1 | columns b)",
        codes::S1QL_CONTRADICTION,
        "a = 2",
    );
    accepted("a = 1 a = 1");
    accepted("| union (a = 1), (a = 2)");
}

#[test]
fn an_indexed_array_is_refused_everywhere() {
    refused("b = 1 | columns a[0].c", codes::S1QL_INDEXED_ARRAY, "[0]");
    refused(
        "b = 1 | columns \"a[0].c\"",
        codes::S1QL_INDEXED_ARRAY,
        "\"a[0].c\"",
    );
    refused("b = 1 | sort 'a[0]'", codes::S1QL_INDEXED_ARRAY, "'a[0]'");
    refused(
        "b = 1 | filter 'a[0]' = 1",
        codes::S1QL_INDEXED_ARRAY,
        "'a[0]'",
    );
    // A column's name, and a value.
    accepted("b = 1 | columns \"a[0]\" = c");
    accepted("b = 1 | let c = 'a[0]'");
    accepted("b = 1 | columns c = 'a[0]'");
    accepted("b = 1 | let c = lower('a[0]')");
    refused("b = 1 | columns a['c']", codes::S1QL_BRACKET_KEY, "['c']");
}

#[test]
fn a_hunt_has_functions_a_rule_body_has_not() {
    accepted("a = 1 | group count(), estimate_distinct(b) by c");
    accepted("a = 1 | let x = array_filter(b, func(e) -> e = 1)");
    assert_error("count() = 1", codes::S1QL_UNKNOWN_FUNCTION);
    refused(
        "a = 1 | group countt() by c",
        codes::S1QL_UNKNOWN_FUNCTION,
        "countt",
    );
    refused(
        "a = 1 | let x = (b + c).lenn()",
        codes::S1QL_UNKNOWN_FUNCTION,
        ".lenn",
    );
    refused(
        "a = 1 | group count(distinct b) by c",
        codes::S1QL_UNKNOWN_FUNCTION,
        "distinct",
    );
    accepted("a = 1 | group count(distinct) by c");
    accepted("a = 1 | group count(b distinct) by c");
    // `any` is the aggregate where a stage computes, and the field list where it is compared.
    accepted("a = 1 | group any('x') by c");
    refused(
        "a = 1 | let x = any('b', c) = 1",
        codes::S1QL_ANY_QUOTED_FIELD,
        "'b'",
    );
    refused(
        "a = 1 | filter any('b', c) = 1",
        codes::S1QL_ANY_QUOTED_FIELD,
        "'b'",
    );
}

/// The hints and the value checks read the event's fields: until a stage makes a record of its own.
#[test]
fn a_field_is_the_events_until_a_stage_makes_columns() {
    let near = "src.process.nam";
    let hint =
        |source: &str| hunt(source).contains(&(codes::S1QL_FIELD_NEAR_MISS, Severity::Hint, near));
    for stage in [
        "filter a = 1",
        "let x = 1",
        "sort a",
        "limit 5",
        "nolimit",
        "parse 'x=$y$' from message",
        "lookup z from t by a",
    ] {
        assert!(
            hint(&format!("a = 1 | {stage} | filter {near} = 1")),
            "{stage}"
        );
    }
    for stage in [
        "columns a",
        "group count() by a",
        "top 5 count() by a",
        "head 5",
        "dataset 'x'",
        "let src.process.nam = 1",
        "let src = 1",
        "parse 'x=$src.process.nam$' from message",
        "parse 'x=$src.process.nam=digits$'",
        "lookup src.process.nam from t by a",
        "lookup src.process.nam = q from t by a",
        "lookup 'src.process.nam' = q from t by a",
    ] {
        assert!(
            !hint(&format!("a = 1 | {stage} | filter {near} = 1")),
            "{stage}"
        );
    }
    assert!(!hint(&format!(
        "| union (a = 1), (b = 1) | filter {near} = 1"
    )));
    assert!(hint(&format!("| union ({near} = 1), (b = 1)")));
    assert!(hint(&format!("a = 1 | columns {near}")), "the stage's own");
    // The value checks of a comparison follow the same rule.
    has(
        "event.type = 'login' | columns event.type | filter event.type = 'login'",
        Severity::Warning,
        &[(codes::S1QL_EVENT_TYPE_CASE, "'login'")],
    );
    has(
        "severity_id = 7 | group count() by severity_id | filter severity_id = 7",
        Severity::Hint,
        &[(codes::S1QL_OCSF_VALUE, "7")],
    );
    // A lambda's parameter is no field.
    accepted("a = 1 | let x = array_map(b, func(src.process.nam) -> src.process.nam)");
}

#[test]
fn a_dollar_name_is_a_field_with_no_hint() {
    accepted("$src.process.nam = 1 | columns $src.process.nam");
}

#[test]
fn a_hyphen_between_paths_is_a_warning_in_every_stage() {
    has(
        "b = 1 | let x = c.d-e.f",
        Severity::Warning,
        &[(codes::S1QL_HYPHEN_FIELD, "c.d-e.f")],
    );
}

// ---- Highlighting --------------------------------------------------------------------------

/// The captures of the hunt `source`, each with its text.
fn captures(source: &str) -> Vec<(&str, String)> {
    analyze_with(source, &Context::SEARCH)
        .tokens
        .iter()
        .map(|t| (&source[t.span.start..t.span.end], t.capture.clone()))
        .collect()
}

#[test]
fn a_pipeline_has_the_captures_of_the_other_piped_languages() {
    let source = "a = 1 | group n = count() by b | lookup c from hosts.csv by d =:cidr b \
                  | let e = array_map(f, func(g) -> g) | frob 1 'x' h";
    let found = captures(source);
    let first = |text: &str| {
        found
            .iter()
            .find(|(t, _)| *t == text)
            .map(|(_, c)| c.as_str())
    };
    for (text, capture) in [
        ("|", "operator.pipe"),
        ("group", "keyword"),
        ("n", "property"),
        ("count", "function.builtin"),
        ("by", "keyword"),
        ("from", "keyword"),
        ("hosts.csv", "type"),
        (":cidr", "keyword"),
        ("func", "keyword"),
        ("g", "variable"),
        ("->", "operator"),
        ("frob", "error"),
        ("'x'", "string"),
    ] {
        assert_eq!(first(text), Some(capture), "{text}: {found:?}");
    }
    // A word in the body of an unknown command is not judged.
    assert_eq!(first("h"), None);
    // The rule body's pipe is still its error.
    let rule = analyze("a = 1 | group b").tokens;
    assert_eq!(
        rule.last().map(|t| t.capture.clone()).as_deref(),
        Some("error")
    );
}

/// A segment with no `(` after a call is a path into what the call returns, not a function.
#[test]
fn a_path_into_a_value_is_a_property() {
    let source = "a = 1 | let n = array_get(resources, 0).name, m = (a + b).len()";
    let found = captures(source);
    for expected in [
        ("array_get", "function.builtin"),
        ("resources", "property"),
        (".name", "property"),
        (".len", "function.builtin"),
    ] {
        assert!(
            found.contains(&(expected.0, expected.1.to_owned())),
            "{expected:?}: {found:?}"
        );
    }
}

// ---- Hover, completion, signature help -----------------------------------------------------

/// The hover of a hunt at the `▮` of `marked`.
fn hover_at(marked: &str) -> Option<String> {
    let at = marked.find('▮').expect("a cursor");
    assist::hover_with(&marked.replace('▮', ""), at, &Context::SEARCH)
}

/// Whether the completions of a hunt at the `▮` of `marked` offer `label`.
fn offers(marked: &str, label: &str) -> bool {
    let at = marked.find('▮').expect("a cursor");
    assist::completions_with(&marked.replace('▮', ""), at, &Context::SEARCH)
        .iter()
        .any(|item| item.label == label)
}

#[test]
fn a_command_and_the_words_of_its_stage_have_a_hover() {
    for (marked, start) in [
        ("a = 1 | gr▮oup count() by b", "**group**: "),
        ("a = 1 | COL▮UMNS b", "**columns**: "),
        ("a = 1 |fil▮ter(b = 1)", "**filter**: "),
        ("a = 1 | let x = fil▮ter(b, c)", "**filter**("),
        ("| left jo▮in (a = 1), (b = 1) on c", "**join**: "),
        ("a = 1 | group count() b▮y b", "**by**: "),
        ("| join (a = 1), (b = 1) o▮n c", "**on**: "),
        ("a = 1 | group co▮unt() by b", "**count**("),
        ("a = 1 | lookup x fr▮om t", "**from**: "),
        ("| union (a = 1 | li▮mit 5), (b = 1)", "**limit**: "),
        ("a in (b = 1 | gr▮oup count() by a)", "**group**: "),
        ("a = nu▮ll", "**null**: No value: a value"),
    ] {
        let text = hover_at(marked).unwrap_or_default();
        assert!(text.starts_with(start), "{marked}: {text:?}");
    }
    for marked in [
        "col▮umns = 1",
        "a = 1 | filter col▮umns = 1",
        "a = 1 | filter b▮y = 1",
        "a = 1 | frob▮ 1",
        "| join (col▮umns = 1), (b = 1)",
    ] {
        assert_eq!(hover_at(marked), None, "{marked}");
    }
    let shortcut = hover_at("#ha▮sh = 1").expect("hover");
    assert!(shortcut.contains("after a `|`"), "{shortcut}");
    // A rule body has no command.
    assert!(assist::hover("a = 1 | columns b", 9).is_none());
}

#[test]
fn completion_offers_the_commands_after_a_pipe() {
    for marked in [
        "a = 1 | ▮",
        "a = 1 |▮",
        "a = 1 | gr▮",
        "| left ▮",
        "a in (b = 1 | ▮",
    ] {
        assert!(offers(marked, "group"), "{marked}");
        assert!(offers(marked, "nolimit"), "{marked}");
        assert!(!offers(marked, "where"), "{marked}: hovered, not offered");
        assert!(!offers(marked, "src.process.name"), "{marked}");
    }
    for marked in ["a = 1 ▮", "▮", "a = 1 | filter ▮", "| union (▮", "a in (▮"] {
        assert!(!offers(marked, "group"), "{marked}");
        assert!(offers(marked, "src.process.name"), "{marked}");
    }
}

#[test]
fn completion_offers_what_a_stage_can_call() {
    // An aggregate in `group` and `top`, a window function in any stage, an array one anywhere.
    for (marked, aggregate) in [
        ("a = 1 | group ▮", true),
        ("a = 1 | group x = estimate_▮", true),
        ("a = 1 | TOP 5 ▮", true),
        ("a = 1 | group count(▮", true),
        ("a = 1 | let x = ▮", false),
        ("a = 1 | group count() by b | filter ▮", false),
        ("▮", false),
        ("a = 1 | group count() by b in (▮", false),
    ] {
        assert_eq!(offers(marked, "estimate_distinct"), aggregate, "{marked}");
        assert!(offers(marked, "array_filter"), "{marked}");
        assert!(offers(marked, "lower"), "{marked}");
    }
    let rule = assist::completions("", 0);
    assert!(
        rule.iter()
            .all(|i| i.label != "estimate_distinct" && i.label != "array_filter")
    );
    // The words of the stage, and of no other.
    assert!(offers("a = 1 | group count() ▮", "by"));
    assert!(offers("a = 1 | transpose b ▮", "with_totals"));
    assert!(!offers("a = 1 | sort ▮", "by"));
    assert!(!offers("▮", "by"));
    // A group closed since does not hide its stage; one that holds a query does not leak it.
    assert!(offers("a = 1 | group sum(b) ▮", "by"));
    assert!(offers(
        "| join (a = 1 | limit 5), x = (b = 1 | sort c) ▮",
        "on"
    ));
    assert!(offers("| join (a = 1), (b = 1 | ▮", "sort"));
    // Each name once.
    let items = assist::completions_with("a = 1 | group ", 14, &Context::SEARCH);
    let mut labels: Vec<_> = items
        .iter()
        .filter(|i| i.kind == CompletionKind::Function)
        .map(|i| i.label.as_str())
        .collect();
    let all = labels.len();
    labels.sort_unstable();
    labels.dedup();
    assert_eq!(labels.len(), all);
}

#[test]
fn a_signature_is_shown_for_an_aggregate_in_a_hunt() {
    let source = "a = 1 | group pct(95, ";
    let help =
        assist::signature_help_with(source, source.len(), &Context::SEARCH).expect("signature");
    assert!(help.signatures[0].label.starts_with("pct("));
    assert_eq!(help.active_parameter, 1);
    assert!(assist::signature_help(source, source.len()).is_none());
    // A name with more than one kind has a signature for each.
    let named = Catalog::cached()
        .functions
        .iter()
        .find(|f| Catalog::cached().functions_named(&f.name).count() > 1)
        .expect("a name of two kinds");
    let source = format!("a = 1 | let x = {}(", named.name);
    let help =
        assist::signature_help_with(&source, source.len(), &Context::SEARCH).expect("signature");
    assert!(help.signatures.len() > 1, "{}", named.name);
}

/// The engine picks the profile from the setting, for each of its hooks.
#[test]
fn the_engine_reads_a_hunt_under_the_search_profile() {
    use opentide_highlight::{Profile, QueryEngine, Setting};
    let of = |profile| Setting {
        platform: "sentinel_one",
        profile,
        stack: None,
    };
    let source = "a = 1 | group count(";
    let whole = "a = 1 | group count() by b";
    let engine = Engine;
    for profile in [Profile::File, Profile::Rule] {
        assert_eq!(engine.analyze_for(whole, &of(profile)).diagnostics.len(), 1);
        assert_eq!(engine.hover("a | limit 5", 5, &of(profile)), None);
        assert!(
            engine
                .completions("a = 1 | ", 8, &of(profile))
                .iter()
                .all(|i| i.label != "group")
        );
        assert!(
            engine
                .signature_help(source, source.len(), &of(profile))
                .is_none()
        );
    }
    let hunt = of(Profile::Search);
    assert!(engine.analyze_for(whole, &hunt).diagnostics.is_empty());
    assert!(engine.hover("a | limit 5", 5, &hunt).is_some());
    assert!(
        engine
            .completions("a = 1 | ", 8, &hunt)
            .iter()
            .any(|i| i.label == "group")
    );
    assert!(engine.signature_help(source, source.len(), &hunt).is_some());
}

//! ES|QL as Elastic Security runs a rule: `src/esql/`.

use opentide_esql::Catalog;
use opentide_lower::esql::{Context, lower, profile};
use serde::Deserialize;

use crate::common::{Case, cases, census, corpus};

/// What a case gives beside its query.
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct With {
    limit: Option<u32>,
}

#[expect(clippy::unwrap_used, reason = "a test helper: a panic fails the test")]
fn context(case: &Case) -> Context {
    let with: Option<With> = serde_json::from_value(case.with.clone()).unwrap();
    Context {
        limit: with.unwrap_or_default().limit,
    }
}

#[test]
fn every_entry_has_a_row() {
    let catalogue = Catalog::cached();
    let commands = catalogue.commands.iter().map(|c| ("command", &c.name));
    let functions = catalogue.functions.iter().map(|f| ("function", &f.name));
    let operators = catalogue.operators.iter().map(|o| ("operator", &o.name));
    let types = catalogue.types.iter().map(|t| ("type", &t.name));
    census(
        profile(),
        commands
            .chain(functions)
            .chain(operators)
            .chain(types)
            .map(|(of, name)| (of, name.clone())),
        &[],
    );
}

#[test]
fn a_query_gives_what_elasticsearch_gives() {
    cases(profile(), |case| lower(&case.query, context(case)));
}

/// The queries of the corpus that parse.
#[test]
fn every_query_lowers() {
    let queries = crate::corpus_of("esql", opentide_esql::parses);
    corpus(profile(), &queries, |query| {
        lower(query, Context::default())
    });
}

/// Elastic's public rules: see `elastic_rules`.
#[test]
#[ignore = "needs an elastic/detection-rules checkout (OPENTIDE_DETECTION_RULES)"]
fn every_public_rule_lowers() {
    crate::elastic_rules("esql", profile(), |rule| {
        lower(&rule.query, Context::default())
    });
}

/// No query gives more than 10,000 rows, whatever a run puts after it: a `SORT` of more rows
/// says which of them it gives.
#[test]
fn a_sort_of_more_rows_than_any_query_gives_stays() {
    for (rows, limit, sorts) in [
        (20_000, 20_000, true),
        (10_001, 20_000, true),
        (10_000, 20_000, false),
        (101, 100, true),
        (100, 100, false),
    ] {
        let query = format!("FROM t | LIMIT {rows} | SORT a");
        let context = Context { limit: Some(limit) };
        let module = lower(&query, context).unwrap().module.write();
        let sorted = module.contains("$sort.1");
        assert_eq!(sorted, sorts, "{query} under {limit}: {module}");
    }
}

/// Elasticsearch refuses a blank index name, alone or in a list: the module
/// reads neither other events nor only those of the names beside it.
#[test]
fn a_blank_index_name_is_a_box() {
    for query in ["FROM \"\"", "FROM \"a,,b\"", "FROM \"a,\" | LIMIT 1"] {
        let lowered = lower(query, Context::default()).unwrap();
        assert_eq!(lowered.gave_up, None, "{query}");
        let module = lowered.module.write();
        assert!(module.contains(r#""box":"esql""#), "{query}: {module}");
        assert!(!module.contains(r#""node":"source""#), "{query}: {module}");
    }
}

/// Elasticsearch 9.5.6 finds a `date` of that day, which no module can write a time of.
#[test]
fn a_match_of_a_day_past_every_time_is_a_box() {
    for (asked, is) in [("1600-01-01", true), ("1600", false), ("4625", false)] {
        let query = format!("FROM t | WHERE MATCH(old, \"{asked}\")");
        let of = lower(&query, Context::default()).unwrap().module.write();
        assert_eq!(of.contains(r#""box":"MATCH""#), is, "{asked}: {of}");
    }
}

/// A field of `EVAL` whose name is a parameter has no column to set: the engine is asked of the
/// whole command (`eval_boxed`: a box of `EVAL` with the text of each field), and no column is
/// written under an empty name. Fields that all have a name are maps, not that box.
#[test]
fn a_field_named_by_a_parameter_boxes_the_command() {
    let lowered = lower("FROM t | EVAL a = 1, ?e = 2", Context::default()).unwrap();
    assert_eq!(lowered.gave_up, None);
    let module = lowered.module.write();
    assert!(module.contains(r#""box":"EVAL""#), "{module}");
    assert!(
        module.contains("a = 1") && module.contains("?e = 2"),
        "{module}"
    );
    assert!(
        !module.contains(r#"["","#),
        "a column under no name: {module}"
    );
    let named = lower("FROM t | EVAL a = 1, b = 2", Context::default()).unwrap();
    let module = named.module.write();
    assert!(!module.contains(r#""box":"EVAL""#), "{module}");
    assert!(module.contains(r#"["b","#), "{module}");
}

/// Measured on Elasticsearch 9.5.6: `FIRST(5, n)` is null, and `FIRST(x, -n)`
/// gives what `FIRST(x, n)` does.
#[test]
fn first_and_last_sort_by_a_column() {
    for (aggregate, boxed) in [
        ("FIRST(x, n)", false),
        ("FIRST(x, (n))", false),
        ("FIRST(5, n)", true),
        ("FIRST(x, -n)", true),
        ("LAST(x, 10 - n)", true),
    ] {
        let query = format!("FROM t | STATS f = {aggregate}");
        let module = lower(&query, Context::default()).unwrap().module.write();
        assert_eq!(module.contains(r#""box":"#), boxed, "{query}: {module}");
    }
}

/// A box that says that it is pure has one answer for the same arguments, so a
/// field it reads is an argument, and not only a name in a text.
#[test]
fn a_sum_that_is_a_box_reads_its_fields() {
    let query = "FROM t | EVAL z = TO_IP(x) + b";
    let module = lower(query, Context::default()).unwrap().module.write();
    assert!(module.contains(r#""box":"+""#), "{module}");
    assert!(module.contains(r#"{"field":"b","at""#), "{module}");
}

/// The index keeps the text of a fraction, `1.0` or `1.50`, and an event only
/// its value.
#[test]
fn the_text_of_a_flattened_fraction_is_a_box() {
    let query = "FROM t | EVAL z = FIELD_EXTRACT(f, \"k\")";
    let module = lower(query, Context::default()).unwrap().module.write();
    assert!(module.contains(r#""box":"FIELD_EXTRACT""#), "{module}");
}

/// #5221: a star in backquotes is a character of the name, and one outside them a wildcard
/// whatever else the pattern quotes. A quoted type is that type.
#[test]
fn quotes_change_neither_a_wildcard_nor_a_type() {
    let lowered = |query: &str| {
        lower(query, Context { limit: None })
            .map_or_else(|e| panic!("{query}: {e}"), |l| l.module.write())
    };
    let row = "ROW `my-*b` = 1, `my-xb` = 2, `my-field.a` = 3";
    for (pattern, plain) in [
        ("`my-*`b", "`my-*b`"),
        ("`my-`*b", "`my-*b`, `my-xb`"),
        ("`my-field`.*", "`my-field.a`"),
    ] {
        for command in ["KEEP", "DROP"] {
            let columns = |list: &str| {
                let of = lowered(&format!("{row} | {command} {list}"));
                ["my-*b", "my-xb", "my-field.a"].map(|name| of.matches(name).count())
            };
            assert_eq!(columns(pattern), columns(plain), "{command} {pattern}");
        }
    }
    let boxed = |query: &str| lowered(query).to_lowercase().matches("unresolved").count();
    assert_eq!(boxed("ROW a = 1::`keyword`"), boxed("ROW a = 1::keyword"));
}

/// A `+` before parentheses is no operator, so the chain around it is one list.
#[test]
fn a_plus_before_a_condition_changes_nothing() {
    for query in [
        "FROM t | WHERE a == 1 OR (b == 2 OR c == 3)",
        "FROM t | WHERE a == 1 OR +(b == 2 OR c == 3)",
    ] {
        let lowered = lower(query, Context::default()).unwrap();
        assert_eq!(lowered.gave_up, None, "{query}");
        let module = lowered.module.write();
        assert_eq!(module.matches("\"any\"").count(), 1, "{module}");
    }
}

/// The stack of the browser's WASM module. A Windows or coverage build has
/// larger frames, as `opentide-cql`'s depth tests say. So has a debug build for
/// arm64 macOS: the tightest query here, `1 + (` 540 deep, needs about 1.06 MiB
/// there (measured by shrinking the stack until it overflowed, #5774) and
/// under 0.9 MiB before #5657. Twice the browser's stack still shows that the
/// depth limits hold what is deeper than the reader follows to a box.
#[cfg(not(any(coverage, windows, target_os = "macos")))]
const SMALL_STACK: usize = 1 << 20;
#[cfg(all(target_os = "macos", not(any(coverage, windows))))]
const SMALL_STACK: usize = 2 << 20;
#[cfg(any(coverage, windows))]
const SMALL_STACK: usize = 8 << 20;

/// Each shape nests about as deep as the parser reads. What is deeper than the reader
/// follows is a box in the module, and never the whole query.
#[test]
fn deep_and_long_queries_lower_on_a_small_stack() {
    let nested = |open: &str, inner: &str, close: &str, n: usize| {
        format!("{}{inner}{}", open.repeat(n), close.repeat(n))
    };
    let filter = |open: &str, inner: &str, close: &str, n: usize| {
        format!("FROM t | WHERE {}", nested(open, inner, close, n))
    };
    let eval = |open: &str, inner: &str, close: &str, n: usize| {
        format!("FROM t | EVAL x = {}", nested(open, inner, close, n))
    };
    let casts = format!("a{}", "::keyword".repeat(400));
    let forks = |inner: &str, n: usize| {
        let branch = nested("| FORK (WHERE b == 1 ", inner, ") (WHERE c == 1)", n);
        format!("FROM t {branch}")
    };
    let subqueries = |first: &str, inner: &str, last: &str, n: usize| filter(first, inner, last, n);
    let queries = [
        filter("NOT ", "a == 1", "", 1090),
        filter("NOT (b == 1 OR ", "a == 1", ")", 360),
        filter("b == 1 AND (c == 2 OR ", "a == 1", ")", 360),
        filter("NOT (x : \"a\" OR ", "a == 1", ")", 360),
        filter("NOT (TO_LOWER(a) == \"A\" OR ", "a == 1", ")", 360),
        filter("CASE(", "a == 1", ", true, false)", 540),
        filter("COALESCE(a == ", "b", ", true)", 360),
        filter("CIDR_MATCH(", "a", ", \"10.0.0.0/8\")", 540),
        filter("a LIKE CONCAT(", "a", ")", 540),
        filter("(", "a", " LIKE \"x*\")", 1090),
        filter("(", "a", " : \"x\")", 1090),
        filter("(", "a", " == true)", 1090),
        filter("TO_LOWER(", "a", ")", 540) + " == \"a\"",
        eval("- ", "a", "", 1090),
        eval("1 + (", "a", ")", 540),
        eval("(", "a", ")", 1090),
        format!("FROM t | EVAL x = a{}", "::keyword".repeat(1090)),
        format!("FROM t | EVAL x = a{}", "::datetime".repeat(1090)),
        eval("ABS(", "a", ")", 540),
        eval("NOPE(", "a", ")", 540),
        eval("ROUND(", "a", ", 2)", 540),
        eval("SUBSTRING(", "a", ", 1, 2)", 540),
        eval("DATE_TRUNC(1 day, ", "a", ")", 540),
        eval("DATE_DIFF(\"day\", ", "a", ", b)", 540),
        eval("CASE(a == 1, ", "b", ", c)", 540),
        eval("ABS(b == ", "a", ")", 360),
        format!("FROM t | STATS x = {}", nested("ABS(", "MAX(a)", ")", 540)),
        subqueries("a IN (FROM u | WHERE ", "a == 1", " | KEEP a)", 540),
        subqueries(
            "a IN (FROM u | STATS x = COUNT(*) WHERE ",
            "a == 1",
            " | KEEP x)",
            540,
        ),
        subqueries(
            "a IN (FROM u | INLINE STATS x = COUNT(*) WHERE ",
            "a == 1",
            " BY a | KEEP x)",
            540,
        ),
        subqueries("(", "a", " IN (FROM u | KEEP a))", 1090),
        subqueries(
            "a IN (FROM u | WHERE ",
            &format!("{casts} == \"a\""),
            " | KEEP a)",
            540,
        ),
        forks("| WHERE a == 1", 1090),
        forks(&format!("| EVAL x = {casts}"), 500),
        forks(
            &format!(
                "| WHERE {}",
                nested("CASE(", "a == 1", ", true, false)", 200)
            ),
            290,
        ),
        nested("FROM (", "FROM t", ")", 1090),
        nested("FROM x, (", "FROM t", ")", 1090),
        nested("FROM x, (", &format!("FROM t | EVAL x = {casts}"), ")", 500),
        // Long, and not deep as it is written.
        format!("FROM t{}", " | WHERE a == 1".repeat(2000)),
        format!("FROM t | WHERE {}a == 1", "a == 1 AND ".repeat(2000)),
        format!("FROM t | EVAL x = {}a", "a + ".repeat(5000)),
        format!("FROM t | EVAL x = {}a", "a + b * c - ".repeat(2000)),
    ];
    for query in queries {
        let start: String = query.chars().take(60).collect();
        let run = move || lower(&query, Context::default());
        let thread = std::thread::Builder::new().stack_size(SMALL_STACK);
        let lowered = thread.spawn(run).unwrap().join().unwrap();
        assert!(
            lowered.as_ref().is_ok_and(|l| l.gave_up.is_none()),
            "{start}: {:?}",
            lowered.map(|l| l.gave_up)
        );
    }
}

/// A call whose type or whose code depends on its arguments lowers each of them once. Were an
/// argument lowered a second time, for its type or for the box, each of these would take
/// 2^30 steps and more.
#[test]
fn a_call_lowers_each_argument_once() {
    let calls = [
        // With what the code needs, and without it.
        ("SUBSTRING(", ", 1, 2)"),
        ("SUBSTRING(", ", n)"),
        ("SUBSTRING(s, ", ")"),
        ("REPLACE(", ", \"a\", \"b\")"),
        ("REPLACE(", ", s, \"b\")"),
        ("REPLACE(s, ", ", \"b\")"),
        ("DATE_TRUNC(1 day, ", ")"),
        ("DATE_TRUNC(1 week, ", ")"),
        ("DATE_TRUNC(5 months, ", ")"),
        ("DATE_TRUNC(1, ", ")"),
        ("DATE_TRUNC(n, ", ")"),
        ("DATE_TRUNC(", ", d)"),
        ("BUCKET(", ", 1 day)"),
        ("BUCKET(", ", 5 months)"),
        ("BUCKET(", ", 10)"),
        ("BUCKET(", ", n)"),
        ("BUCKET(", ", 10, 0, 100)"),
        ("DATE_DIFF(\"day\", ", ", d)"),
        ("DATE_DIFF(\"day\", d, ", ")"),
        ("DATE_DIFF(s, ", ", d)"),
        ("DATE_EXTRACT(\"year\", ", ")"),
        ("DATE_EXTRACT(s, ", ")"),
        ("DATE_FORMAT(\"yyyy\", ", ")"),
        ("DATE_PARSE(\"yyyy\", ", ")"),
        ("DAY_NAME(", ")"),
        ("LOG(", ")"),
        ("LOG(", ", 2)"),
        ("LOG(2, ", ")"),
        ("CASE(", ", 1, 2)"),
        ("CASE(b, ", ", 2)"),
        ("CASE(b, 1, ", ")"),
        ("COALESCE(", ", s)"),
        ("COALESCE(s, ", ")"),
        ("GREATEST(", ", n)"),
        ("LEAST(n, ", ")"),
        ("CIDR_MATCH(", ", \"10.0.0.0/8\")"),
        ("CIDR_MATCH(", ", \"fe80::1%eth0\")"),
        ("CIDR_MATCH(", ", s)"),
        ("CIDR_MATCH(ip, ", ")"),
        ("FIELD_EXTRACT(", ", \"a\")"),
        ("FIELD_EXTRACT(s, ", ")"),
        ("MV_SORT(", ")"),
        ("MV_SORT(", ", \"DESC\")"),
        ("MV_SORT(", ", s)"),
        ("MV_UNION(", ", s)"),
        ("MV_UNION(s, ", ")"),
        ("MV_SLICE(", ", 0, 1)"),
        ("MV_SLICE(", ", -1)"),
        ("MV_SLICE(", ", 0, n)"),
        ("MV_SLICE(s, ", ", 1)"),
        ("MV_DEDUPE(", ")"),
        ("MV_CONCAT(", ", \",\")"),
        ("MV_MAX(", ")"),
    ];
    for (open, close) in calls {
        let call = format!("{}a{}", open.repeat(30), close.repeat(30));
        for query in [
            format!("FROM t | EVAL x = {call}"),
            format!("FROM t | WHERE {call}"),
            format!("FROM t | STATS x = MAX({call}) BY {call}"),
        ] {
            let lowered = lower(&query, Context::default());
            assert!(lowered.is_ok_and(|l| l.gave_up.is_none()), "{open}a{close}");
        }
    }
}

/// How many rows the end of a query keeps, with the limit that a rule gives it: 1,000 and at
/// most 10,000, and ten times and a thousand times that after the `STATS` of a `TS`.
#[test]
fn a_series_that_is_aggregated_keeps_more_rows() {
    let kept = |query: &str, limit: Option<u32>| {
        let made = lower(query, Context { limit }).expect("it parses");
        let module: serde_json::Value = serde_json::from_str(&made.module.write()).expect("JSON");
        let main = &module["plans"]["main"];
        let keep = if main["node"] == "keep" {
            main
        } else {
            &main["input"]
        };
        keep["n"]["value"].as_u64()
    };
    for (query, limit, rows) in [
        ("FROM m", None, 1_000),
        ("FROM m", Some(100_000), 10_000),
        ("FROM m | STATS c = COUNT(*) BY h", None, 1_000),
        ("TS m", None, 1_000),
        ("TS m | STATS c = COUNT(*) BY h", None, 10_000),
        ("TS m | STATS c = COUNT(*) BY h", Some(100_000), 100_000),
        (
            "TS m | STATS c = COUNT(*) BY h",
            Some(20_000_000),
            10_000_000,
        ),
        (
            "TS m | LIMIT 5000000 | STATS c = COUNT(*) BY h",
            None,
            10_000_000,
        ),
    ] {
        assert_eq!(kept(query, limit), Some(rows), "{query} {limit:?}");
    }
}

/// `null AND x` is null in the condition that chooses rows, and only there. A
/// query after `IN` is read by itself: what it has changes nothing of the
/// condition around it, and it takes nothing from there.
#[test]
fn a_subquery_keeps_to_itself() {
    let nulled = |query: &str| {
        let module = lower(query, Context::default()).unwrap().module.write();
        module.matches(r#"{"lit":true}"#).count()
    };
    let sub = "a IN (FROM u | WHERE b == 1 | KEEP b)";
    let null = "NOT (null AND c == 1)";
    assert_eq!(nulled(&format!("FROM t | WHERE {null} OR {sub}")), 1);
    assert_eq!(nulled(&format!("FROM t | WHERE {sub} OR {null}")), 1);
    let eval = "FROM t | WHERE a IN (FROM u | EVAL z = (null AND n == 7) | KEEP z)";
    assert_eq!(nulled(eval), 0);
}

/// `-x` and `%` are written as the profile's row says, and where that is too large the
/// engine is asked for the operator.
#[test]
fn an_operator_over_an_operand_too_large_to_write_is_asked_of_the_engine() {
    let module = |items: usize, before: &str, after: &str| {
        let list = vec!["1"; items].join(",");
        let query = format!("FROM t | EVAL x = {before}[{list}]{after}");
        lower(&query, Context::default()).unwrap().module.write()
    };
    for (before, after, asked) in [("-", "", r#""box":"-""#), ("", " % 2", r#""box":"%""#)] {
        assert!(!module(10, before, after).contains(asked), "{asked}");
        assert!(module(64_000, before, after).contains(asked), "{asked}");
    }
}

/// Without a key, Elasticsearch takes a row that meets the condition of a `PRESENT` for a value
/// of it, or does not, as the rows are split: it is asked (#6242). With a key, or without a
/// condition, it looks at the value.
#[test]
fn a_present_with_a_condition_and_no_key_is_asked_of_the_engine() {
    let module = |stats: &str| {
        let query = format!("FROM t | {stats}");
        lower(&query, Context::default()).unwrap().module.write()
    };
    for name in ["PRESENT", "ABSENT"] {
        let box_of = format!(r#""box":"{name}""#);
        for stats in [
            format!("STATS p = {name}(a) WHERE id == 5, n = COUNT(*)"),
            format!("INLINE STATS p = {name}(a) WHERE id == 5, n = COUNT(*)"),
            format!(
                "STATS p = {name}(a) WHERE id == 5, n = COUNT(*) BY BUCKET(@timestamp, 1 hour)"
            ),
            format!("STATS p = {name}(a), n = COUNT(*)"),
        ] {
            let of = module(&stats);
            let asked = stats.contains("WHERE") && !stats.contains(" BY ");
            assert_eq!(of.contains(&box_of), asked, "{stats}: {of}");
        }
    }
}

/// A box of a call says that its arguments decide it, unless the function reads
/// more: then it says so, or has the event's row among its arguments.
#[test]
fn a_box_of_a_call_says_what_it_reads() {
    let module = |value: &str| {
        let query = format!("FROM t | EVAL x = {value}");
        lower(&query, Context::default()).unwrap().module.write()
    };
    for (value, says) in [
        (
            "DECAY(a, 1, 2)",
            r#""reads":"args","same_answer":"always","on_failure":"missing""#,
        ),
        (
            "FIELD_EXTRACT(f, \"k\")",
            r#""reads":"args","same_answer":"always","on_failure":"missing""#,
        ),
        // An inference error fails the query. What a box does not say of its
        // answer is the worst case.
        (
            "TEXT_EMBEDDING(a, \"m\")",
            r#""why":"closed","on_failure":"fail""#,
        ),
        (
            "EMBEDDING(a, \"m\")",
            r#""why":"closed","on_failure":"fail""#,
        ),
        // Nothing said of what it reads is all that it may.
        ("SCORE(a)", r#""why":"closed","same_answer":"run""#),
        (
            "TRANGE(1 hour)",
            r#""why":"unsupported","same_answer":"run""#,
        ),
        ("KQL(\"a:1\", {\"o\": 1})", r#""args":[{"row":true}"#),
        ("TBUCKET(a)", r#""args":[{"row":true}"#),
        // Each may read the time of the run: `now-1d`.
        ("KQL(\"a:1\", {\"o\": 1})", r#""same_answer":"run""#),
        ("QSTR(\"a:1\", {\"o\": 1})", r#""same_answer":"run""#),
        ("TBUCKET(a)", r#""same_answer":"run""#),
    ] {
        let of = module(value);
        assert!(of.contains(says), "{value}: {of}");
    }
}

/// A part whose value the text does not give is a box of its text, which has
/// the event's row where the part names a column.
#[test]
fn a_part_that_is_not_read_takes_the_row_where_it_names_a_column() {
    let module = |value: &str| {
        let query = format!("FROM t | EVAL x = {value}");
        lower(&query, Context::default()).unwrap().module.write()
    };
    let said = r#""why":"unresolved","reads":"args","same_answer":"always","on_failure":"missing""#;
    for (value, args) in [("?p", r#""args":[]"#), ("a.?p", r#""args":[{"row":true}]"#)] {
        let of = module(value);
        assert!(of.contains(&format!("{args},{said}")), "{value}: {of}");
    }
}

/// A function that writes an argument several times writes a large one once: a
/// query with such calls inside each other stays small, and does not double with
/// each.
#[test]
fn calls_inside_each_other_do_not_double() {
    for (open, close, levels) in [
        ("EXP(", ")", 9),
        ("GREATEST(", ", b)", 7),
        ("LEAST(b, ", ")", 7),
        // The innermost column is written as a text, which is a level of its own.
        ("LOCATE(", ", \"a\")", 7),
        ("MV_SORT(", ")", 8),
        ("MV_UNION(", ", b)", 7),
        ("MV_SLICE(", ", 0, 1)", 9),
        ("SUBSTRING(", ", -2)", 8),
        ("TO_LONG(", ")", 10),
        ("TO_LONG(TO_DATETIME(", "))", 4),
        ("TO_STRING(", ")", 9),
        ("MV_MIN(", ")", 10),
        ("MV_MAX(", ")", 10),
        ("RIGHT(", ", 2)", 9),
        ("MV_APPEND(", ", b)", 10),
        ("CLAMP(", ", 1, 2)", 9),
        ("SIGNUM(", ")", 13),
        ("CEIL(", ")", 8),
        ("FLOOR(", ")", 8),
        ("ROUND(", ")", 7),
        ("ROUND(", ", 2)", 4),
        ("MV_AVG(", ")", 13),
        ("TO_DOUBLE(TO_DATETIME(", "))", 4),
        ("DATE_DIFF(\"s\", ", ", b)", 10),
        ("DATE_PARSE(\"yyyy\", ", ")", 11),
        // A quotient of a column of no known type writes its sides once more than a
        // quotient by a number does: six levels of the limit of 64 for each, so ten.
        ("1 / (", ")", 10),
    ] {
        let (open, close) = (open.repeat(levels), close.repeat(levels));
        let query = format!("FROM t | EVAL x = {open}a{close}");
        let lowered = lower(&query, Context::default()).unwrap();
        assert!(lowered.mended.is_empty(), "{query}: {:?}", lowered.mended);
        let module = lowered.module.write();
        // The box that a call becomes where its row does not fit.
        assert!(!module.contains(r#""set":[["x",{"box""#), "{query}");
        assert!(module.len() < 60_000, "{query}: {} bytes", module.len());
    }
}

/// A match of a value whose type only the mapping says writes it once where it is large: with
/// such matches inside each other a query does not grow four times with each.
#[test]
fn matches_inside_each_other_do_not_double() {
    for (open, close) in [
        ("CASE(", " : \"1\", b, c)"),
        ("ROUND(CASE(", " : \"1\", b, c))"),
        ("GREATEST(CASE(", " : \"1\", b, c), d)"),
        ("CASE(MATCH(", ", \"true\"), b, c)"),
    ] {
        let size = |levels: usize| {
            let query = format!(
                "FROM t | WHERE {}a{} : \"1\"",
                open.repeat(levels),
                close.repeat(levels)
            );
            lower(&query, Context::default())
                .unwrap()
                .module
                .write()
                .len()
        };
        for levels in [2, 4, 8, 40] {
            let size = size(levels);
            assert!(size < 60_000, "{levels} of {open}: {size} bytes");
        }
    }
}

/// Calls inside each other are no box up to about as many levels as a module has
/// room for: a small argument is written out, and a held one that is itself a
/// held result costs few levels more.
#[test]
fn usual_nesting_is_no_box() {
    for (open, close, levels) in [
        ("", " / b", 8),
        ("EXP(", ")", 9),
        ("MV_APPEND(", ", b)", 10),
        // What is sorted is given as a column holds it, one value and not a list of one.
        ("MV_SORT(", ")", 8),
        ("MV_AVG(", ")", 13),
        ("SIGNUM(", ")", 13),
        ("CEIL(", ")", 8),
        ("FLOOR(", ")", 8),
        ("ROUND(", ")", 7),
        ("ROUND(", ", 2)", 4),
        ("MV_MIN(", ")", 10),
        ("MV_UNION(", ", b)", 7),
        ("GREATEST(", ", b)", 7),
    ] {
        let (open, close) = (open.repeat(levels), close.repeat(levels));
        let query = format!("FROM t | EVAL x = {open}a{close}");
        let lowered = lower(&query, Context::default()).unwrap();
        assert_eq!(lowered.gave_up, None, "{query}");
        assert!(lowered.mended.is_empty(), "{query}: {:?}", lowered.mended);
    }
}

/// Kibana writes a bucket of the time picker's range twice: beside the
/// aggregates it is the key.
#[test]
fn a_key_with_parameters_is_repeated_beside_the_aggregates() {
    let bucket = "BUCKET(ts, 100, ?_tstart, ?_tend)";
    let query = format!("FROM t | STATS c = COUNT(*), b = {bucket} BY {bucket}");
    let module = lower(&query, Context::default()).unwrap().module.write();
    let key = format!(r#"["b",{{"field":"{bucket}""#);
    assert!(module.contains(&key), "{module}");
}

/// The engine does not compute a casing that it compares with a text it works
/// out first, so neither does the module: `TO_LOWER` of the Kelvin sign is `k`.
#[test]
fn a_casing_compared_with_a_computed_text_is_asked_as_it_is_written() {
    for query in [
        r#"TO_LOWER(y) == TO_LOWER("K")"#,
        r#"TO_UPPER("k") != TO_UPPER(y)"#,
        r#"TO_LOWER(y) == CONCAT("", "k")"#,
    ] {
        let query = format!("FROM t | WHERE {query}");
        let module = lower(&query, Context::default()).unwrap().module.write();
        assert!(!module.contains(r#""call":"lower""#), "{query}: {module}");
        assert!(!module.contains(r#""call":"upper""#), "{query}: {module}");
    }
}

/// The box of such a comparison holds every part of it, so an `AND` within
/// what is under the casing is kept.
#[test]
fn a_casing_over_a_condition_compared_with_a_computed_text_translates() {
    let cased = "TO_LOWER(CASE(a == 1 AND b == 2, c, d))";
    for query in [
        format!(r#"{cased} == to_lower("X")"#),
        format!(r#"{cased} != CONCAT("a", "b")"#),
        format!(r#"{cased} == "a"::keyword"#),
        format!(r#"{cased} == ["a"]"#),
        format!(r#"{cased} == to_lower("X") OR e == 1"#),
    ] {
        let query = format!("FROM t | WHERE {query}");
        let lowered = lower(&query, Context::default()).unwrap();
        assert_eq!(lowered.gave_up, None, "{query}");
    }
}

/// `"10.0.0.0"` is an address and a version, `"2024-01-01"` a date and one, and a
/// version is not ordered as a text is: only the mapping says which a value that
/// is no address and no date has. A `version` column orders what is no version after
/// all that are, so `"1.2.x"` has another place in it too. `"abc"` has the same in both.
#[test]
fn the_order_of_a_text_that_a_version_orders_otherwise_goes_by_the_mapping() {
    for (query, open) in [
        (r#"v < "10.0.0.0""#, true),
        (r#""10.0.0.0" >= v"#, true),
        (r#"v < "10""#, true),
        (r#"v < "1.0.0-beta""#, true),
        (r#"v < "2.1+build.5""#, true),
        (r#"v < "fe80::1""#, false),
        (r#"v < "2024-01-01""#, true),
        (r#"v < "10-abc""#, true),
        (r#"v < "10..1""#, true),
        (r#"v < ".1""#, true),
        (r#"v < "1.""#, true),
        (r#"v < "-1""#, true),
        (r#"v < "1a""#, true),
        (r#"v < "1.2.x""#, true),
        (r#"v > """#, true),
        (r#"v < "v1.2""#, false),
        (r#"v < "abc""#, false),
    ] {
        let query = format!("FROM t | WHERE {query}");
        let module = lower(&query, Context::default()).unwrap().module.write();
        assert_eq!(
            module.contains(r#""id":"esql:mapping:v""#),
            open,
            "{query}: {module}"
        );
    }
}

/// Elasticsearch orders no vectors, so what such an order says is the engine's.
#[test]
fn the_order_of_a_vector_is_a_box() {
    for query in ["TO_DENSE_VECTOR(x) < 1", "1 < TO_DENSE_VECTOR(x)"] {
        let query = format!("FROM t | WHERE {query}");
        let module = lower(&query, Context::default()).unwrap().module.write();
        let sign = if query.contains(") <") { "<" } else { ">" };
        assert!(
            module.contains(&format!(r#""box":"{sign}""#)),
            "{query}: {module}"
        );
    }
}

/// The engine makes one `IN` of the tests of one casing for two texts in an
/// `OR`, and computes the casing. It rewrites a comparison wherever it stands,
/// so one within another operand of several is read as it is read alone.
#[test]
fn an_or_computes_a_casing_that_it_tests_for_two_texts() {
    for (query, computed) in [
        (r#"TO_LOWER(y) == "a" OR TO_LOWER(y) == "b""#, true),
        (r#"TO_LOWER(y) IN ("a") OR "b" == TO_LOWER(y)"#, true),
        (
            r#"TO_LOWER(y) LIKE "a" OR TO_LOWER(y) RLIKE ("b", "b")"#,
            true,
        ),
        (r#"TO_LOWER(y) IN ("a", "b") OR TO_LOWER(y) == "a""#, true),
        (r#"TO_LOWER(y) == "a" OR TO_LOWER(y) == "a""#, false),
        (r#"TO_LOWER(y) == "a" OR TO_UPPER(y) == "B""#, false),
        (
            r#"CASE(TO_LOWER(y) == "A", 1, 0) == 1 OR CASE(TO_LOWER(y) == "A", 1, 0) == 2"#,
            false,
        ),
    ] {
        let query = format!("FROM t | WHERE {query}");
        let module = lower(&query, Context::default()).unwrap().module.write();
        assert_eq!(
            module.contains(r#""call":"lower""#),
            computed,
            "{query}: {module}"
        );
    }
}

/// A cast to a type that has no conversion is a box of its text, which has the
/// event's row, as the text names a column.
#[test]
fn an_unknown_cast_of_a_column_takes_the_row() {
    let query = "FROM t | EVAL x = a::nope";
    let module = lower(query, Context::default()).unwrap().module.write();
    assert!(
        module.contains(r#""box":"a::nope","args":[{"row":true}]"#),
        "{module}"
    );
}

/// The last place of a slice may be the greatest whole number there is.
#[test]
fn a_slice_to_the_greatest_place_lowers() {
    let query = "FROM t | EVAL r = MV_SLICE(x, 0, 9223372036854775807)";
    let module = lower(query, Context::default()).unwrap().module.write();
    assert!(module.contains(r#""call":"slice""#), "{module}");
}

/// An `IN` of one value is `==`. The engine does not compute a casing beside a
/// text: it compares with the case of ASCII ignored, whichever side the casing
/// is on. Beside what is no text and names no column it is asked the `IN` as
/// written. Two values are compared as they are, the casing computed.
#[test]
fn an_in_of_one_value_beside_a_casing_is_compared_as_the_engine_does() {
    for (query, says) in [
        (r#"TO_LOWER(s) IN ("k")"#, r#""case":"ascii""#),
        (r#""k" IN (TO_LOWER(s))"#, r#""case":"ascii""#),
        (r#"TO_UPPER(s) IN ("K")"#, r#""case":"ascii""#),
        (
            r#"TO_LOWER(s) IN (CONCAT("", "k"))"#,
            r#""box":"TO_LOWER(s) IN (CONCAT(\"\", \"k\"))""#,
        ),
        (
            r#"CONCAT("", "k") IN (TO_LOWER(s))"#,
            r#""box":"CONCAT(\"\", \"k\") IN (TO_LOWER(s))""#,
        ),
        (r#"TO_LOWER(s) IN ("k", "a")"#, r#""call":"lower""#),
        (r#"TO_LOWER(s) IN (t)"#, r#""call":"lower""#),
        // Right under a `NOT` the engine rewrites the test, and the box asks the
        // `NOT` as well, not the `IN` alone.
        (
            r#"NOT TO_LOWER(s) IN (CONCAT("", "K"))"#,
            r#""box":"NOT (TO_LOWER(s) IN (CONCAT(\"\", \"K\")))""#,
        ),
        (
            r#"NOT (TO_LOWER(s) NOT IN (CONCAT("", "K")))"#,
            r#""box":"NOT (TO_LOWER(s) NOT IN (CONCAT(\"\", \"K\")))""#,
        ),
    ] {
        let query = format!("FROM t | WHERE {query}");
        let module = lower(&query, Context::default()).unwrap().module.write();
        assert!(module.contains(says), "{query}: {module}");
    }
}

/// A tuple against a query is asked of the engine, whatever its values are: the
/// box answers by its arguments alone, and says so.
#[test]
fn an_in_of_tuples_is_a_box_that_depends_on_its_arguments() {
    let query = "FROM t | WHERE (a, b) IN (FROM u | KEEP a, b)";
    let module = lower(query, Context::default()).unwrap().module.write();
    assert!(
        module.contains(r#""box":"IN","args":[{"field":"a""#),
        "{module}"
    );
    assert!(
        module.contains(r#""reads":"args","same_answer":"always","on_failure":"missing""#),
        "{module}"
    );
}

/// Whether a part of a query reads nothing of the row, as `meaning::row_free`
/// says.
fn reads_no_row(of: &opentide_esql::reading::Expr) -> bool {
    use opentide_esql::reading::{Kind, Says};
    match &of.says {
        Says::Null | Says::Bool(_) | Says::Number(_) | Says::Text(_) | Says::Interval(..) => true,
        Says::List(items) => items.iter().all(|(_, item)| reads_no_row(item)),
        Says::Minus(x) | Says::Cast(x, _) | Says::Not(x) | Says::IsNull(x, _) => reads_no_row(x),
        Says::Chain(first, rest) => {
            reads_no_row(first) && rest.iter().all(|(_, step)| reads_no_row(step))
        }
        Says::Call(call) => {
            call.kind != Kind::Aggregate
                && !matches!(
                    call.name.as_str(),
                    "match" | "match_phrase" | "kql" | "qstr"
                )
                && call.args.iter().all(reads_no_row)
        }
        Says::Compare(_, left, right) => reads_no_row(left) && reads_no_row(right),
        Says::In(x, _, values) => reads_no_row(x) && values.iter().all(reads_no_row),
        Says::Like(like) => reads_no_row(&like.of) && like.patterns.iter().all(reads_no_row),
        Says::All(parts) | Says::Any(parts) => parts.iter().all(reads_no_row),
        _ => false,
    }
}

/// The expression and every part of it.
fn each_part<'a>(
    of: &'a opentide_esql::reading::Expr,
    found: &mut Vec<&'a opentide_esql::reading::Expr>,
) {
    use opentide_esql::reading::Says;
    found.push(of);
    match &of.says {
        Says::List(items) => {
            for (_, item) in items {
                each_part(item, found);
            }
        }
        Says::Minus(x) | Says::Cast(x, _) | Says::Not(x) | Says::IsNull(x, _) => {
            each_part(x, found);
        }
        Says::Chain(first, rest) => {
            each_part(first, found);
            for (_, step) in rest {
                each_part(step, found);
            }
        }
        Says::Call(call) => {
            for arg in &call.args {
                each_part(arg, found);
            }
        }
        Says::Compare(_, left, right) | Says::Match(left, right) => {
            each_part(left, found);
            each_part(right, found);
        }
        Says::In(x, _, values) => {
            each_part(x, found);
            for value in values {
                each_part(value, found);
            }
        }
        Says::InQuery(x, _, _) => each_part(x, found),
        Says::InTuples(operands, _) | Says::All(operands) | Says::Any(operands) => {
            for operand in operands {
                each_part(operand, found);
            }
        }
        Says::Like(like) => {
            each_part(&like.of, found);
            for part in &like.patterns {
                each_part(part, found);
            }
        }
        _ => {}
    }
}

/// The proofs of a comparison take it (`fits::named_free`) that the reader says
/// an expression names a column wherever it reads the row: a part that reads no
/// row has no name in it.
#[test]
fn a_part_that_reads_no_row_names_no_column() {
    use opentide_esql::reading::{Does, read};
    let mut queries: Vec<String> = crate::corpus_of("esql", opentide_esql::parses)
        .into_iter()
        .map(|(_, query)| query)
        .collect();
    queries.extend(
        [
            "FROM t | WHERE TO_LOWER(a) == \"k\" AND 1 < 2",
            "FROM t | WHERE a == CONCAT(\"a\", b) OR NOT (c != 1)",
            "FROM t | EVAL x = a == 1, y = 1 == 2, z = TO_LOWER(\"A\") == TO_LOWER(b)",
            "FROM t | WHERE (a == 1) == true AND NOT NOT (b == 2)",
            "FROM t | WHERE \"::ffff:10.0.0.1\" == v OR v < \"10.0.0.0\"",
            "ROW a = 1 | WHERE a == 1 AND null == 1",
        ]
        .map(String::from),
    );
    let mut checked = 0;
    for query in &queries {
        let Ok(Some(read)) = read(query) else {
            continue;
        };
        let mut parts = Vec::new();
        for step in &read.main.steps {
            match &step.does {
                Does::Where(of) => each_part(of, &mut parts),
                Does::Eval(fields) | Does::Row(fields) => {
                    for field in fields {
                        each_part(&field.value, &mut parts);
                    }
                }
                _ => {}
            }
        }
        for part in parts {
            checked += 1;
            assert!(
                !(reads_no_row(part) && part.has_name),
                "{query}: {part:?} reads no row and has a name"
            );
        }
    }
    assert!(checked > 100, "{checked} parts checked");
}

/// Which branch of a `FORK` or subquery of a `FROM` gives its rows first is open only where a
/// command or the end of the query reads the order behind it.
#[test]
fn the_first_branch_is_open_only_where_the_order_is_read() {
    let asks = |query: &str| {
        let module = lower(query, Context::default()).unwrap().module.write();
        module.contains("esql:fork:") || module.contains("esql:subquery:")
    };
    for (query, is_open) in [
        ("FROM t | FORK (SORT a) (SORT b)", true),
        ("FROM t | FORK (SORT a) (WHERE b > 1)", true),
        ("FROM t | SORT a | FORK (WHERE b < 1) (WHERE b > 1)", true),
        ("FROM t | FORK (WHERE b < 1) (WHERE b > 1)", false),
        (
            "FROM t | FORK (SORT a) (SORT b) | STATS c = COUNT(*)",
            false,
        ),
        ("FROM t | FORK (SORT a) (SORT b) | SORT c | LIMIT 2", false),
        ("FROM t | FORK (SORT a | LIMIT 2) (SORT b | LIMIT 2)", false),
        (
            "FROM t | FORK (SORT a | LIMIT 2) (SORT b | LIMIT 2) | LIMIT 3",
            true,
        ),
        (
            "FROM t | FORK (SORT a | LIMIT 600) (SORT b | LIMIT 600)",
            true,
        ),
        ("FROM t | FORK (LIMIT 5 | SORT a) (WHERE b > 1)", true),
        (
            "FROM t | SORT a | FORK (STATS c = COUNT(*)) (STATS d = MAX(b))",
            false,
        ),
        (
            "FROM t | SORT a | LIMIT 3 | FORK (EVAL b = 1) (EVAL c = 1)",
            false,
        ),
        ("FROM (FROM t | SORT a), (FROM u) | LIMIT 2", true),
        (
            "FROM (FROM t | SORT a), (FROM u) | STATS c = COUNT(*)",
            false,
        ),
    ] {
        assert_eq!(asks(query), is_open, "{query}");
    }
}

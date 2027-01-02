//! Queries that parse and that a module can't say in full. What it can't say is
//! a box with its text: never the whole query as one box, and never a part that
//! is gone without a word.

use opentide_lower::language::{self, Given};
use opentide_lower::session::Lowered;

fn lower(language: &str, query: &str) -> Lowered {
    language::lower(language, query, &Given::default()).unwrap_or_else(|e| panic!("{query}: {e}"))
}

/// Each of these lost what it does not read, or the text of a definition, before.
#[test]
fn what_a_call_or_a_stage_does_not_read_is_in_its_box() {
    let queries = [
        // A box says which `let` it reads, and what that is.
        (
            "kql",
            "let a = 5; T | evaluate foo(a)",
            vec!["evaluate foo(a)", "let a = 5;"],
        ),
        // `f` of another workspace is not the `f` of this one.
        (
            "kql",
            r#"workspace("w").f(1) | where a == 1"#,
            vec![r#"workspace(\"w\").f(1)"#],
        ),
        (
            "kql",
            r#"union workspace("w").f(b or c), T"#,
            vec![r#"workspace(\"w\").f(b or c)"#],
        ),
        (
            "kql",
            r#"externaldata(a: string)["one.csv", "two.csv"]"#,
            vec!["two.csv"],
        ),
        // A box in the body of a function names a parameter: the call has its value.
        (
            "kql",
            "let f = (e: string) { T | foo e }; f(not(a or b))",
            vec!["foo e", "f(not(a or b))"],
        ),
        // An argument more than `g` takes.
        (
            "kql",
            "let g = (e: long) { e + 1 }; T | extend x = g(1, b)",
            vec!["g(1, b)"],
        ),
        (
            "kql",
            "let h = (t: (a: long), n: long) { t | take n }; T | where c == 7 | invoke h(1, 2)",
            vec!["invoke h(1, 2)", r#""field":"c""#],
        ),
        // A row that is short.
        (
            "kql",
            r#"datatable(a: long, b: string)[1, "x", 2]"#,
            vec![r#"[1, \"x\", 2]"#],
        ),
        ("kql", "T | invoke z(k=5)", vec!["k=5"]),
        ("kql", "T | union not(a or b)", vec![r#""box":"not""#]),
        (
            "spl",
            "index=a | rename `f(b or c)` AS d",
            vec!["`f(b or c)` AS d"],
        ),
        // What is divided by zero: the quotient depends on it.
        (
            "powerquery",
            "a = 1 | let x = (!b) / 0",
            vec![r#""field":"b""#],
        ),
        (
            "powerquery",
            "a = 1 | let x = zzq / 0",
            vec![r#""field":"zzq""#],
        ),
        ("s1ql", "zzq / 0 = 'x'", vec![r#""field":"zzq""#]),
        ("spl", "index=a | `m(1, b)` | stats count", vec!["1, b"]),
        ("spl", "index=a `m(1, b)`", vec!["1, b"]),
        (
            "spl",
            "index=a | eval c=`m(1, b)` | search c=1",
            vec!["1, b"],
        ),
        (
            "spl",
            "index=a | fillnull value=f(b or c) d",
            vec!["f(b or c)"],
        ),
        (
            "sigma",
            "title: a\nlogsource:\n  product: windows\ndetection:\n  s:\n    a: b\n  condition: s | count() by c > 7\n",
            vec!["count() by c > 7"],
        ),
        // `LAST` takes two arguments, and `max` one. The engine is asked of the whole `STATS`.
        (
            "esql",
            "FROM l | STATS x = LAST(a, b, c > 7 AND d > 8)",
            vec![r#""box":"STATS""#, "x = LAST(a, b, c > 7 AND d > 8)"],
        ),
        (
            "yaral",
            r#"rule r { meta: a = "b" events: $e.metadata.event_type = "X" $e.principal.hostname = $h match: $h over 5m outcome: $a = max($e.principal.port, $e.target.port) condition: $e }"#,
            vec![r#""box":"yaral""#, r#""field":"target.port""#],
        ),
        // A parameter, whose box is called what the query writes.
        ("esql", "FROM l | WHERE x == ?who", vec![r#""box":"?who""#]),
    ];
    for (language, query, says) in queries {
        let lowered = lower(language, query);
        assert_eq!(lowered.gave_up, None, "{query}");
        assert!(lowered.mended.is_empty(), "{query}: {:?}", lowered.mended);
        let module = lowered.module.write();
        for part in says {
            assert!(module.contains(part), "{query}: no {part} in {module}");
        }
    }
}

/// A call with more arguments than its page has is a box with all of them: the
/// extra one is a field of the event that the module would else not read, and
/// the call would be a call of the others (#5453).
#[test]
fn a_yaral_call_with_an_argument_more_than_its_page_has_is_a_box_with_all_of_them() {
    let ts = "$e.metadata.event_timestamp.seconds";
    // The page's arguments of each, then one more that reads a field.
    let calls = [
        format!(r#"timestamp.get_hour({ts}, "UTC", $e.target.hostname) = 1"#),
        format!(r#"timestamp.get_minute({ts}, "UTC", $e.target.hostname) = 1"#),
        format!(r#"timestamp.get_date({ts}, "UTC", $e.target.hostname) = "x""#),
        format!(r#"timestamp.get_day_of_week({ts}, "UTC", $e.target.hostname) = 1"#),
        format!(r#"timestamp.get_week({ts}, "UTC", $e.target.hostname) = 1"#),
        format!(r#"timestamp.get_timestamp({ts}, "DATE", "UTC", $e.target.hostname) = "x""#),
        format!(r#"timestamp.as_unix_seconds({ts}, "UTC", $e.target.hostname) = 1"#),
        r#"math.round($e.network.sent_bytes, 2, $e.target.port) = 1"#.to_owned(),
        r#"cast.as_string($e.network.sent_bytes, "d", $e.target.hostname) = "x""#.to_owned(),
        r#"math.abs($e.network.sent_bytes, $e.target.port) = 1"#.to_owned(),
        r#"math.pow($e.network.sent_bytes, 2, $e.target.port) = 1"#.to_owned(),
        r#"strings.to_lower($e.principal.hostname, $e.target.hostname) = "x""#.to_owned(),
        r#"strings.trim($e.principal.hostname, " ", $e.target.hostname) = "x""#.to_owned(),
    ];
    for call in &calls {
        let query =
            format!(r#"rule r {{ events: $e.metadata.event_type = "X" {call} condition: $e }}"#);
        let lowered = lower("yaral", &query);
        assert_eq!(lowered.gave_up, None, "{query}");
        assert!(lowered.mended.is_empty(), "{query}: {:?}", lowered.mended);
        let module = lowered.module.write();
        let name = call.split('(').next().unwrap_or_default();
        assert!(
            module.contains(r#""box":"yaral""#) && module.contains(&format!("{name}(")),
            "{query}: no box yaral of {name} in {module}"
        );
        assert!(
            module.contains(r#""field":"target.hostname""#)
                || module.contains(r#""field":"target.port""#),
            "{query}: the extra argument is not read in {module}"
        );
    }
}

/// What the meaning has no value for is the box `yaral` of the call, told what
/// the call reads and then its text, never a box named after the function
/// (#5246, C1, C3, C4, C6, C7).
#[test]
fn a_yaral_call_without_a_value_is_the_box_yaral_of_the_part() {
    let ts = "$e.metadata.event_timestamp.seconds";
    let queries = [
        // No row: the function is not one.
        (
            r#"zzz.fn($e.principal.hostname) = "x""#.to_owned(),
            "zzz.fn(",
        ),
        // A word, or a name, beside a function that takes none.
        (
            r#"strings.to_lower(avg) = "x""#.to_owned(),
            "strings.to_lower(avg)",
        ),
        (
            r#"strings.to_lower(a: $e.principal.hostname) = "x""#.to_owned(),
            "strings.to_lower(a:",
        ),
        // `nocase` after a function other than `re.regex`.
        (
            r#"strings.contains($e.principal.hostname, "a") nocase"#.to_owned(),
            "nocase",
        ),
        (
            r#"strings.to_lower($e.principal.hostname) nocase = "x""#.to_owned(),
            "strings.to_lower(",
        ),
        // A zone that the page does not take, or a name without an area.
        (format!(r#"timestamp.get_hour({ts}, "PST") = 1"#), "PST"),
        (format!(r#"timestamp.get_hour({ts}, "CET") = 1"#), "CET"),
    ];
    for (call, text) in queries {
        let query =
            format!(r#"rule r {{ events: $e.metadata.event_type = "X" {call} condition: $e }}"#);
        let lowered = lower("yaral", &query);
        assert_eq!(lowered.gave_up, None, "{query}");
        assert!(lowered.mended.is_empty(), "{query}: {:?}", lowered.mended);
        let module = lowered.module.write();
        assert!(
            module.contains(r#""box":"yaral""#),
            "{query}: no box yaral in {module}"
        );
        assert!(
            module.contains(text),
            "{query}: the text {text} is not in {module}"
        );
        let name = call.split('(').next().unwrap_or_default();
        if name.contains('.') {
            assert!(
                !module.contains(&format!(r#""box":"{name}""#)),
                "{query}: a box named {name} in {module}"
            );
        }
    }
}

/// A time that is no whole number is the box, and a zone is `GMT` where the
/// call names none (#5246, C6, C7).
#[test]
fn a_yaral_time_is_a_whole_number_of_seconds_in_gmt_by_default() {
    let ts = "$e.metadata.event_timestamp.seconds";
    let rule = |call: &str| {
        format!(r#"rule r {{ events: $e.metadata.event_type = "X" {call} condition: $e }}"#)
    };
    let lowered = lower("yaral", &rule(&format!("timestamp.get_hour({ts}) = 1")));
    assert_eq!(lowered.gave_up, None);
    let module = lowered.module.write();
    assert!(module.contains(r#""zone":"GMT""#), "{module}");
    assert!(!module.contains(r#""zone":"UTC""#), "{module}");
    // What is no whole number has no value: the choice is of the type, and
    // its other case is the box.
    assert!(module.contains(r#""call":"type_of""#), "{module}");
    assert!(module.contains(r#""box":"yaral""#), "{module}");
    // A written zone, a zone with an area and an offset are taken.
    for zone in ["UTC", "GMT", "Europe/London", "-8", "+5:30"] {
        let lowered = lower(
            "yaral",
            &rule(&format!(r#"timestamp.get_hour({ts}, "{zone}") = 1"#)),
        );
        assert_eq!(lowered.gave_up, None, "{zone}");
        let module = lowered.module.write();
        assert!(module.contains(r#""call":"date_part""#), "{zone}: {module}");
    }
}

/// A function that only the vendor answers is told each argument as a list of
/// its name, where it has one, and its value (#5246, C2).
#[test]
fn a_yaral_function_of_the_vendor_is_told_each_argument_as_a_list() {
    let query = r#"rule r { events: $e.metadata.event_type = "X" hash.fingerprint2011($e.principal.hostname) = 1 condition: $e }"#;
    let lowered = lower("yaral", query);
    assert_eq!(lowered.gave_up, None);
    let module = lowered.module.write();
    assert!(
        module.contains(r#""box":"hash.fingerprint2011""#),
        "{module}"
    );
    assert!(module.contains(r#""call":"list""#), "{module}");
}

/// A metrics function is told its filter as it is written, not whether it holds
/// of the event, and the wildcard `*` is no text `"*"` (#5246).
#[test]
fn a_yaral_metric_is_told_its_filter_as_it_is_written() {
    let module = |filter: &str, user: &str| {
        let query = format!(
            "rule r {{ events: $e.metadata.event_type = \"NETWORK_CONNECTION\" \
             $e.principal.asset.ip = $ip match: $ip over 1d \
             outcome: $m = max(metrics.network_bytes_outbound(period:1d, window:30d, \
             metric:value_sum, agg:max, principal.asset.ip:{user}, filter:{filter})) \
             condition: $e and $m > 1 }}"
        );
        let lowered = lower("yaral", &query);
        assert_eq!(lowered.gave_up, None, "{query}");
        assert!(lowered.mended.is_empty(), "{query}: {:?}", lowered.mended);
        lowered.module.write()
    };
    let ten = module("value_sum > 10", "$ip");
    assert!(ten.contains(r#""const":"value_sum > 10""#), "{ten}");
    assert!(module("value_sum > 20", "$ip").contains(r#""const":"value_sum > 20""#));
    let any = module("value_sum > 10", "*");
    assert!(!any.contains(r#""const":"*""#), "{any}");
    let text = module("value_sum > 10", "\"*\"");
    assert!(text.contains(r#""const":"*""#), "{text}");
}

/// A YARA-L part that a module would say wrongly is a box with its text.
#[test]
fn what_yaral_would_say_wrongly_is_in_its_box() {
    let queries = [
        // An aggregate reads an `any` over the rows of its group, where no
        // element of the test around it stands.
        (
            r#"rule r { events: $e.principal.hostname = $h $x = $e.b $f.a = $h match: $h over 5m outcome: $o = (count_distinct((math.abs(strings.to_lower(any $e.principal.ip)) and not $e.d = 1)) = true) condition: $e and #f >= 0 }"#,
            vec![r#""box":"yaral""#, "any $e.principal.ip"],
        ),
        // The `any` is of the test in the `if`: around the whole test it would
        // ask for an element that is not `a`, where the query asks for none
        // that is.
        (
            r#"rule r { events: $e.principal.hostname = $h match: $h over 5m outcome: $o = (if(any $e.principal.ip = "a", 1, 0) = 0) condition: $e }"#,
            vec![r#""box":"yaral""#, "any $e.principal.ip"],
        ),
        (
            r#"rule r { events: (any $e.principal.ip = "a") = false condition: $e }"#,
            vec![r#""box":"yaral""#, "any $e.principal.ip"],
        ),
        // No page has `ms` for a window: it is not minutes.
        (
            "$h = principal.hostname match: $h by 1 ms",
            vec![r#""box":"yaral.window""#, "by 1 ms"],
        ),
    ];
    for (query, says) in queries {
        let lowered = lower("yaral", query);
        assert_eq!(lowered.gave_up, None, "{query}");
        assert!(lowered.mended.is_empty(), "{query}: {:?}", lowered.mended);
        let module = lowered.module.write();
        for part in says {
            assert!(module.contains(part), "{query}: no {part} in {module}");
        }
    }
}

/// KQL finds a column without a name itself: nothing is mended, only that stage
/// is a box, and what `k` is stays in it.
#[test]
fn a_kql_column_without_a_name_is_a_box_of_its_stage() {
    let query = "let k = 7 + 1; T | project [''] = k | where b == 1";
    let lowered = lower("kql", query);
    assert_eq!(lowered.gave_up, None);
    assert!(lowered.mended.is_empty(), "{:?}", lowered.mended);
    let module = lowered.module.write();
    for part in ["project [''] = k", "let k = 7 + 1;", r#""node":"filter""#] {
        assert!(module.contains(part), "no {part} in {module}");
    }
    assert_eq!(module.matches(r#""node":"box""#).count(), 1, "{module}");
}

/// Only the stage that breaks a rule of the module is a box. The filter beside
/// it stays a filter.
#[test]
fn a_stage_that_no_module_says_is_a_box_and_the_rest_is_not() {
    let query = r#"index=a | eval ""=m | search b=1"#;
    let lowered = lower("spl", query);
    assert_eq!(lowered.gave_up, None);
    let why = "a name is expected, a text that is not empty";
    assert_eq!(lowered.mended, [why]);
    let module = lowered.module.write();
    let boxed = r#""args":[{"const":"eval \"\"=m"},["query",{"const":"#;
    assert!(module.contains(boxed), "{module}");
    assert_eq!(module.matches(r#""node":"box""#).count(), 1, "{module}");
    assert!(module.contains(r#""node":"filter""#), "{module}");
}

/// PowerQuery finds a name that a command sets twice itself: nothing is mended, and
/// the filter after it stays a filter.
#[test]
fn a_powerquery_name_that_is_set_twice_is_a_box_of_its_command() {
    let query = "a = 1 | lookup o, o from s by n | filter b == 1";
    let lowered = lower("powerquery", query);
    assert_eq!(lowered.gave_up, None);
    assert!(lowered.mended.is_empty(), "{:?}", lowered.mended);
    let module = lowered.module.write();
    assert!(module.contains("lookup o, o from s by n"), "{module}");
    assert_eq!(module.matches(r#""node":"box""#).count(), 1, "{module}");
    assert_eq!(module.matches(r#""node":"filter""#).count(), 2, "{module}");
}

/// A `limit` of `mv-apply` counts the elements of each row and a `join` takes keys,
/// so a module without them would be another query.
#[test]
fn a_part_of_a_kql_stage_that_no_module_says_is_a_box() {
    let queries = [
        "T | mv-apply a limit 2 on (summarize n=count())",
        "T | join (U) where a == 1",
    ];
    for query in queries {
        let lowered = lower("kql", query);
        assert_eq!(lowered.gave_up, None, "{query}");
        assert!(lowered.as_drafted, "{query}");
        let module = lowered.module.write();
        assert!(module.contains(r#""node":"box""#), "{query}: {module}");
    }
}

/// Each stage is looked for on its own: one that is wrong does not hide the next
/// or make a good one a box.
#[test]
fn several_such_stages_are_a_box_each() {
    let lowered = lower(
        "spl",
        r#"index=a | eval ""=m | eval c=1 | eval ""=n | search b=1"#,
    );
    assert_eq!(lowered.gave_up, None);
    assert_eq!(lowered.mended.len(), 2);
    let module = lowered.module.write();
    assert_eq!(module.matches(r#""node":"box""#).count(), 2, "{module}");
    assert_eq!(module.matches(r#""node":"map""#).count(), 1, "{module}");
    // One with more of them than are tried is a box as a whole, with its text.
    let many = format!("index=a{}", r#" | eval ""=m"#.repeat(40));
    let lowered = lower("spl", &many);
    assert!(lowered.gave_up.is_some());
    let text = serde_json::to_string(&many).unwrap();
    assert!(lowered.module.write().contains(&text));
}

/// Stages that nest too deep in each other become plans of their own, which
/// loses nothing: neither a box, nor a word that says so.
#[test]
fn stages_that_nest_too_deep_are_plans_of_their_own() {
    let query = r#"let k = unixtime_nanoseconds_todatetime((parsejson(D) has t(""))); s | parse k with "" a | s"#;
    let lowered = lower("kql", query);
    assert_eq!(lowered.gave_up, None);
    assert!(lowered.mended.is_empty(), "{:?}", lowered.mended);
    let module = lowered.module.write();
    assert!(module.contains(r#""deep::0::0":{"#), "{module}");
    assert!(
        module.contains(r#"{"node":"ref","plan":"deep::0::0"}"#),
        "{module}"
    );
}

/// An answer that is the same whatever an argument is: the module has the
/// answer, and the argument is said to be left out. Before, it was gone without
/// a word, and a condition in it made the whole query a box.
#[test]
#[expect(clippy::too_many_lines, reason = "one case after another")]
fn an_argument_that_the_answer_does_not_depend_on_is_said() {
    let queries = [
        (
            "kql",
            r#"T | where replace_string(a, "", tostring(not(b))) == "x""#,
            "tostring(not(b))",
            "it replaces an empty text, which is in none",
        ),
        (
            "kql",
            r#"T | where extract("(a)", 2, tostring(not(b))) == "x""#,
            "tostring(not(b))",
            "the pattern has no such group, whatever the text is",
        ),
        (
            "esql",
            r#"FROM t | WHERE TO_UPPER(TO_STRING(NOT b)) == "x""#,
            "TO_STRING(NOT b)",
            "no text in one letter case is equal to one in the other",
        ),
        (
            "esql",
            r#"FROM t | WHERE TO_LOWER(CASE(a == 1 AND b == 2, c, d)) LIKE "X*""#,
            "CASE(a == 1 AND b == 2, c, d)",
            "no text in one letter case is equal to one in the other",
        ),
        (
            "esql",
            r#"FROM t | WHERE TO_LOWER(CASE(a == 1 AND b == 2, c, d)) RLIKE "X.*""#,
            "CASE(a == 1 AND b == 2, c, d)",
            "no text in one letter case is equal to one in the other",
        ),
        (
            "esql",
            r#"FROM t | WHERE TO_LOWER(CASE(a == 1 AND b == 2, c, d)) NOT LIKE "X*""#,
            "CASE(a == 1 AND b == 2, c, d)",
            "no text in one letter case is equal to one in the other",
        ),
        (
            "esql",
            r#"FROM t | WHERE TO_LOWER(CASE(a == 1 AND b == 2, c, d)) LIKE ("X*", "Y?")"#,
            "CASE(a == 1 AND b == 2, c, d)",
            "no text in one letter case is equal to one in the other",
        ),
        (
            "esql",
            r#"FROM t | WHERE TO_LOWER(a) LIKE "X*""#,
            "a",
            "no text in one letter case is equal to one in the other",
        ),
        (
            "spl",
            r#"index=a | eval y=if(cidrmatch("10", tostring(NOT b=1)), 1, 2)"#,
            "tostring(NOT b=1)",
            "no address is in what is no network",
        ),
        (
            "spl",
            r#"index=a | eval y=if(isnum(if(NOT b=1, "p", "q")), 1, 2)"#,
            r#"if(NOT b=1, "p", "q")"#,
            "what is no field has one type, whatever it says",
        ),
        (
            "spl",
            "index=a | eval y=substr(tostring(NOT b=1), 5, -1)",
            "tostring(NOT b=1)",
            "a negative length gives null, whatever the text is",
        ),
        (
            "cql",
            "x := beta:param(zzq)",
            "zzq",
            "the value of a parameter is open, whatever it is called",
        ),
        (
            "cql",
            "beta:param(zzq, as=a)",
            "zzq",
            "the value of a parameter is open, whatever it is called",
        ),
    ];
    for (language, query, argument, because) in queries {
        let lowered = lower(language, query);
        assert_eq!(lowered.gave_up, None, "{query}");
        assert!(lowered.as_drafted, "{query}");
        let said: Vec<(&str, &str)> = lowered
            .left_out
            .iter()
            .map(|one| (query.get(one.at.start..one.at.end).unwrap(), one.because))
            .collect();
        assert_eq!(said, [(argument, because)], "{query}");
    }
    // Where the answer reads the argument, nothing is left out.
    for (language, query) in [
        (
            "kql",
            r#"T | where replace_string(a, "y", tostring(not(b))) == "x""#,
        ),
        (
            "kql",
            r#"T | where extract("(a)", 1, tostring(not(b))) == "x""#,
        ),
        (
            "esql",
            r#"FROM t | WHERE TO_UPPER(TO_STRING(NOT b)) == "X""#,
        ),
        ("esql", r#"FROM t | WHERE TO_LOWER(a) LIKE "x*""#),
        ("esql", r#"FROM t | WHERE TO_LOWER(a) LIKE ("X*", "y*")"#),
        (
            "spl",
            r#"index=a | eval y=if(cidrmatch("10.0.0.0/8", tostring(NOT b=1)), 1, 2)"#,
        ),
        ("spl", "index=a | eval y=if(isnum(b), 1, 2)"),
        ("spl", "index=a | eval y=substr(tostring(NOT b=1), 5, 0)"),
    ] {
        let lowered = lower(language, query);
        assert_eq!(lowered.gave_up, None, "{query}");
        assert_eq!(lowered.left_out, [], "{query}");
    }
}

/// What is left out may stand for something else: a parameter for what the call
/// gives it, a name for its `let`. Before, only the parameter was said, and a
/// condition in the argument made the whole query a box.
#[test]
fn what_a_name_stands_for_is_said_with_it() {
    const NO_GROUP: &str = "the pattern has no such group, whatever the text is";
    const EMPTY: &str = "it replaces an empty text, which is in none";
    const NO_READ: &str = "the function does not read this argument";
    const NO_DEFAULT: &str = "a call that gives this argument reads no default";
    let queries = [
        (
            r#"let f=(p:string){extract("(a)",2,p)}; T | extend y=f(tostring(a==1 or b==2))"#,
            vec![("p", NO_GROUP), ("tostring(a==1 or b==2)", NO_GROUP)],
        ),
        (
            r#"let c=strcat("a",tostring(1==1 and 2==2)); T | extend y=extract("a",3,c)"#,
            vec![
                ("c", NO_GROUP),
                (r#"strcat("a",tostring(1==1 and 2==2))"#, NO_GROUP),
            ],
        ),
        // Beside a name, the text left out has parts of its own.
        (
            r#"let f=(p:bool){extract("(a)",2,strcat("b",tostring(p)))}; T | extend y=f(not(a))"#,
            vec![
                (r#"strcat("b",tostring(p))"#, NO_GROUP),
                ("not(a)", NO_GROUP),
            ],
        ),
        // A function whose argument is a parameter of another.
        (
            "let g=(z:bool){1}; let f=(p:bool){g(p)}; T | extend y=f(not(a))",
            vec![("p", NO_READ), ("not(a)", NO_READ)],
        ),
        // The second call reads what the first does not.
        (
            r#"let f=(w:string,c:bool){replace_string("x",w,tostring(not(c)))}; T | extend y=f("",a), z=f("y",b)"#,
            vec![("a", EMPTY)],
        ),
        (
            r#"let f=(w:string,c:bool){replace_string("x",w,tostring(not(c)))}; T | extend y=f("",a), z=f("",b)"#,
            vec![("tostring(not(c))", EMPTY), ("a", EMPTY), ("b", EMPTY)],
        ),
        // The condition reads the `let`, so only the call's argument is left out.
        (
            r#"let c="x"; let f=(p:string){1}; T | where b == c | extend y=f(c)"#,
            vec![("c", NO_READ)],
        ),
        // The only call gives the argument.
        (
            "let f=(n:long=7){n+1}; T | extend y=f(a)",
            vec![("7", NO_DEFAULT)],
        ),
        // The second call reads the default.
        ("let f=(n:long=7){n+1}; T | extend y=f(a), z=f()", vec![]),
    ];
    for (query, expected) in queries {
        let lowered = lower("kql", query);
        assert_eq!(lowered.gave_up, None, "{query}");
        assert!(lowered.as_drafted, "{query}");
        let said: Vec<(&str, &str)> = lowered
            .left_out
            .iter()
            .map(|one| (query.get(one.at.start..one.at.end).unwrap(), one.because))
            .collect();
        assert_eq!(said, expected, "{query}");
    }
}

/// A call with more arguments than its function takes is a box with all of
/// them. Before, the last was gone without a word.
#[test]
fn a_call_with_an_argument_too_many_is_a_box() {
    for (language, query, name) in [
        ("kql", "T | extend x = parse_json(a, not(b))", "parse_json"),
        ("kql", "T | extend x = parse_json(not(b), a)", "parse_json"),
        (
            "kql",
            r#"T | extend x = extract("a", 0, a, not(b))"#,
            "extract",
        ),
        (
            "kql",
            "T | sort by c | extend x = prev(a, 1, 0, not(b))",
            "prev",
        ),
        (
            "kql",
            "T | sort by c | extend x = next(a, 1, 0, not(b))",
            "next",
        ),
        ("esql", "FROM t | EVAL x = EXP(a, NOT b)", "EXP"),
        ("esql", "FROM t | EVAL x = ROUND(a, 1, NOT b)", "ROUND"),
        (
            "esql",
            "FROM t | EVAL x = SUBSTRING(a, 1, 2, NOT b)",
            "SUBSTRING",
        ),
        (
            "esql",
            "FROM t | EVAL x = MV_SLICE(a, 0, 1, NOT b)",
            "MV_SLICE",
        ),
        (
            "esql",
            r#"FROM t | EVAL x = MV_SORT(a, "asc", NOT b)"#,
            "MV_SORT",
        ),
        (
            "esql",
            r#"FROM t | EVAL x = CONTAINS(a, "x", NOT b)"#,
            "CONTAINS",
        ),
        (
            "esql",
            r#"FROM t | EVAL x = STARTS_WITH(a, "x", NOT b)"#,
            "STARTS_WITH",
        ),
        (
            "esql",
            r#"FROM t | EVAL x = ENDS_WITH(a, "x", NOT b)"#,
            "ENDS_WITH",
        ),
        (
            "esql",
            r#"FROM t | EVAL x = MV_CONTAINS(a, "x", NOT b)"#,
            "MV_CONTAINS",
        ),
        (
            "esql",
            r#"FROM t | EVAL x = MV_INTERSECTS(a, "x", NOT b)"#,
            "MV_INTERSECTS",
        ),
    ] {
        let lowered = lower(language, query);
        assert_eq!(lowered.gave_up, None, "{query}");
        assert_eq!(lowered.left_out, [], "{query}");
        let module = lowered.module.write();
        assert!(
            module.contains(&format!(r#""box":"{name}""#)),
            "{query}: {module}"
        );
        assert!(module.contains(r#""field":"b""#), "{query}: {module}");
    }
}

/// `as` names the column a CQL stage writes, and a value has none: a call that
/// gives one where its value is read is a box. `now(zzq)` is `now(as=zzq)`.
/// Before, the value was read without it.
#[test]
fn a_cql_value_with_a_name_for_a_column_is_a_box() {
    for (query, name) in [
        ("x := now(zzq)", "now"),
        ("x := start(zzq)", "start"),
        ("x := end(zzq)", "end"),
        ("test(now(zzq) > 0)", "now"),
        ("y := now(zzq) - 1", "now"),
        ("x := now(as=zzq)", "now"),
        ("x := lower(a, as=zzq)", "lower"),
        ("x := if(a == 1, then=b, else=c, as=zzq)", "if"),
        ("x := coalesce([a, b], as=zzq)", "coalesce"),
        ("test(length(a, as=zzq) > 1)", "length"),
        ("test(time:hour(as=zzq) == 1)", "time:hour"),
    ] {
        let lowered = lower("cql", query);
        assert_eq!(lowered.gave_up, None, "{query}");
        assert_eq!(lowered.left_out, [], "{query}");
        let module = lowered.module.write();
        assert!(
            module.contains(&format!(r#""box":"{name}""#)),
            "{query}: {module}"
        );
        assert!(module.contains("zzq"), "{query}: {module}");
    }
    // A stage has that column.
    for query in ["now(zzq)", "start(zzq)", "end(zzq)"] {
        let module = lower("cql", query).module.write();
        assert!(!module.contains(r#""box""#), "{query}: {module}");
        assert!(module.contains(r#"["zzq","#), "{query}: {module}");
    }
}

/// The part of a time that `time:hour()` and its like give is computed where the zone is the
/// query's or the `timezone` the call writes as a zone. Where the call names a
/// `timezoneField`, writes no literal or no zone, or the event has the field `@timezone` (the
/// default of `timezoneField`, which `time:dayOfMonth()` has not), the vendor reads the zone:
/// the call is a box (functions-time-hour, #5245).
#[test]
fn a_zone_that_only_the_vendor_reads_makes_a_time_function_a_box() {
    for (query, name) in [
        ("x := time:hour(timezoneField=z)", "time:hour"),
        ("x := time:hour(timezoneField=z, timezone=CDT)", "time:hour"),
        ("x := time:hour(timezone=CDT)", "time:hour"),
        ("x := time:minute(timezone=?z)", "time:minute"),
        ("x := time:dayOfMonth(timezoneField=z)", "time:dayOfMonth"),
    ] {
        let lowered = lower("cql", query);
        assert_eq!(lowered.gave_up, None, "{query}");
        let module = lowered.module.write();
        assert!(
            module.contains(&format!(r#""box":"{name}""#)),
            "{query}: {module}"
        );
        assert!(
            !module.contains(r#""call":"date_part""#),
            "{query}: {module}"
        );
    }
    // Where `timezone` is a zone it gives the part, whatever `timezoneField` says: the page
    // ignores that then.
    let module = lower("cql", "x := time:hour(timezone=UTC, timezoneField=z)")
        .module
        .write();
    assert!(module.contains(r#""call":"date_part""#), "{module}");
    // The query's zone is read unless the event has a field `@timezone`, which names another;
    // `time:dayOfMonth()` has no such default.
    let hour = lower("cql", "x := time:hour()").module.write();
    assert!(hour.contains(r#""call":"date_part""#), "{hour}");
    assert!(hour.contains("@timezone"), "{hour}");
    let day = lower("cql", "x := time:dayOfMonth()").module.write();
    assert!(day.contains(r#""call":"date_part""#), "{day}");
    assert!(!day.contains("@timezone"), "{day}");
}

/// `parseTimestamp()` also writes `@timezone` ("The result is stored in a new field named
/// @timezone", functions-parsetimestamp), which a module does not. The `time:` functions take
/// their zone from that field where the call names none, so beside one the call is a box (#5245).
#[test]
fn a_parsed_time_whose_zone_a_time_function_reads_is_a_box() {
    let parsed = r#"parseTimestamp("yyyy-MM-dd HH:mm:ss", field=t, timezone="Europe/Paris")"#;
    let boxed = r#""box":"parseTimestamp""#;
    for after in ["x := time:hour()", "x := TIME:Hour(field=t)", "time:year()"] {
        let module = lower("cql", &format!("{parsed} | {after}")).module.write();
        assert!(
            module.contains(boxed) && !module.contains(r#""call":"parse_time""#),
            "{after}: {module}"
        );
    }
    for after in ["x := time:dayOfMonth()", "t=*"] {
        let module = lower("cql", &format!("{parsed} | {after}")).module.write();
        // The module reads the time; its box is for a date past 64 bits of nanoseconds.
        assert!(
            module.contains(r#""call":"parse_time""#),
            "{after}: {module}"
        );
    }
}

/// `now()`, `start()` and `end()` are the whole milliseconds below the time, as
/// the meaning says: a time before 1970 counts down (#5245).
#[test]
fn the_window_of_a_run_is_counted_in_milliseconds_rounded_down() {
    for query in ["x := now()", "x := start()", "x := end()"] {
        let module = lower("cql", query).module.write();
        assert!(
            module.contains(r#""to":"int","unit":"1ms","fraction":"floor""#),
            "{query}: {module}"
        );
    }
}

/// Elasticsearch refuses `null` beside a condition. The query is no box as a
/// whole: the part is in a box, or said to be left out.
#[test]
fn an_eql_condition_beside_null_is_in_a_box_or_left_out() {
    for (query, said) in [
        ("any where (b == 1 and c == 2) : null", r#""box":":""#),
        ("any where (b == 1 and c == 2) like null", r#""box":"like""#),
        ("any where (b == 1 and c == 2) in (null)", ""),
    ] {
        let lowered = lower("eql", query);
        assert_eq!(lowered.gave_up, None, "{query}");
        assert!(lowered.mended.is_empty(), "{query}: {:?}", lowered.mended);
        let module = lowered.module.write();
        if said.is_empty() {
            assert!(!lowered.left_out.is_empty(), "{query}: {module}");
        } else {
            assert!(module.contains(said), "{query}: {module}");
            assert!(module.contains("b == 1 and c == 2"), "{query}: {module}");
        }
    }
}

/// Elasticsearch takes each of these, so none is one box as a whole.
#[test]
fn an_eql_condition_that_is_not_read_whole_is_still_lowered() {
    for query in [
        "any where (not true) <= null",
        "any where (((true) and true)) >= null",
        "any where string(a == 1 or b == 2) <= null",
    ] {
        let lowered = lower("eql", query);
        assert_eq!(lowered.gave_up, None, "{query}");
        assert!(lowered.mended.is_empty(), "{query}: {:?}", lowered.mended);
    }
}

/// A forbidden step reads the last row of a step of several, so a module can't
/// tell a missing event at the time of the first apart: the sequence is a box.
#[test]
fn an_eql_missing_event_before_runs_beside_a_tiebreaker_is_a_box() {
    let query =
        "sequence with maxspan=5s [a where true] ![c where true] [d where true] with runs=2";
    let context = opentide_lower::eql::Context {
        tiebreaker: Some("n"),
        ..Default::default()
    };
    let lowered = opentide_lower::eql::lower(query, context).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(lowered.gave_up, None);
    let module = lowered.module.write();
    assert!(module.contains(r#""box":"sequence""#), "{module}");
}

/// The open values of EQL are named after its language, which the theorem of `eql::lower` reads.
#[test]
fn the_profile_of_eql_is_of_its_language() {
    assert_eq!(opentide_lower::eql::profile().language, "eql");
}

/// Nothing is known of the rows of a sequence that is asked whole, nor of their order, so
/// each of its pipes is asked too.
#[test]
fn the_pipes_after_an_eql_sequence_that_is_a_box_are_boxes() {
    let ends = "sequence ![a where true] [b where true] ![c where true]";
    for (query, boxed) in [
        (format!("{ends} | head 1"), true),
        (format!("{ends} | tail 2 | head 1"), true),
        (
            "sequence [a where true] [b where true] | head 1".to_owned(),
            false,
        ),
    ] {
        let module = lower("eql", &query).module.write();
        for name in ["sequence", "head"] {
            let is = module.contains(&format!(r#""box":"{name}""#));
            assert_eq!(is, boxed, "{query}, {name}: {module}");
        }
        let kept = module.contains(r#""node":"keep""#);
        assert_eq!(kept, !boxed, "{query}: {module}");
    }
}

/// A box is given the event and what the query writes, so that two questions
/// of the same values don't share an answer.
#[test]
fn an_eql_box_shows_all_that_is_asked() {
    for (query, written) in [
        ("any where cidrMatch(a, b)", "cidrMatch(a, b)"),
        ("any where cidrMatch(c, b)", "cidrMatch(c, b)"),
    ] {
        let module = lower("eql", query).module.write();
        assert!(module.contains(r#"{"row":true}"#), "{query}: {module}");
        assert!(module.contains(written), "{query}: {module}");
    }
}

/// The event that a box is given has no `@timestamp`, which is the module's `$time`, so the
/// time is given beside it. And a box of a part that is not read answers the same wherever
/// it stands, as one of an operator does.
#[test]
fn an_eql_box_of_an_event_is_told_its_time_and_goes_by_it_alone() {
    let given = r#""args":[{"row":true},{"field":"$time"}"#;
    for condition in [
        r#"(@timestamp > "2024-03") == 5"#,
        r#"process.args[0] == "-c""#,
        "n + 1 == 2 + args[0]",
        "5",
    ] {
        let module = lower("eql", &format!("any where {condition}"))
            .module
            .write();
        let boxes = module.matches(r#""box":"#).count();
        assert!(boxes > 0, "{condition}: {module}");
        for says in [
            given,
            r#""reads":"args""#,
            r#""same_answer":"always""#,
            r#""on_failure":"missing""#,
        ] {
            assert_eq!(module.matches(says).count(), boxes, "{condition}: {module}");
        }
    }
}

/// Elasticsearch refuses an index into an array ("Array indexes are not supported"), so the
/// function of one is a box named for the function: the field it reads is not one that a
/// script or an index can be asked for.
#[test]
fn an_eql_function_of_an_indexed_field_is_a_box_of_its_name() {
    for name in ["startsWith", "endsWith", "stringContains"] {
        for place in ["process.args[0]", "args[0]"] {
            let query = format!("any where {name}({place}, \"a\")");
            let module = lower("eql", &query).module.write();
            assert_eq!(module.matches(r#""box":""#).count(), 1, "{query}: {module}");
            assert!(
                module.contains(&format!(r#""box":"{name}""#)),
                "{query}: {module}"
            );
            assert!(
                module.contains(&format!("{name}({place}, \\\"a\\\")")),
                "{query}: {module}"
            );
            assert!(!module.contains("script"), "{query}: {module}");
        }
    }
}

/// Whether an index has a key is asked of the field that is read, not of the one it stands
/// in the place of.
#[test]
fn an_eql_key_in_anothers_place_asks_for_its_own_mapping() {
    let query = "sequence [a where not ?x > 1] by ?x [b where true] by ?y";
    let module = lower("eql", query).module.write();
    assert!(module.contains("eql:unmapped:x"), "{module}");
    assert!(module.contains("eql:unmapped:y"), "{module}");
}

/// Elasticsearch asks what a step asks of its keys also where every key may be missing, as a
/// sample of such keys reads it (measured): these are no box.
#[test]
fn an_eql_sample_of_keys_that_may_all_be_missing_is_read() {
    for sample in [
        "sample by ?event.category [a where true] [any where true]",
        "sample by ?k [any where k == 1] [any where true]",
    ] {
        let module = lower("eql", sample).module.write();
        assert!(!module.contains(r#""box":"sample""#), "{sample}: {module}");
    }
}

/// Elasticsearch drops what else such a step asks, asks for minus zero, or goes by how a
/// step is written: no module says so, so each is a box and never another answer.
#[test]
fn an_eql_part_no_module_says_is_a_box() {
    let either = "(a == 1 or b == 2)";
    let deep = format!("a == 1 or {}b == 2", "not ".repeat(150));
    let mut boxes = Vec::new();
    for condition in [
        format!("{either} == true"),
        format!("{either} != false"),
        format!("true == {either}"),
        format!("not ({either} == false)"),
        format!("(not {either}) == false"),
        "(a == 1 and b == 2) == false".to_owned(),
        "not ((a == 1 and b == 2) == true)".to_owned(),
        format!("{either} and (a == 1 or n == 4)"),
        format!("1 < 2 and {either}"),
        format!("1.50 == 1.5 and {either}"),
        format!("{either} and true"),
        format!("{either} and ?z != 1"),
        format!("{either} and not ?z == 1"),
        format!("{either} and ?z == null"),
        format!("{either} and not (?z == 1 and ?y == 1)"),
        "(a == 1 and 1 < 2 or b == 2) and (a == 1 or n == 4)".to_owned(),
        "(a == 1 and (a == 1 or m == 1) or b == 2) and (a == 1 or n == 4)".to_owned(),
        "(a == 01 or b == 2) and (a == 1 or n == 4)".to_owned(),
        "(a == 1.5 or b == 2) and (a == 1.50 or n == 4)".to_owned(),
        format!("({either} and (a == 1 or n == 4) or m == 1) and (b == 2 and n == 4 or j == 1)"),
        "(a != 1 or b == 2) and not (a == 1 and n == 4)".to_owned(),
        "(a != 1 or b == 2) and (a == 1 and n == 4) == false".to_owned(),
        format!("({either} and (a == 1 or n == 4) or m == 1) and (a == 1 or j == 1)"),
        format!("{either} and (?z != 1 or n == 4)"),
        format!("{either} and (1 == a or n == 4)"),
        format!("{either} and (a == 0 + 1 or n == 4)"),
        format!("(a == 1 or a == 2) and {either}"),
        format!("{either} and (a == 1 or a == 2)"),
        format!("not (not {either} or false)"),
        format!("not (true and not {either})"),
        "not ((a == 1 and b == 2) or (a == 1 and n == 4))".to_owned(),
        "not (j not in~ (\"x\", \"y\"))".to_owned(),
        "j like (\"x*\", \"y\")".to_owned(),
        "a == 1 or a == null".to_owned(),
        "not (a == 1 and a == 2)".to_owned(),
        "?y != 1 and (?z != 1 or a == 1)".to_owned(),
        "a == 1 or ?a == 1".to_owned(),
        "a == 1 or a not in (2)".to_owned(),
        deep.clone(),
    ] {
        let query = format!("sequence [any where {condition}] [b where true]");
        boxes.push((query, "sequence"));
    }
    for steps in [
        "[a where k == \"x\"] ![any where a == 1 or b == 2] [b where true]",
        "[any where a == 1 or b == 2] ![any where k == \"x\"] [b where true]",
        "[a where true] [b where true] until [any where a == 1 or b == 2]",
    ] {
        let query = format!("sequence by ?k with maxspan=9s {steps}");
        boxes.push((query, "sequence"));
    }
    boxes.push((
        format!("sample by k [any where {deep}] [b where true]"),
        "sample",
    ));
    for sample in [
        "sample by ?n [any where true] by ?j [any where true] by ?k",
        "sample [a where true] by k [b where true] by ?j",
    ] {
        boxes.push((sample.to_owned(), "sample"));
    }
    for (query, name) in boxes {
        let lowered = lower("eql", &query);
        assert_eq!(lowered.gave_up, None, "{query}");
        let module = lowered.module.write();
        let whole = format!(r#""box":"{name}""#);
        assert!(module.contains(&whole), "{query}: {module}");
    }
    // Nobody says what type the field has, and `null` in a call has no pattern here.
    for (condition, name) in [("string(s) < null", "<"), ("null == length(null)", "==")] {
        let module = lower("eql", &format!("any where {condition}"))
            .module
            .write();
        let part = format!(r#""box":"{name}""#);
        assert!(module.contains(&part), "{condition}: {module}");
    }
    let sum = |terms: usize| format!("{} == 32", vec!["a"; terms].join(" + "));
    for (condition, boxed) in [
        ("s regex~ \"é[a-z0-9]\"".to_owned(), true),
        ("s regex~ \"İ.?\"".to_owned(), true),
        ("s regex~ (\"\", \"zz[q-r]\")".to_owned(), true),
        ("s regex~ (\"y\", \"zz[q-r]\")".to_owned(), false),
        ("a / 0 == 1".to_owned(), true),
        ("a / 0.0 == 1".to_owned(), true),
        ("a / 2 == 1".to_owned(), false),
        (sum(32), false),
        (sum(33), true),
    ] {
        let module = lower("eql", &format!("any where {condition}"))
            .module
            .write();
        assert_eq!(module.contains(r#""box""#), boxed, "{condition}: {module}");
    }
}

/// In an `or` Elasticsearch makes `==` of a list of one, and a list of two `==`: a list
/// alone is rounded.
#[test]
fn an_eql_list_that_may_be_no_list_is_a_box() {
    for (condition, boxed) in [
        ("length(s) in (1.5) or n == 2", true),
        ("length(s) in (1.4) or n == 2", true),
        ("length(s) in (1.5) and n == 2", false),
        ("length(s) in (1.5, 7) or n == 2", false),
        ("length(s) in (1.5, 1.5) or n == 2", true),
        ("length(s) in (2) or n == 2", false),
        ("(-length(s)) in (0.0) or n == 2", true),
        ("(-length(s)) in (0) or n == 2", false),
        ("(-length(s)) in (2.0) or n == 2", false),
        // The minus goes over to the zero, which Elasticsearch then tells from the other.
        ("(-length(s)) == 0.0 or n == 2", true),
        ("(-length(s)) == 2.0 or n == 2", false),
        ("(-length(s)) == 0.0 or (-length(s)) == 9", true),
        ("(-length(s)) == 1.5 or -length(s) == 9", true),
        ("(+length(s)) == 1.5 or length(s) == 9", true),
        ("length(s) in (-0.0) or n == 2", true),
        ("length(s) == 1.5 or length(s) == 9", true),
        ("9 == length(s) or 1.5 == length(s)", true),
        ("length(s) == 1.5 or length(s) in (9)", true),
        ("length(s) == 1.5 or length(k) == 9", false),
        ("length(s) == 1.5 and length(s) == 9", false),
        ("length(s) == 2 or length(s) == 9", false),
        ("not (length(s) != 1.5 and length(s) != 9)", true),
        (
            "(length(s) != 1.5 and n == 9) == false or length(s) == 9",
            true,
        ),
        ("(length(s) != 1.5 and length(s) != 9) == false", true),
        ("n * 1 == 1.5 or n * 1 == 9", true),
        ("-(length(s)) == 0 * 0.3", true),
        ("-(length(s)) == 1 * 0.3", false),
        ("-(length(s)) == 0 * 3", false),
    ] {
        let module = lower("eql", &format!("any where {condition}"));
        let module = module.module.write();
        assert_eq!(module.contains(r#""box""#), boxed, "{condition}: {module}");
    }
}

/// The index rounds a literal beside a `float`, and a sign before the field goes over to it.
#[test]
fn an_eql_float_beside_what_is_computed_is_a_box() {
    let context = opentide_lower::eql::Context {
        indices: &["logs-*"],
        ..Default::default()
    };
    for (condition, boxed) in [
        ("event.risk_score == 0.1 + 0.2", true),
        ("-event.risk_score == 0.1 + 0.2", true),
        // A float rounds what a script computes of whole numbers too: `f == 4096 * 4096 + 1`.
        ("event.risk_score == 1 + 2", true),
        ("event.risk_score * 1 == 0.1 + 0.2", false),
        (
            "gen_ai.request.temperature * 49 == 1 or gen_ai.request.temperature * 49 == 3",
            true,
        ),
        ("gen_ai.request.temperature * 49 == 1 or n == 3", false),
        ("(-(event.risk_score * 0)) in (0) or n == 3", true),
    ] {
        let query = format!("any where {condition}");
        let module = opentide_lower::eql::lower(&query, context)
            .unwrap_or_else(|e| panic!("{e}"))
            .module
            .write();
        assert_eq!(module.contains(r#""box""#), boxed, "{condition}: {module}");
    }
}

/// A box has the text of all that is asked, not of a part of it, and where another step
/// asks it, which key stands for which.
#[test]
fn an_eql_box_says_what_it_asks_and_of_which_key() {
    let whole = "(length(s) == 2 and ((a == 1) == null)) == null";
    let module = lower("eql", &format!("any where {whole}")).module.write();
    assert!(
        module.contains(&format!(r#"{{"const":"{whole}"}}"#)),
        "{module}"
    );
    for condition in ["(k == 1 and k != 2) == null", "k + 1"] {
        let query = format!("sequence [a where {condition}] by k [b where true] by j");
        let module = lower("eql", &query).module.write();
        assert_eq!(module.matches(r#""box""#).count(), 2, "{query}: {module}");
        let keys = r#"{"const":"k"},{"const":"j"}"#;
        assert_eq!(module.matches(keys).count(), 1, "{query}: {module}");
    }
}

/// `until` with runs is that many steps, the last of them `until` itself.
#[test]
fn eql_runs_of_until_are_steps() {
    let runs = "sequence [a where true] [b where true] until [c where true] with runs=8";
    let module = lower("eql", runs).module.write();
    assert!(module.contains(r#""name":"9""#), "{module}");
    assert!(!module.contains(r#""name":"10""#), "{module}");
}

/// What is asked of a step, and what is not, where a wrong answer to that question would
/// only make a box: each of these has its answer.
#[test]
fn an_eql_step_that_keeps_its_or_is_no_box() {
    let either = "(a == 1 or b == 2)";
    let mut queries = Vec::new();
    for condition in [
        format!("{either} and n == 4"),
        format!("n == 4 and {either}"),
        format!("{either} and a == 1"),
        "j : (\"x\", \"y\") and j not in~ (\"x\", \"z\")".to_owned(),
        format!("{either} and (n == 1 or m == 2)"),
        format!("{either} and (a == 3 or b == 4)"),
        format!("{either} and ?z == 1"),
        format!("{either} and not (?z == 1 or n == 4)"),
        format!("{either} and ?z not in (1, 2)"),
        format!("{either} and not (?z in (1, 2))"),
        format!("{either} and not (1 < ?z)"),
        format!("{either} and not (?z != 1)"),
        format!("{either} and 1 == ?z"),
        format!("{either} and ?z in (1, 2)"),
        format!("{either} == false"),
        format!("{either} and false"),
        format!("not {either}"),
        "not (true and a == 1)".to_owned(),
        "a == 1 or false".to_owned(),
        "a == 1 or a in (2, 3)".to_owned(),
        "a == 1 or 2 == a".to_owned(),
    ] {
        queries.push(format!("sequence [any where {condition}] [b where true]"));
    }
    queries.push(format!("sequence by k [any where {either}] [b where true]"));
    // One key that every step needs is enough.
    let sample = "sample by k, ?j [a where j == \"y\"] [b where true]";
    queries.push(sample.to_owned());
    for query in queries {
        let module = lower("eql", &query).module.write();
        assert!(!module.contains(r#""box""#), "{query}: {module}");
    }
}

/// Of a `double` that divides, Elasticsearch asks for the wrong side, and what it solves for
/// beside a number that the query computes is not said: those are boxes.
#[test]
fn an_eql_factor_of_a_double_is_a_box_where_no_module_says_it() {
    let context = opentide_lower::eql::Context {
        indices: &["logs-*"],
        ..Default::default()
    };
    for (condition, boxed) in [
        ("event.risk_score * -1 == 0", false),
        ("event.risk_score / -3 != 0", false),
        ("-event.risk_score * 49 < 0", false),
        ("event.risk_score * 0 == 1 - 1", false),
        ("event.risk_score * 0 == 60 * 60", false),
        ("event.risk_score == 0.1 + 0.2", true),
        // A float rounds what a script computes of whole numbers too: `f == 4096 * 4096 + 1`.
        ("event.risk_score == 1 + 2", true),
        ("event.risk_score * 1 == 0.0 * -1", false),
        ("event.risk_score * 1 == 1 - 1", true),
        ("event.risk_score == -0.0", false),
        // The mapping of these says which number a literal is beside them.
        ("custom.field == -0.0", true),
        ("custom.field in (-0.0, 1)", true),
        ("(custom.field * 1) in (0.3)", true),
        ("(custom.field * 1) in (3.0)", false),
        // It may be a `long` that a double can't hold, which Java rounds first (#5855).
        ("(custom.field * 1.0) in (0.3)", true),
        ("(event.risk_score * 1.0) in (3.0)", false),
        ("(custom.field * event.risk_score) in (0.3)", true),
        ("2 / event.risk_score < 4", true),
        ("event.risk_score * (48 + 1) == 1", true),
        ("event.risk_score * 49 == 0", false),
        ("event.risk_score * -1 == 1", false),
        ("event.risk_score * 0 == 1", false),
        ("event.risk_score * 1.0 == 1", false),
        ("event.risk_score * 49 == 1.0", false),
        ("string(message) < null", false),
    ] {
        let query = format!("any where {condition}");
        let lowered = opentide_lower::eql::lower(&query, context).unwrap_or_else(|e| panic!("{e}"));
        let module = lowered.module.write();
        assert_eq!(module.contains(r#""box""#), boxed, "{query}: {module}");
    }
}

/// Two samples that are not lowered are two questions.
#[test]
fn an_eql_sample_in_a_box_shows_its_text() {
    let query = "sample [any where a == 1] by ?n [any where true] by ?j";
    let module = lower("eql", query).module.write();
    assert!(module.contains(r#""box":"sample""#), "{module}");
    assert!(module.contains(query), "{module}");
}

/// What a page does not say enough of, or says is not so, has no reading, and a call that has
/// none is a box: the call as written, not the part of it that is read.
#[test]
fn a_cql_aggregate_that_has_no_reading_is_a_box() {
    for (query, name) in [
        // An empty field is none, and the whole row is not a field.
        (r#"count("")"#, "cql"),
        (r#"count(field="", as=n)"#, "cql"),
        // groupBy(): `field` is required, and `limit` is from 1 to 1,000,000.
        ("groupBy(function=count())", "groupBy"),
        ("groupBy(u, limit=0)", "groupBy"),
        ("groupBy(u, limit=1000001)", "groupBy"),
        ("groupBy(u, limit=+5)", "groupBy"),
        // top(): `limit` from 1, `error` from 0 to 100, one of `sum` and `max`, and
        // `as` with `max`, which no page names a column of.
        ("top(u, percent=true)", "top"),
        ("top(u, limit=0)", "top"),
        ("top(u, error=101)", "top"),
        ("top(u, error=x)", "top"),
        ("top(u, sum=n, max=m, as=x)", "top"),
        ("top(u, max=n)", "top"),
        // percentile(): a whole percent, and no accuracy.
        ("percentile(n, accuracy=0.1)", "percentile"),
        ("percentile(n, percentiles=99.9)", "percentile"),
        ("percentile(n, percentiles=101)", "percentile"),
        ("percentile(n, percentiles=+5)", "percentile"),
        // collect(): `limit` from 1.
        ("collect(u, limit=0)", "collect"),
        ("collect(u, limit=-1)", "collect"),
        // bucket() and timeChart(): `minSpan` and `unit` are not read, `buckets` is from 1
        // to 1500 and not beside `span`, `limit` is at most 500, and `bucket()` groups by
        // `field`, `timeChart()` by one `series`.
        ("bucket(minSpan=1h, function=count())", "bucket"),
        ("timeChart(minSpan=1h, function=count())", "timeChart"),
        ("bucket(unit=ms, function=count())", "bucket"),
        ("bucket(buckets=0)", "bucket"),
        ("bucket(buckets=1501)", "bucket"),
        ("bucket(span=auto, buckets=10)", "bucket"),
        ("bucket(span=1h, buckets=10)", "bucket"),
        ("bucket(limit=501)", "bucket"),
        ("bucket(series=u)", "bucket"),
        ("timeChart(field=u)", "timeChart"),
        ("timeChart(series=[a, b])", "timeChart"),
    ] {
        let lowered = lower("cql", query);
        assert_eq!(lowered.gave_up, None, "{query}");
        let module = lowered.module.write();
        assert!(
            module.contains(&format!(r#""box":"{name}""#)),
            "{query}: {module}"
        );
    }
    // What has a reading is not one.
    for query in [
        "count(field=u)",
        "groupBy(u, function=count())",
        "groupBy([], function=count())",
        "groupBy(u, limit=1)",
        "groupBy(u, limit=max)",
        "top(u, limit=3)",
        "top(u, error=100)",
        "top(u, max=n, as=x)",
        "top(u, sum=n)",
        "percentile(n, percentiles=[50, 99])",
        "percentile(n, percentiles=0)",
        "collect(u, limit=1)",
        "bucket(span=1h, field=u)",
        "bucket(buckets=1500)",
        "bucket(buckets=1)",
        "bucket(limit=500)",
        "bucket(limit=0)",
        "timeChart(span=1h, series=u)",
        // The pages' examples show them, and `unread_means` names what the proof lacks.
        "sankey(source=a, target=b)",
        "percentage({a=1})",
        "groupBy(u, function={count(as=n) | y := 1})",
        "appendAggregation({count()})",
    ] {
        let module = lower("cql", query).module.write();
        assert!(!module.contains(r#""box""#), "{query}: {module}");
    }
}

/// CQL is read to a depth. What is deeper is in a box, and the parts around it
/// are lowered: a column that is set never loses its name to it.
#[test]
fn a_deep_cql_query_is_lowered_as_drafted() {
    let nested = |s: &str| format!("{}{s}{}", "(".repeat(7), ")".repeat(7));
    let mut stages = "{count() | y := 1}".to_owned();
    for _ in 0..6 {
        let function = nested(&stages);
        stages = format!("{{count() | groupBy(n, function={function})}}");
    }
    let query = format!("groupBy(x, function={})", nested(&stages));
    let lowered = lower("cql", &query);
    assert!(lowered.as_drafted, "{:?}", lowered.mended);
    assert!(!lowered.module.write().contains("\"box\""));

    for depth in [30, 31, 32, 33] {
        let query = |inner: &str| {
            (0..depth).fold(inner.to_owned(), |inner, _| {
                format!("groupBy(x, function={{count() | {inner}}})")
            })
        };
        for inner in [
            "y := 1",
            "case { a=1 | y := 1 ; * }",
            "a match { * => y := 1 }",
        ] {
            let lowered = lower("cql", &query(inner));
            assert!(lowered.as_drafted, "{depth} {inner}: {:?}", lowered.mended);
        }
    }
}

/// A `correlate()` that has an argument more than it takes, in the call or in one of its
/// aggregations, is the box of that call: the stages around it are lowered, and the query
/// is not given up as a whole (the lead's plan for S-D, #5245, said it was).
#[test]
fn a_correlate_with_an_argument_too_many_is_a_box_of_the_call() {
    let queries = [
        // An attribute of an aggregation beside `after` and `before`.
        r#"correlate(L: {act=login}, C: {act=checkout | u <=> L.u}, aggregation=[v: {act=view | u <=> L.u | count()} after: "L" before: "C" zz: "L"], sequence=true) | select([L.u])"#,
        // A parameter that `correlate()` lacks.
        r#"correlate(L: {act=login}, C: {act=checkout | u <=> L.u}, aggregation=[v: {act=view | u <=> L.u | count()} after: "L" before: "C"], sequence=true, zz=1) | select([L.u])"#,
        // A parameter that the aggregation's function lacks.
        r#"correlate(L: {act=login}, C: {act=checkout | u <=> L.u}, aggregation=[v: {act=view | u <=> L.u | count(zz=1)}], sequence=true) | select([L.u])"#,
        r#"correlate(L: {act=login}, C: {act=checkout | u <=> L.u}, aggregation=[v: {act=view | u <=> L.u | sum(n, as=s, zz=1)}], sequence=true) | select([L.u])"#,
        // The stages around it.
        r#"x=1 | correlate(L: {act=login}, C: {act=checkout | u <=> L.u}, aggregation=[v: {act=view | u <=> L.u | count()} zz: "L"], sequence=true) | y=2"#,
    ];
    for query in queries {
        let lowered = lower("cql", query);
        assert_eq!(lowered.gave_up, None, "{query}");
        assert!(lowered.as_drafted, "{query}");
        let module = lowered.module.write();
        assert!(module.contains(r#""box":"correlate""#), "{query}: {module}");
    }
    // The same without the argument too many is not a box.
    let query = r#"correlate(L: {act=login}, C: {act=checkout | u <=> L.u}, aggregation=[v: {act=view | u <=> L.u | count()} after: "L" before: "C"], sequence=true) | select([L.u])"#;
    let module = lower("cql", query).module.write();
    assert!(!module.contains(r#""box":"correlate""#), "{module}");
}

/// What a CQL function of numbers gives where the numbers are there and the answer is none (a
/// whole number past 64 bits, the square root of a negative number) no page says: it is in a box
/// beside the answer, and a `how` that is no word of the page is the vendor's whole call.
#[test]
fn a_cql_function_of_numbers_has_a_box_for_an_answer_past_what_a_number_holds() {
    for (query, name) in [
        ("round(a, how=floor, as=y)", "round"),
        ("round(a, how=ceil, as=y)", "round"),
        ("round(a, as=y)", "round"),
        ("math:abs(a, as=y)", "math:abs"),
        ("math:floor(a, as=y)", "math:floor"),
        ("math:ceil(a, as=y)", "math:ceil"),
        ("math:sqrt(a, as=y)", "math:sqrt"),
        ("math:log(a, as=y)", "math:log"),
        ("math:log10(a, as=y)", "math:log10"),
        ("math:log2(a, as=y)", "math:log2"),
        ("math:arcsin(a, as=y)", "math:arcsin"),
    ] {
        let lowered = lower("cql", query);
        assert_eq!(lowered.gave_up, None, "{query}");
        let module = lowered.module.write();
        assert!(
            module.contains(&format!(r#""box":"{name}""#)),
            "{query}: {module}"
        );
        // The box is beside the answer, which is a call of the function.
        assert!(module.contains(r#""not":{"#), "{query}: {module}");
    }
    // A word that is not the page's: the whole call is the vendor's.
    for query in [
        "round(a, how=FLOOR, as=y)",
        "round(a, how=trunc, as=y)",
        "round(a, how=\"floor\", extra=1, as=y)",
    ] {
        let module = lower("cql", query).module.write();
        assert!(module.contains(r#""box":"round""#), "{query}: {module}");
        assert!(!module.contains(r#""call":"floor""#), "{query}: {module}");
        assert!(!module.contains(r#""call":"ceil""#), "{query}: {module}");
        assert!(!module.contains(r#""call":"round""#), "{query}: {module}");
    }
}

/// A part that is too large for a module is a box, and the lowering says so: what is proved
/// of it holds where there is none (`Lowered::large`).
#[test]
fn spl_says_which_part_was_too_large_for_a_module() {
    let small = lower("spl", "index=main | eval x=a+b | where x=\"1\"");
    assert!(small.large.is_empty(), "{:?}", small.large);

    // Fields of no known type are added or put together: the sum and the text are both kept,
    // and each `+` nests both one level deeper.
    let sum = "a+b+c+d+e+f+g+h+i+j+k+l+m+n+o+p+q+r+s+t";
    let query = format!("index=main | eval x={sum} | where x=\"1\"");
    let large = lower("spl", &query);
    assert!(!large.large.is_empty(), "the chain is a box");
    for at in &large.large {
        assert_eq!(query.get(at.start..at.end), Some(sum));
    }
}

/// So is a chain of `*`, `/` or `%` alone, however long: the rest of the search is kept.
#[test]
fn spl_cuts_a_chain_that_binds_tight() {
    for (sign, many) in [("*", 40), ("/", 40), ("%", 40), ("*", 3000), ("%", 3000)] {
        let product = vec!["c"; many].join(sign);
        for chain in [product.clone(), format!("a+{product}")] {
            let query = format!("index=main | eval x={chain} | where y=\"1\"");
            let lowered = lower("spl", &query);
            assert!(
                !lowered.large.is_empty(),
                "{many} of {sign}: the chain is a box"
            );
            assert!(lowered.as_drafted, "{many} of {sign}: the rest is kept");
        }
    }
    for sign in ["*", "/", "%"] {
        let query = format!("index=main | eval x={}", ["c"; 5].join(sign));
        let lowered = lower("spl", &query);
        assert!(lowered.large.is_empty() && lowered.as_drafted, "{sign}");
    }
    // One under the limit is no box, and the module still has room for it.
    for many in 2..40 {
        for sign in ["*", "/", "%", "+", "-", "."] {
            let query = format!("index=main | eval x={}", vec!["c"; many].join(sign));
            assert!(lower("spl", &query).as_drafted, "{many} of {sign}");
        }
    }
}

/// A search with a long list of `IN` is kept, whether the list is one test, a comparison for
/// each value or a part that is cut.
#[test]
fn spl_keeps_a_search_with_a_long_list() {
    for (left, value) in [
        ("a", "\"x\""),
        ("a", "5"),
        ("a", "b"),
        ("a+b", "c"),
        ("a", "b+c"),
    ] {
        for many in [2, 100, 3000] {
            let list = vec![value; many].join(",");
            for test in [
                format!("{left} IN ({list})"),
                format!("NOT {left} IN ({list}, 5, \"y\")"),
            ] {
                let lowered = lower("spl", &format!("index=main | where {test} | where y=\"1\""));
                assert!(lowered.as_drafted, "{left} IN {many} of {value}");
            }
        }
    }
}

/// So is a call within itself many times over, some of which write an argument twice.
#[test]
fn spl_cuts_calls_within_calls() {
    for (open, close) in [
        ("coalesce(", ",b)"),
        ("nullif(", ",b)"),
        ("if(b=1,", ",c)"),
        ("case(b=1,", ",b=2,c)"),
        ("if(isnull(", "=1),1,0)"),
        ("lower(", ")"),
        ("len(", ")"),
        ("trim(", ")"),
        ("trim(", ",\"xy\")"),
        ("substr(", ",2)"),
        ("substr(", ",-3,2)"),
        ("tostring(", ")"),
        ("replace(", ",\"a\",\"b\")"),
        ("replace(", ",\"^(a*)\",\"<\\1>\")"),
        ("split(", ",\"a\")"),
        ("if(in(", ",\"a\",b),1,2)"),
        ("replace(lower(", "),\"^a*\",\"b\")"),
        ("tonumber(", ")"),
        ("round(", ",2)"),
        ("abs(", ")"),
        ("max(", ",1)"),
        ("bit_or(", ",1)"),
        ("if(isint(", "),u,\"x\")"),
        ("mvcount(", ")"),
        ("mvindex(", ",0)"),
        ("mvindex(", ",0,-2)"),
        ("mvjoin(", ",\",\")"),
        ("mvappend(", ",b)"),
        ("mvsort(", ")"),
        ("mvdedup(", ")"),
        ("mvfind(", ",\"x\")"),
        ("strftime(", ",\"%H\")"),
        ("relative_time(", ",\"-1h\")"),
        ("strptime(", ",\"%H\")"),
        ("mvmap(a,", ")"),
        ("mvfilter(isnull(", "))"),
        ("mvzip(", ",b)"),
    ] {
        for many in [1, 5, 12, 20, 40, 100] {
            let call = format!("{}a{}", open.repeat(many), close.repeat(many));
            let query = format!("index=main | eval x={call} | where y=\"1\"");
            assert!(lower("spl", &query).as_drafted, "{many} of {open}");
        }
    }
    // As deep as people write them, they are translated.
    for value in [
        "bit_or(bit_or(bit_or(a,b),c),d)",
        "bit_and(bit_or(a,4),255)",
        "max(max(a,b),c)",
        "max(a,b,c,d,e,f)",
        "round(round(a/b,4)*100,2)",
        "round(max(a,b)/1024,2)",
        "tonumber(tonumber(tonumber(a)))",
        "mvzip(mvzip(mvzip(mvzip(a,b,\"|\"),c,\"|\"),d,\"|\"),e,\"|\")",
        "mvdedup(mvappend(a,mvappend(b,mvappend(c,mvappend(d,e)))))",
        "mvjoin(mvdedup(mvindex(mvsort(split(a,\",\")),0,-2)),\",\")",
        "mvindex(split(mvindex(split(a,\"/\"),2),\":\"),0)",
        "mvcount(mvdedup(mvfilter(match(a,\"x\"))))",
    ] {
        let lowered = lower("spl", &format!("index=main | eval x={value}"));
        assert!(lowered.as_drafted && lowered.large.is_empty(), "{value}");
    }
    // Both sides of the comparison are written twice.
    for many in [1, 2, 5, 12, 20, 40, 100] {
        let test = format!("{}a{}", "isnull(".repeat(many), "=1)".repeat(many));
        let lowered = lower("spl", &format!("index=main | where {test}"));
        assert!(lowered.as_drafted, "{many}");
        assert_eq!(lowered.large.is_empty(), many < 5, "{many}");
        assert!(format!("{:?}", lowered.module).len() < 200_000, "{many}");
    }
}

/// A call that chooses among thousands of values is kept whole: it is long, and writes none twice.
#[test]
fn spl_keeps_a_long_choice() {
    let join = |one: &dyn Fn(usize) -> String| (0..3_000).map(one).collect::<Vec<_>>().join(",");
    for value in [
        format!("case({})", join(&|i| format!("u=\"a{i}\",\"b{i}\""))),
        format!("validate({})", join(&|i| format!("u!=\"a{i}\",\"b{i}\""))),
        format!("coalesce({})", join(&|i| format!("f{i}"))),
        format!("if(in(u,{}),1,2)", join(&|i| format!("\"a{i}\""))),
        format!("max({})", join(&|i| format!("f{i}"))),
    ] {
        let lowered = lower("spl", &format!("index=main | eval x={value}"));
        assert!(
            lowered.as_drafted && lowered.large.is_empty(),
            "{value:.20}"
        );
    }
}

/// A list of values of one type is one test, also where only a row says what is tested.
#[test]
fn spl_tests_a_list_of_one_type_at_once() {
    for test in [
        "(a+b) IN (\"x\",\"y\",\"z\")",
        "coalesce(a,0) IN (\"x\",\"y\",\"z\")",
        "coalesce(a,\"w\") IN (7,8,9)",
    ] {
        let lowered = lower("spl", &format!("index=main | where {test}"));
        assert_eq!(lowered.guessed.len(), 1, "{test}: {:?}", lowered.guessed);
        let module = format!("{:?}", lowered.module);
        // The other is of `index=main`.
        assert_eq!(module.matches("Eq").count(), 2, "{test}: {module}");
    }
}

/// Where only the type that a value has in a row says how Splunk compares it, the module
/// says what holds for most rows, and the lowering says where (`Lowered::guessed`).
#[test]
fn spl_says_which_comparison_a_row_decides() {
    let plain = lower("spl", "index=main | where a=b OR a=\"5\" OR n<3");
    assert!(plain.guessed.is_empty(), "{:?}", plain.guessed);

    // The second value is a text, and the first a number for some rows.
    let query = "index=main | where coalesce(a, 5)=\"5\"";
    let guessed = lower("spl", query);
    assert!(guessed.large.is_empty(), "{:?}", guessed.large);
    let [at] = guessed.guessed.as_slice() else {
        panic!("one comparison: {:?}", guessed.guessed);
    };
    assert_eq!(query.get(at.start..at.end), Some("coalesce(a, 5)=\"5\""));
}

/// A comparison that Splunk never decides keeps what it compares, for a connective that is
/// in no condition is lost to the module, which is then one box of the whole search.
#[test]
fn spl_keeps_the_sides_of_a_comparison_that_never_holds() {
    let lowered = lower(
        "spl",
        "index=main | where if(a=\"x\" AND b=\"y\", 1, 0)=\"1\"",
    );
    assert!(lowered.as_drafted);
    assert_eq!(lowered.gave_up, None);
}

/// A number after `+` is the number that is written.
#[test]
fn spl_keeps_a_whole_number_after_a_plus_sign_whole() {
    let module = |query: &str| lower("spl", query).module.write();
    assert!(!module("index=main | where isint(+5)").contains(r#""box""#));
}

/// Functions of lists within each other, as rules write them, are kept whole though each writes
/// its list more than once.
#[test]
fn spl_keeps_functions_of_lists_within_each_other() {
    for value in [
        "mvjoin(mvdedup(mvsort(mvappend(a,b))),\",\")",
        "mvindex(mvdedup(split(mvjoin(a,\";\"),\";\")),0,2)",
        "mvcount(mvdedup(mvappend(a,mvindex(b,0,-2))))",
        "mvjoin(mvsort(mvdedup(split(a,\",\"))),\"|\")",
        "mvjoin(mvdedup(mvindex(split(a,\",\"),1,-2)),\"|\")",
        "mvjoin(mvsort(mvindex(split(a,\",\"),1,-2)),\"|\")",
    ] {
        let lowered = lower("spl", &format!("index=main | eval x={value}"));
        assert!(lowered.as_drafted, "{value}");
        assert!(lowered.large.is_empty(), "{value}: {:?}", lowered.large);
    }
}

/// A span of time without a number is one of its unit; one with a sign is Splunk's to refuse.
#[test]
fn spl_reads_a_span_as_splunk_does() {
    let module = |span: &str| {
        let query = format!("index=main | bin _time span={span}");
        lower("spl", &query).module.write()
    };
    assert!(module("h").contains(r#""width":"1h""#));
    assert!(!module("h").contains(r#""box""#));
    for span in ["+5", "0", "0h", "9999999999", "3000000h"] {
        assert!(module(span).contains(r#""box""#), "{span}");
    }
}

/// A key that is a time stays one, beside one that is its text. Not measured in Splunk.
#[test]
fn spl_groups_by_a_time_as_it_is() {
    let queries = [
        (
            "index=a | bin _time span=1h | stats count by _time, h",
            r#"["_time",{"field":"_time"}]"#,
        ),
        (
            "index=a | stats count by h, _time",
            r#"["_time",{"field":"$time"}]"#,
        ),
        (
            "| tstats count where index=a by h, _time span=1h",
            r#"["_time",{"field":"_time"}]"#,
        ),
    ];
    for (query, key) in queries {
        let module = lower("spl", query).module.write();
        assert!(module.contains(key), "{query}: {module}");
    }
}

/// A command that names thousands of fields is kept whole, and none of it is a box.
#[test]
fn spl_keeps_a_command_of_many_fields() {
    let all = |one: &dyn Fn(usize) -> String, between: &str| {
        (0..3_000).map(one).collect::<Vec<_>>().join(between)
    };
    for command in [
        format!("eval {}", all(&|i| format!("a{i}=b{i}"), ",")),
        format!("fields {}", all(&|i| format!("a{i}"), ",")),
        format!("rename {}", all(&|i| format!("a{i} as b{i}"), ",")),
        format!("fillnull {}", all(&|i| format!("a{i}"), " ")),
        format!("search {}", all(&|i| format!("a{i}=b"), " OR ")),
        all(&|i| format!("regex a{i}=\"b\""), " | "),
        all(&|i| format!("rex field=a{i} \"(?<b{i}>c)\""), " | "),
    ] {
        let lowered = lower("spl", &format!("index=main | {command}"));
        assert!(
            lowered.as_drafted && lowered.large.is_empty(),
            "{command:.20}: {:?}",
            lowered.gave_up
        );
        assert!(
            !lowered.module.write().contains(r#""box""#),
            "{command:.20}"
        );
    }
}

/// Each group of a `rex` writes the whole pattern: what gets too long by that is a box.
#[test]
fn spl_boxes_a_rex_of_too_many_groups() {
    for (many, boxed) in [(1, false), (100, false), (1_000, true)] {
        let groups: Vec<String> = (0..many).map(|i| format!("(?<b{i}>c)")).collect();
        let groups = groups.concat();
        let lowered = lower("spl", &format!("index=main | rex max_match=0 \"{groups}\""));
        let module = lowered.module.write();
        assert_eq!(module.contains(r#""box""#), boxed, "{many}");
        assert!(module.len() < 2_000_000, "{many}: {}", module.len());
    }
}

/// What the meaning has no answer for is left out by the name of its command.
#[test]
fn spl_leaves_out_an_option_it_has_no_reading_of() {
    for (command, name) in [
        ("mvexpand a limit=\"+2\"", "mvexpand"),
        ("convert timeformat=\"\" ctime(a)", "convert"),
        ("dedup a consecutive=F", "dedup"),
    ] {
        let lowered = lower("spl", &format!("index=main | {command}"));
        assert!(lowered.as_drafted, "{command}");
        let module = lowered.module.write();
        assert!(
            module.contains(r#""box""#) && module.contains(name),
            "{command}: {module}"
        );
    }
}

/// `where` of a file takes a `NOT` over an order as `search` does, which drops a row without `v`
/// (measured on Splunk 10.6.1). A bare word is no comparison, and left out.
#[test]
fn spl_reads_a_not_over_an_order_of_a_file_s_rows() {
    for (terms, boxed) in [
        ("NOT v<3", false),
        ("NOT (k=a OR v>=3)", false),
        ("k=a NOT (NOT v>3)", false),
        ("NOT v=3", false),
        ("v<3 NOT k=a", false),
        ("web1", true),
    ] {
        let lowered = lower("spl", &format!("| inputlookup f.csv where {terms}"));
        let module = lowered.module.write();
        assert_eq!(module.contains(r#""box""#), boxed, "{terms}: {module}");
    }
}

/// A command that orders or changes rows is kept whole with thousands of keys or fields, and an
/// order that is turned round again and again does not grow without end.
#[test]
fn spl_keeps_an_order_of_many_keys() {
    let all = |one: &dyn Fn(usize) -> String, between: &str| {
        (0..1_000).map(one).collect::<Vec<_>>().join(between)
    };
    for command in [
        format!("sort 0 {}", all(&|i| format!("num(a{i})"), " ")),
        format!("dedup {}", all(&|i| format!("a{i}"), " ")),
        format!("convert {}", all(&|i| format!("ctime(a{i})"), " ")),
        all(&|i| format!("makemv delim=\",\" a{i}"), " | "),
        all(&|i| format!("nomv a{i}"), " | "),
        format!("{} | head 5", all(&|_| "reverse".to_owned(), " | ")),
    ] {
        let lowered = lower("spl", &format!("index=main | {command}"));
        assert!(
            lowered.as_drafted && lowered.large.is_empty(),
            "{command:.20}: {:?}",
            lowered.gave_up
        );
        let module = lowered.module.write();
        assert!(module.len() < 4_000_000, "{command:.20}: {}", module.len());
    }
}

/// Each `join` writes the names that stand after it: with many of both the module has an end.
#[test]
fn spl_keeps_many_joins_before_many_names() {
    let joins = vec!["join h [search index=web]"; 40].join(" | ");
    let names: Vec<String> = (0..1_000).map(|i| format!("a{i}")).collect();
    let query = format!("index=main | {joins} | table {}", names.join(" "));
    let module = lower("spl", &query).module.write();
    assert!(module.len() < 8_000_000, "{}", module.len());
}

/// What Splunk refuses of the commands that bring in other rows is a box, and so is what of a
/// lookup file is not proved.
#[test]
fn spl_boxes_what_brings_no_rows() {
    for (query, boxed) in [
        ("index=main | append [search index=web]", false),
        ("| append [search index=web]", true),
        ("index=main | append maxout=5 [search index=web]", true),
        (
            "index=main | join type=LEFT h [search index=web | table h st]",
            false,
        ),
        (
            "index=main | join type=right h [search index=web | table h st]",
            true,
        ),
        (
            "index=main | join h h [search index=web | table h st]",
            true,
        ),
        ("| join h [search index=web | table h st]", true),
        (
            "| multisearch [search index=main] [search index=web]",
            false,
        ),
        (
            "| multisearch [search index=main | head 3] [search index=web]",
            true,
        ),
        (
            "| multisearch [search index=main] [inputlookup labx.csv]",
            true,
        ),
        ("index=main | lookup labx.csv k as h OUTPUT v", false),
        (
            "index=main | lookup labx.csv k as h OUTPUT v local=t",
            false,
        ),
        (
            "index=main | lookup labx.csv k as h OUTPUT v as _time",
            true,
        ),
        ("| inputlookup labx.csv where v>2", false),
        ("| inputlookup labx.csv where web1", true),
    ] {
        let module = lower("spl", query).module.write();
        assert_eq!(module.contains(r#""box""#), boxed, "{query}: {module}");
    }
}

/// Splunk runs an `append` of streamed events as one search, and counts all of 60,000 events of its
/// subsearch. In every other search it takes the first 50,000 rows.
#[test]
fn spl_takes_every_event_of_a_streamed_append() {
    for (query, cut) in [
        ("index=a | append [search index=b] | stats count", false),
        (
            "index=a | eval x=1 | append [search index=b | append [search index=c]]",
            false,
        ),
        ("index=a | append [search index=b | head 5]", true),
        ("index=a | sort 0 h | append [search index=b]", true),
        ("index=a | stats count | append [search index=b]", true),
    ] {
        let module = lower("spl", query).module.write();
        assert_eq!(module.contains("50000"), cut, "{query}: {module}");
    }
}

/// Splunk reads a column of a subsearch whose name is no field as its own words, so which rows such
/// a subsearch keeps is left to it. Any other column is a field, also one whose name has a `$`.
#[test]
fn spl_leaves_columns_that_are_no_fields_to_splunk() {
    for (column, boxed) in [
        ("h", false),
        ("$h", false),
        ("_x", false),
        ("savedsearch", true),
        ("tag::h", true),
        ("query", true),
        ("earliest", true),
    ] {
        let query = format!("index=a [search index=b | eval \"{column}\"=1 | table \"{column}\"]");
        let module = lower("spl", &query).module.write();
        assert_eq!(module.contains(r#""box""#), boxed, "{query}: {module}");
    }
}

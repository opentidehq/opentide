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
            "index=a | rename f(b or c) AS d",
            vec!["f(b or c) AS d"],
        ),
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
        // `LAST` takes two arguments, and `max` one.
        (
            "esql",
            "FROM l | STATS x = LAST(a, b, c > 7 AND d > 8)",
            vec![r#""box":"LAST""#, r#""field":"d""#],
        ),
        (
            "yaral",
            r#"rule r { meta: a = "b" events: $e.metadata.event_type = "X" $e.principal.hostname = $h match: $h over 5m outcome: $a = max($e.principal.port, $e.target.port) condition: $e }"#,
            vec![r#""box":"max""#, r#""field":"target.port""#],
        ),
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
    let queries = [
        (
            "spl",
            r#"index=a | eval ""=m | search b=1"#,
            r#"eval \"\"=m"#,
            "a name is expected, a text that is not empty",
        ),
        (
            "powerquery",
            "a = 1 | lookup o, o from s by n | filter b == 1",
            "| lookup o, o from s by n",
            "a name is set twice",
        ),
    ];
    for (language, query, text, why) in queries {
        let lowered = lower(language, query);
        assert_eq!(lowered.gave_up, None, "{query}");
        assert_eq!(lowered.mended, [why], "{query}");
        let module = lowered.module.write();
        let boxed = format!(r#""args":[{{"const":"{text}"}},["query",{{"const":"#);
        assert!(module.contains(&boxed), "{query}: {module}");
        assert_eq!(
            module.matches(r#""node":"box""#).count(),
            1,
            "{query}: {module}"
        );
        assert_eq!(
            module.matches(r#""node":"filter""#).count(),
            2 - usize::from(language == "kql"),
            "{query}: {module}"
        );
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

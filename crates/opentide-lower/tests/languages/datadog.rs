//! Datadog's log search syntax.

use opentide_datadog::Profile as Surface;
use opentide_lower::datadog::{lower, profile};
use serde_json::{Value, json};

use crate::common::{self, Case};

/// The productions of the grammar and the reserved attributes.
#[test]
fn census() {
    let syntax = opentide_datadog::debug_node_kinds();
    let reserved = opentide_datadog::catalog::Catalog::cached()
        .reserved
        .iter()
        .map(|a| ("attribute", a.name.clone()));
    let catalogue = syntax.into_iter().map(|k| ("syntax", k)).chain(reserved);
    common::census(profile().unwrap(), catalogue, &[]);
}

/// Where a case says that it runs: a rule, unless it says a search.
fn surface(case: &Case) -> Surface {
    match case.with.get("surface").and_then(serde_json::Value::as_str) {
        Some("search") => Surface::Search,
        _ => Surface::Rule,
    }
}

#[test]
fn cases() {
    common::cases(profile().unwrap(), |case| lower(&case.query, surface(case)));
}

/// How deep the objects and lists of a module are in each other.
fn depth(of: &Value) -> usize {
    let below = match of {
        Value::Array(items) => items.iter().map(depth).max(),
        Value::Object(members) => members.values().map(depth).max(),
        _ => return 0,
    };
    1 + below.unwrap_or_default()
}

/// As deep as the parser reads, on a thread with 1 MB of stack: what is
/// past the lowering's bound is a box, and nothing gives up.
#[test]
fn nesting_is_bounded() {
    let mut both = "@a:[1 TO 5]".to_owned();
    let mut values = "[1 TO 5]".to_owned();
    for n in 0..998 {
        let word = if n % 2 == 0 { "OR" } else { "AND" };
        both = format!("({both} {word} @b:{n})");
        values = format!("({values} {word} a*\\ b-c?)");
    }
    let mut not = "@a:1".to_owned();
    for _ in 0..499 {
        not = format!("-({not})");
    }
    for query in [both, not, format!("message:{values}")] {
        let lowered = std::thread::Builder::new()
            .stack_size(1 << 20)
            .spawn(move || lower(&query, Surface::Rule))
            .unwrap()
            .join()
            .unwrap()
            .unwrap();
        assert_eq!(lowered.gave_up, None);
        assert!(lowered.module.write().contains(r#""box":"group""#));
        // The lowest bound that a module's nesting is planned to have.
        let deep = depth(&serde_json::from_str(&lowered.module.write()).unwrap());
        assert!(deep <= 64, "{deep}");
    }
}

/// What a live organisation answered to each probe, an open value being one
/// that every candidate answers alike.
#[test]
fn oracle() {
    let probes = common::root().join("crates/testdata/oracles/datadog");
    let read = |name: &str| std::fs::read_to_string(probes.join(name)).unwrap();
    let given: Value = serde_json::from_str(&read("events.json")).unwrap();
    let mut cases = Vec::new();
    for line in read("expected.tsv").lines().skip(1) {
        let columns: Vec<&str> = line.split('\t').collect();
        let [name, rules, _, matched] = columns.as_slice() else {
            panic!("{line}");
        };
        if *rules != "OK" {
            continue;
        }
        let events: Vec<Value> = given[*name]
            .as_array()
            .unwrap()
            .iter()
            .map(|event| {
                // What scripts/engine/oracles/datadog/live.py sends with each.
                let mut fields = json!({
                    "source": "otprobe", "tags": ["env:probe"], "env": "probe",
                    "host": "probe-host", "message": "probe", "service": "otprobe",
                });
                for (key, value) in event.as_object().unwrap() {
                    match key.as_str() {
                        "message" => fields["message"] = value.clone(),
                        "ddtags" => {
                            let (key, tag) = value.as_str().unwrap().split_once(':').unwrap();
                            fields["tags"] = json!([value]);
                            fields[key] = json!(tag);
                        }
                        _ => fields[format!("@{key}")] = value.clone(),
                    }
                }
                json!({ "fields": fields })
            })
            .collect();
        let ids: Vec<String> = ('a'..='z')
            .zip(matched.chars())
            .filter(|(_, hit)| *hit == '1')
            .map(|(id, _)| id.to_string())
            .collect();
        let case: Case = serde_json::from_value(json!({
            "name": name, "query": read(name).trim_end_matches('\n'), "covers": [],
            "says": "measured", "source": "expected.tsv", "events": events, "ids": ids,
        }))
        .unwrap();
        cases.push(case);
    }
    assert!(cases.len() > 50, "{} probes", cases.len());
    let run: Vec<(&Case, Value)> = cases
        .iter()
        .map(|case| {
            let lowered = lower(&case.query, Surface::Rule).unwrap();
            assert_eq!(lowered.gave_up, None, "{}", case.name);
            (case, serde_json::from_str(&lowered.module.write()).unwrap())
        })
        .collect();
    let wrong = common::run(&run);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A list of 3,000 parts takes some ten times what one of 300 does. The bound
/// is far from both that and the hundred times of a quadratic one.
#[test]
fn a_long_list_is_linear() {
    let clauses = |parts: usize| {
        let of: Vec<String> = (0..parts).map(|n| format!("@a:{n}")).collect();
        of.join(" OR ")
    };
    // One part that is no plain value makes each of them a test of its own.
    let values = |parts: usize| {
        let of: Vec<String> = (0..parts).map(|n| n.to_string()).collect();
        format!("@a:(-x OR {})", of.join(" OR "))
    };
    // A glued term: its sides, its words, and sides that a value searches.
    let glued = |of: &str, by: &str, parts: usize| {
        let all: Vec<String> = (0..parts).map(|n| format!("w{n}")).collect();
        format!("{of}{}", all.join(by))
    };
    let takes = |query: String| {
        (0..3)
            .map(|_| {
                let start = std::time::Instant::now();
                assert_eq!(lower(&query, Surface::Rule).unwrap().gave_up, None);
                start.elapsed()
            })
            .min()
            .unwrap()
    };
    for (short, long) in [
        (clauses(300), clauses(3000)),
        (values(300), values(3000)),
        (glued("", "&&", 300), glued("", "&&", 3000)),
        (glued("", "-", 300), glued("", "-", 3000)),
        (glued("*:", "&&", 300), glued("*:", "&&", 3000)),
    ] {
        let (short, long) = (takes(short), takes(long));
        assert!(long < short * 40, "300: {short:?}, 3000: {long:?}");
    }
}

/// Every fixture that parses, and every query that Datadog publishes, but
/// those that `EXCEPTIONS.toml` says do not parse.
#[test]
fn corpus() {
    let testdata = common::root().join("crates/testdata");
    let mut queries = Vec::new();
    let fixtures = testdata.join("corpus/datadog");
    for entry in std::fs::read_dir(&fixtures).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        if name.contains("__valid.") {
            // The first line is the fixture's tag, never query text.
            let text = std::fs::read_to_string(&path).unwrap();
            let body: Vec<&str> = text.lines().skip(1).collect();
            queries.push((name, body.join("\n")));
        }
    }
    let external = testdata.join("conformance/external/datadog");
    let exceptions = std::fs::read_to_string(external.join("EXCEPTIONS.toml")).unwrap();
    let published = std::fs::read_to_string(external.join("published.jsonl")).unwrap();
    for (n, line) in published.lines().enumerate() {
        let entry: serde_json::Value = serde_json::from_str(line).unwrap();
        let query = entry["query"].as_str().unwrap();
        let quoted = serde_json::to_string(query).unwrap();
        if exceptions.contains(&quoted) || exceptions.contains(&format!("'{query}'")) {
            continue;
        }
        queries.push((format!("published.jsonl:{}", n + 1), query.to_owned()));
    }
    queries.sort();
    common::corpus(profile().unwrap(), &queries, |q| lower(q, Surface::Rule));
}

/// The module of a query, which is one that the lowering does not give up.
#[expect(clippy::unwrap_used, reason = "a test's helper")]
fn module(query: &str) -> Value {
    let lowered = lower(query, Surface::Rule).unwrap();
    assert_eq!(lowered.gave_up, None, "{query}");
    serde_json::from_str(&lowered.module.write()).unwrap()
}

/// What each box of a module is given beside the row, in the order it writes them.
#[expect(clippy::unwrap_used, reason = "a test's helper")]
fn boxes(of: &Value, into: &mut Vec<(String, Vec<String>)>) {
    match of {
        Value::Array(items) => items.iter().for_each(|one| boxes(one, into)),
        Value::Object(members) => {
            if let Some(name) = members.get("box") {
                let args = members["args"].as_array().unwrap().iter();
                let texts = args.filter_map(|one| Some(one.get("const")?.as_str()?.to_owned()));
                into.push((name.as_str().unwrap().to_owned(), texts.collect()));
            }
            members.values().for_each(|one| boxes(one, into));
        }
        _ => {}
    }
}

/// A part of a group of values that nobody lowers asks of its field, so that
/// two fields may answer differently.
#[test]
fn a_box_in_a_group_of_values_names_its_field() {
    let mut of = Vec::new();
    boxes(
        &module("@a:(x~ OR zz) -@b:(x~ OR zz) *:(x~ OR zz)"),
        &mut of,
    );
    let asked = |field: &str| ("value".to_owned(), vec!["x~".to_owned(), field.to_owned()]);
    assert_eq!(of, [asked("@a"), asked("@b"), asked("$*")]);

    // A term with two `!` in it, and a group that is deeper than is lowered.
    let deep = "(-(-(-(-(-(-(-(-zz))))))))";
    for (group, name, text) in [
        ("(x!y!z OR zz)".to_owned(), "!", "x!y!z"),
        (deep.to_owned(), "group", "-(-zz)"),
    ] {
        let mut of = Vec::new();
        boxes(&module(&format!("-@a:{group} -@b:{group}")), &mut of);
        let asked = |field: &str| (name.to_owned(), vec![text.to_owned(), field.to_owned()]);
        assert_eq!(of, [asked("@a"), asked("@b")], "{group}");
    }
}

/// A field without a name or with a wildcard in it, and a `CIDR` without
/// blocks or with one that is none, are boxes: nothing says what they find, nor
/// what `-` before them does.
#[test]
fn a_field_that_no_page_describes_is_a_box() {
    for (query, name) in [
        (r#"_exists_:"" @b:1"#, "_exists_"),
        (r#"_missing_:"" @b:1"#, "_exists_"),
        ("_exists_:foo!bar", "_exists_"),
        (r#""":x"#, "field"),
        ("-@http.*:x", "field"),
        ("-CIDR(@a)", "CIDR"),
        ("-CIDR(@a*,10.0.0.0/8)", "CIDR"),
        ("-CIDR(@a,10.0.0.0/33)", "CIDR"),
        ("-CIDR(@a,x)", "CIDR"),
        ("-CIDR(@a,10.0.0.0/8,x)", "CIDR"),
        // A sigil alone is a field without a name.
        ("-@:x", "field"),
        ("-#:x", "field"),
        ("-_exists_:@", "_exists_"),
    ] {
        let mut of = Vec::new();
        boxes(&module(query), &mut of);
        let names: Vec<&str> = of.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(names, [name], "{query}");
    }
}

/// No page says what `&&` finds beside `**` or `?`, beside `*` and a side of more
/// than one word, behind a negation, or beside a
/// sign or an escaped space. So such a term is a box in free text, and under `*:`
/// and `message:` where the `&&` is written outside quotes: a value's signs are
/// read before its quotes are settled.
#[test]
fn both_words_beside_what_no_page_combines_with_them_is_a_box() {
    for (query, name) in [
        ("a**b&&c", "&&"),
        ("-te?t&&x", "&&"),
        ("x!a**b&&c", "&&"),
        ("*:a**b&&c", "value"),
        ("*:te?t&&x", "value"),
        ("-message:a**b&&c", "value"),
        ("-a&&b", "&&"),
        ("NOT a&&b", "&&"),
        ("a!b&&c", "&&"),
        ("a&&!b&&c", "&&"),
        ("@x:y!b&&c", "&&"),
        ("a&&-b", "&&"),
        ("a&&+b", "&&"),
        (r"a\ &&b", "&&"),
        (r"a&&\ b", "&&"),
        (r"a*&&b\ c", "&&"),
        ("a*&&b-c", "&&"),
        ("-(a&&b)", "&&"),
        ("*:a&&-b", "value"),
        ("*:a*&&b-c", "value"),
        ("*:(x -a&&b)", "value"),
        ("message:(x -a&&b)", "value"),
    ] {
        let mut of = Vec::new();
        boxes(&module(query), &mut of);
        let names: Vec<&str> = of.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(names, [name], "{query}");
    }
    // One `*` stays within a word, an attribute is compared whole, a field's
    // negation is of the whole value, and what is escaped or quoted is no sign.
    for query in [
        "alpha&&bet*",
        "*:alpha&&bet*",
        "@a:te?t&&x",
        "a**b",
        "a&&b",
        "a&&!b",
        "a&&b!c",
        "a-&&b",
        "a*&&b&&c*",
        "a&&*",
        "-(a&&b OR c)",
        "-*:a&&b",
        "-@x:a&&b",
        "@x:(y -a&&b)",
        "@x:a&&-b",
        r"a&&\-b",
        r"a&&b\ c",
        r#"-"a&&b""#,
        r#"a&&"-b""#,
    ] {
        let mut of = Vec::new();
        boxes(&module(query), &mut of);
        assert!(of.is_empty(), "{query}: {of:?}");
    }
}

/// A wildcard word long enough makes a pattern that a module does not read:
/// its part is a box, and the rest of the query stays.
#[test]
fn a_pattern_that_is_not_read_is_a_box_of_its_part() {
    // Each `?` is written in some 25 characters and a pattern is read up to
    // 65,536 of them.
    let long = "a?".repeat(5_000);
    for (query, unread) in [
        (format!("@a:{long} @b:1"), 1),
        (format!("@a:(x OR {long}) @b:1"), 1),
        (format!("{long} @b:1"), 1),
        // One box for the word and one for the value.
        (format!("{long} -@a:{long} @b:1"), 2),
    ] {
        let lowered = lower(&query, Surface::Rule).unwrap();
        assert_eq!(lowered.gave_up, None, "{}", query.len());
        assert_eq!(lowered.unread.len(), unread, "{}", query.len());
        let mut of = Vec::new();
        boxes(&module(&query), &mut of);
        let names: Vec<&str> = of.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(names, vec!["regex"; unread], "{}", query.len());
    }
}

/// What `alerting` says holds where no pattern is unread: so it is of the
/// patterns that wildcards are written as, each kind of them, in text of any
/// script and with control characters.
#[test]
fn the_patterns_of_wildcards_are_read() {
    let odd =
        "é\u{1}\u{7f}\u{85}ß中𝔸\u{301}\\(\\)\\[\\]\\{\\}\\|\\^\\$\\.\\+\\\\\\*\\?\\-\\<\\>\\ ";
    for query in [
        format!("@a:?{odd}* *:{odd}?* ?{odd}** {odd}?\\ {odd}*"),
        format!("@a:(y OR ?{odd}) \"{odd}*?\""),
        "a?b**c @a:x*?y a*\\ b?".to_owned(),
        format!("@a:{}", "a?".repeat(1_000)),
        format!("{}b", "*".repeat(1_000)),
    ] {
        let lowered = lower(&query, Surface::Rule).unwrap();
        assert_eq!(lowered.gave_up, None, "{query}");
        assert!(lowered.unread.is_empty(), "{query}: {:?}", lowered.unread);
    }
}

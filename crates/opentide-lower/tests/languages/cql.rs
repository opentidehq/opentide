//! The CrowdStrike Query Language.

use std::path::Path;

use opentide_lower::cql::{Definitions, lower, profile};
use serde_json::{Value, json};

use crate::common;

#[test]
fn census() {
    let functions = opentide_cql::catalog::Catalog::cached()
        .functions
        .iter()
        .map(|f| ("function", f.name.clone()));
    common::census(profile().unwrap(), functions, &[]);
}

#[test]
fn cases() {
    common::cases(profile().unwrap(), |case| {
        lower(&case.query, &definitions(&case.with))
    });
}

/// What a case gives beside its query: `{"saved_searches": {name: text}}`.
fn definitions(with: &Value) -> Definitions {
    let mut out = Definitions::default();
    for (name, text) in with["saved_searches"].as_object().into_iter().flatten() {
        let text = text.as_str().unwrap_or_default().to_owned();
        out.saved_searches.insert(name.clone(), text);
    }
    out
}

/// The queries under a directory that are meant to parse.
#[expect(
    clippy::unwrap_used,
    reason = "a test that cannot read its files fails"
)]
fn queries(dir: &Path, keep: fn(&str) -> bool, out: &mut Vec<(String, String)>) {
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            queries(&path, keep, out);
            continue;
        }
        let file = path.file_name().unwrap().to_string_lossy().into_owned();
        if keep(&file) {
            let text = std::fs::read_to_string(&path).unwrap();
            // The first line of a fixture says which rule it is for, to
            // the corpus gate, and is not CQL.
            let query = match text.split_once('\n') {
                Some((first, rest)) if first.starts_with("# prod:") => rest.to_owned(),
                _ => text,
            };
            out.push((file, query));
        }
    }
}

#[test]
fn corpus() {
    let data = common::root().join("crates/testdata");
    let mut all = Vec::new();
    queries(
        &data.join("corpus/cql"),
        |f| f.ends_with("__valid.cql"),
        &mut all,
    );
    queries(
        &data.join("conformance/external/cql"),
        |f| Path::new(f).extension().is_some_and(|e| e == "cql") && !f.contains(".broken."),
        &mut all,
    );
    common::corpus(profile().unwrap(), &all, |query| {
        lower(query, &Definitions::default())
    });
}

/// The first window a source of the module has, without the places.
fn window(query: &str) -> Option<Value> {
    fn bare(of: &mut Value) {
        match of {
            Value::Object(all) => {
                all.remove("at");
                all.values_mut().for_each(bare);
            }
            Value::Array(all) => all.iter_mut().for_each(bare),
            _ => {}
        }
    }
    fn find(of: &Value) -> Option<Value> {
        match of {
            Value::Object(all) => all
                .get("window")
                .cloned()
                .or_else(|| all.values().find_map(find)),
            Value::Array(all) => all.iter().find_map(find),
            _ => None,
        }
    }
    let module = lower(query, &Definitions::default()).ok()?.module.write();
    let mut module: Value = serde_json::from_str(&module).ok()?;
    bare(&mut module);
    find(&module)
}

/// A case has no run with a window, so this reads the module.
#[test]
fn a_subquery_reads_the_window_its_start_and_end_say() {
    let ago = |length: &str| {
        let length = json!({"const": length, "type": "duration"});
        json!({"call": "subtract", "args": [{"run": "end"}, length]})
    };
    let (start, end) = (json!({"run": "start"}), json!({"run": "end"}));
    let join = |rest: &str| format!("a=1 | join(query={{b=2}}, field=k{rest})");
    let table =
        r#"defineTable(query={b=2}, include=[k], name="t", start=1d) | match("t", field=k)"#;
    let says = |from: &Value, to: &Value| Some(json!({"from": from, "to": to}));
    assert_eq!(window(&join("")), None);
    assert_eq!(window(&join(", start=7d")), says(&ago("7d"), &end));
    assert_eq!(window(&join(", end=1d")), says(&start, &ago("1d")));
    let both = says(&ago("7d"), &ago("1d"));
    assert_eq!(window(&join(", start=7d, end=1d")), both);
    assert_eq!(window(table), says(&ago("1d"), &end));
}

/// The stack of the browser's WASM module. A Windows or coverage build has
/// larger frames, as `opentide-cql`'s depth tests say.
#[cfg(not(any(coverage, windows)))]
const SMALL_STACK: usize = 1 << 20;
#[cfg(any(coverage, windows))]
const SMALL_STACK: usize = 8 << 20;

#[test]
fn deep_and_long_queries_lower_on_a_small_stack() {
    let nested = |open: &str, inner: &str, close: &str, n: usize| {
        format!("{}{inner}{}", open.repeat(n), close.repeat(n))
    };
    let chain = |stage: &str, n: usize| vec![stage; n].join(" | ");
    let queries = [
        nested("not ", "a=1", "", 990),
        nested("not (b=1 or ", "a=1", ")", 300),
        format!("x := {}", nested("lower(", "a", ")", 990)),
        format!("x := {}", nested("if(a==1, then=", "1", ", else=2)", 300)),
        chain("a=1", 500),
        chain("join(query={a=1}, field=a)", 200),
        format!("a match {{ 1 => {} ; * => * }}", chain("a=1", 300)),
        format!("case {{ {} ; * }}", chain("a=1", 300)),
        nested("appendAggregation({ ", "count()", " })", 200),
        chain("appendAggregation(count())", 300),
        chain(r#"array:sort("a[]", asArray="b[]")"#, 300),
        chain(r#"array:intersection("a[]", as="a[]")"#, 100),
        chain(
            r#"array:eval("a[]", asArray="b[]", var=e, function={b := e})"#,
            300,
        ),
        format!(
            r#"array:eval("a[]", var=e, function={{ {} | a := e }})"#,
            chain("e != 1", 900)
        ),
        format!(
            r#"array:eval("a[]", function={{a := {}a}})"#,
            "a+".repeat(900)
        ),
    ];
    for query in queries {
        let start: String = query.chars().take(40).collect();
        let run = move || lower(&query, &Definitions::default());
        let thread = std::thread::Builder::new().stack_size(SMALL_STACK);
        let lowered = thread.spawn(run).unwrap().join().unwrap();
        assert!(lowered.is_ok_and(|l| l.gave_up.is_none()), "{start}");
    }
}

/// Saved searches that call themselves, that double with each level and that
/// nest as deep as is read, on the same stack.
#[test]
fn saved_searches_end_and_stay_small() {
    let with = |all: &[(&str, String)]| {
        let mut out = Definitions::default();
        for (name, text) in all {
            out.saved_searches.insert((*name).to_owned(), text.clone());
        }
        out
    };
    let twice = |next: &str| format!("join(query={{${next}()}}, field=a) | ${next}()");
    let names = ["s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7"];
    let doubling: Vec<(&str, String)> = names
        .windows(2)
        .map(|w| (w[0], twice(w[1])))
        .chain([("s7", "a=1".to_owned())])
        .collect();
    let chain: Vec<(&str, String)> = names
        .windows(2)
        .map(|w| (w[0], format!("case {{ a=1 | ${}() ; * }}", w[1])))
        .collect();
    let long = vec!["?x"; 2_000].join(" ");
    let growing = [
        ("s0", format!("$s1(x=\"{}\")", "y".repeat(500))),
        ("s1", long),
    ];
    let cases = [
        ("$s0()", with(&[("s0", "a=1 | $s0()".to_owned())])),
        (
            "$s0()",
            with(&[("s0", "$s1()".to_owned()), ("s1", "$s0()".to_owned())]),
        ),
        ("$s0() | $s0()", with(&doubling)),
        ("$s0()", with(&chain)),
        ("$s0()", with(&growing)),
    ];
    for (query, definitions) in cases {
        let run = move || {
            let lowered = lower(query, &definitions);
            lowered.map(|l| (l.module.write().len(), l.gave_up))
        };
        let thread = std::thread::Builder::new().stack_size(SMALL_STACK);
        let lowered = thread.spawn(run).unwrap().join().unwrap();
        let (length, gave_up) = lowered.unwrap();
        assert_eq!(gave_up, None, "{query}");
        assert!(length < 2_000_000, "{query}: {length}");
    }
}

/// A link that a saved search holds, or that its argument makes, would be lost
/// in a query of `correlate()`, so the call is a box.
#[test]
fn a_correlate_that_a_saved_search_may_link_is_a_box() {
    let call = "correlate(a: {$s(x=a.aid)}, b: {b=1 | aid <=> a.aid}, within=1h)";
    for (text, boxed) in [
        ("#e=p", false),
        ("aid <=> a.aid", true),
        ("#e=p | $inner()", true),
        ("#e=p | count()", true),
        ("#e=?x", true),
    ] {
        let mut definitions = Definitions::default();
        let searches = &mut definitions.saved_searches;
        searches.insert("s".to_owned(), text.to_owned());
        searches.insert("inner".to_owned(), "aid <=> a.aid".to_owned());
        let query = if text == "#e=p" {
            call.replace("x=a.aid", "")
        } else {
            call.to_owned()
        };
        let module = lower(&query, &definitions).map(|l| l.module.write());
        let module = module.unwrap_or_default();
        assert_eq!(module.contains("\"box\":\"correlate\""), boxed, "{text}");
    }
}

/// Forms that their pages leave open or that a list column cannot show are a
/// box, not an answer that leaves a part of the query out.
#[test]
fn what_would_be_ignored_is_a_box() {
    let list = r#"array:eval("q[]", asArray="b[]", var=v, function={b := v})"#;
    let after = |stage: &str| format!("{list} | {stage}");
    let cases = [
        (
            r#"kvParse(as=a, prefix=b) | table([a.x])"#.to_owned(),
            "kvParse",
        ),
        (
            r#"kvParse(prefix="a.") | table([a.x])"#.to_owned(),
            "kvParse",
        ),
        (
            r#"parseTimestamp("MMM d HH:mm:ss", field=t, timezone=UTC)"#.to_owned(),
            "parseTimestamp",
        ),
        (
            r#"parseTimestamp("MMM dyyyy HH:mm:ss", field=t, timezone=UTC)"#.to_owned(),
            "parseTimestamp",
        ),
        (
            r#"parseTimestamp("yyyy MMM dHH:mm:ss", field=t, timezone=UTC)"#.to_owned(),
            "parseTimestamp",
        ),
        (
            r#"parseTimestamp("MM/dd HH:mm:ss", field=t, timezone=UTC)"#.to_owned(),
            "parseTimestamp",
        ),
        (
            "m := array:reduceColumn(a, var=x, function=max(x))".to_owned(),
            "array:reduceColumn",
        ),
        ("$s(m=1)".to_owned(), "saved search"),
        (after("b[0] := 5"), ":="),
        (after("drop([b[0]])"), "drop"),
        (after("rename(b[0], as=c)"), "rename"),
        (after("rename(c, as=b[0])"), "rename"),
        (after(r#"replace("2", with="x", field=b[0])"#), "replace"),
        (after(r#"lower(c, as="b[0]")"#), "lower"),
        (after("round(b[0])"), "round"),
    ];
    let mut definitions = Definitions::default();
    let search = ("s".to_owned(), "x=?n".to_owned());
    definitions.saved_searches.extend([search]);
    for (query, name) in cases {
        let module = lower(&query, &definitions).map(|l| l.module.write());
        let boxed = format!("\"box\":\"{name}\"");
        assert!(module.unwrap_or_default().contains(&boxed), "{query}");
    }
}

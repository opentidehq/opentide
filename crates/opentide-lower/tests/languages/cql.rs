//! The CrowdStrike Query Language.

use std::path::Path;

use opentide_lower::cql::{lower, profile};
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
    common::cases(profile().unwrap(), |case| lower(&case.query));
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
    common::corpus(profile().unwrap(), &all, lower);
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
    let module = lower(query).ok()?.module.write();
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
    ];
    for query in queries {
        let start: String = query.chars().take(40).collect();
        let run = move || opentide_lower::cql::lower(&query);
        let thread = std::thread::Builder::new().stack_size(SMALL_STACK);
        let lowered = thread.spawn(run).unwrap().join().unwrap();
        assert!(lowered.is_ok_and(|l| l.gave_up.is_none()), "{start}");
    }
}

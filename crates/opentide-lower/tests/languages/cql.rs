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

/// `split()` of a list column, which is proved where no text reads a field of an
/// element: a saved search that does makes the elements objects, and the call a box.
#[test]
fn split_asks_saved_searches_for_element_fields() {
    let query = "split(b) | a := splitString(x, by=\",\") | split(a) | $after()";
    let lowered = |after: &str| {
        let definitions = definitions(&json!({"saved_searches": {"after": after}}));
        let lowered = lower(query, &definitions).expect("a module");
        lowered.module.write().matches("\"expand\"").count()
    };
    // The first split() is lowered either way.
    assert_eq!(lowered("a=*"), 2);
    assert_eq!(lowered("a.name=*"), 1);
    assert_eq!(lowered("a[0].name=*"), 1);
    assert_eq!(lowered("y=\"`a`.name\""), 1);
}

/// The module of a query without the places.
fn placeless(query: &str) -> Option<Value> {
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
    let module = lower(query, &Definitions::default()).ok()?.module.write();
    let mut module: Value = serde_json::from_str(&module).ok()?;
    bare(&mut module);
    Some(module)
}

/// The first window a source of the module has.
fn window(query: &str) -> Option<Value> {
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
    find(&placeless(query)?)
}

/// What the windows are in the module; `tests/cases/cql.json` has what they give.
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

/// functions-join: "For events in the subquery that do not have one or more of the named
/// include fields, the output will be the empty string", so an included column holds a
/// text: a later stage reads it as one.
#[test]
fn an_included_column_is_not_taken_for_a_number() {
    let query = "t=a | join(query={t=b | groupBy(u, function=count(as=n))}, field=u, include=[n]) \
                 | groupBy(n)";
    let module = placeless(query).unwrap_or_default().to_string();
    assert!(
        module.contains(r#""args":[{"field":"n"}],"call":"cast""#),
        "{module}"
    );
}

/// A negated join reads the rows of its subquery up to `limit`, as every join does.
#[test]
fn a_negated_join_reads_no_more_rows_than_its_limit() {
    let module = placeless("t=a | !join(query={t=b}, field=u, limit=7)")
        .unwrap_or_default()
        .to_string();
    assert!(module.contains(r#""n":7,"#), "{module}");
}

/// syntax-time-relative: a unit in lower case after at most one space, above zero. Any other
/// `start` is left to LogScale.
#[test]
fn a_subquery_reads_a_start_as_the_page_writes_relative_times() {
    for (call, then) in [
        ("join(query={b=2}, field=k", "a=1"),
        (
            r#"defineTable(query={b=2}, include=[k], name="t""#,
            r#"match("t", field=k)"#,
        ),
    ] {
        for read in ["7d", "2 hours", "1month", "1mon", "1y", "500ms", "24h"] {
            let query = format!("{call}, start=\"{read}\") | {then}");
            assert!(window(&query).is_some(), "{query}");
        }
        for left in [
            "7D",
            "2Hours",
            "15mins",
            "2  hours",
            " 7d",
            "0d",
            "1700000000000",
            "now",
        ] {
            let query = format!("{call}, start=\"{left}\") | {then}");
            assert!(window(&query).is_none(), "{query}");
        }
    }
}

/// An inner join is the default, so `!join()` may write it. What the inverse of a left join
/// is, the page does not say.
#[test]
fn a_negated_join_may_say_that_it_is_an_inner_one() {
    let module = |mode: &str| placeless(&format!("t=a | !join(query={{t=b}}, field=u{mode})"));
    assert_eq!(module(", mode=inner"), module(""));
    assert_ne!(module(", mode=left"), module(""));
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

/// A call is lowered as the text it is written out to: a parameter is the argument's text, or
/// its default, and the context is told which search it was. What `expansion` returns is trusted
/// to be that (`docs/internal/proofs.md`).
#[test]
fn a_saved_search_is_lowered_as_the_text_it_is_written_out_to() {
    let mut definitions = Definitions::default();
    definitions.saved_searches.insert(
        "s".to_owned(),
        r#"name=?{who="nobody"} | x := 1"#.to_owned(),
    );
    for (query, who) in [(r#"$s(who="ann")"#, "ann"), ("$s()", "nobody")] {
        let lowered = lower(query, &definitions).unwrap();
        assert_eq!(lowered.gave_up, None, "{query}");
        let module = lowered.module.write();
        assert!(module.contains(&format!("\"{who}\"")), "{query}: {module}");
        assert!(!module.contains(r#""box":"saved search""#), "{query}");
        assert!(module.contains("saved_search::s"), "{query}: {module}");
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
        // A column of a table whose name begins with `$` is not one of the module's own.
        (
            r#"match(file="t.csv", field=k, column=k, include=["$x"])"#.to_owned(),
            "match",
        ),
        (
            r#"match(file="t.csv", field=[k, j], column=["$k", j], include=[x], nrows=2)"#
                .to_owned(),
            "match",
        ),
        (
            r#"matchAsArray(file="t.csv", field=k, column=k, include=["$x"], asArray="m[]", nrows=2)"#
                .to_owned(),
            "matchAsArray",
        ),
        (
            r#"readFile("t.csv", include=["$x"])"#.to_owned(),
            "readFile",
        ),
        (
            r#"correlate(A: {a=1} include: ["$x"], B: {a=2 | k<=>A.k} include: [k], within=1h)"#
                .to_owned(),
            "correlate",
        ),
        (
            r#"correlate(A: {a=1} include: [k], B: {a=2 | k<=>A."$k"} include: [k], within=1h)"#
                .to_owned(),
            "correlate",
        ),
        (r#"split("a*b")"#.to_owned(), "split"),
        (after("b[0] := 5"), ":="),
        (after("drop([b[0]])"), "drop"),
        (after("rename(b[0], as=c)"), "rename"),
        (after("rename(c, as=b[0])"), "rename"),
        (after(r#"replace("2", with="x", field=b[0])"#), "replace"),
        (after(r#"lower(c, as="b[0]")"#), "lower"),
        (after("round(b[0])"), "round"),
        // Whether the elements past those written stay is not said.
        (
            after(r#"splitString(field=m, by=",", as=b)"#),
            "splitString",
        ),
        (
            "correlate(a: {x=1}, b: {x=2 | u <=> a.u}, within=1h, \
             aggregation=[v: {x=3 | u <=> a.u | count(foo=1)}])"
                .to_owned(),
            "correlate",
        ),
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

/// A limit past the most that `sort()` keeps, and an `order` or a `type` that is
/// neither one word for every field nor one for each, are refused by LogScale: a box.
#[test]
fn what_a_sort_cannot_be_asked_for_is_a_box() {
    boxes(
        "sort",
        &[
            ("sort(n, limit=200001)", true),
            ("sort(n, limit=200000)", false),
            ("sort(n, limit=max)", false),
            ("sort([a, b, c], order=[asc, desc])", true),
            ("sort([a, b, c], order=[asc, desc, asc])", false),
            ("sort([a, b], type=[number, string, string])", true),
            ("sort([a, b], type=string)", false),
        ],
    );
    boxes(
        "table",
        &[
            ("table([n], limit=200001)", true),
            ("table([n], limit=max)", false),
        ],
    );
    boxes("head", &[("head(200001)", true), ("head(200000)", false)]);
}

/// The rows of an array of objects have the fields of each, whose names no module knows. So
/// where all columns are shown, or read by what is not told which, LogScale is asked of an
/// event with such a field.
#[test]
fn a_split_that_shows_all_columns_asks_for_the_fields_of_an_object() {
    // Each `split()` asks of an event with more elements than are read, and one whose
    // columns are all shown asks a second time, of the fields of an object.
    each_asks_twice(&[
        ("split(a)", true),
        ("split(a) | k=1", true),
        ("split(a) | sort(k) | head(5)", true),
        ("split(a) | split(b)", true),
        ("split(a) | select([\"a[1]\", _index])", true),
        (
            "split(a) | array:contains(\"a[]\", value=q) | count()",
            true,
        ),
        ("split(a) | split(a) | count()", true),
        ("parseJson(f) | split(a) | select([\"a[1]\", _index])", true),
        ("split(a) | select([\"b[1]\", ab, _index])", false),
        (
            "split(a) | match(\"t.csv\", field=k, include=[\"a[1]\"], strict=false) | select([\"a[1]\"])",
            true,
        ),
        (
            "split(a) | join({x=1}, field=k, include=[\"a[1]\"], mode=left) | select([\"a[1]\"])",
            true,
        ),
        ("split(a) | count()", false),
        ("split(a) | select([k, _index])", false),
        ("split(a) | split(b) | groupBy(k)", false),
        ("parseJson(f) | split(a) | groupBy(k)", false),
        ("parseJson(f) | select([k, a[0], a[1]]) | split(k)", true),
    ]);
    // Brackets make the whole call LogScale's.
    boxes("split", &[("split(\"a[]\") | count()", true)]);
}

/// functions-join ("Minimum 1", "Maximum 200000"), functions-match ("Maximum 500"),
/// functions-selfjoin and functions-readfile ("Minimum 1"): a number of rows outside of
/// what the page allows is a box.
#[test]
fn a_join_asked_for_more_or_fewer_rows_than_its_page_allows_is_a_box() {
    boxes(
        "join",
        &[
            ("join({x=1}, field=u, limit=0)", true),
            ("join({x=1}, field=u, limit=1)", false),
            ("join({x=1}, field=u, limit=200000)", false),
            ("join({x=1}, field=u, limit=200001)", true),
            ("join({x=1}, field=u, max=0)", true),
            ("join({x=1}, field=u, max=1)", false),
        ],
    );
    boxes(
        "match",
        &[
            ("match(file=\"a.csv\", field=u, include=r, nrows=0)", true),
            ("match(file=\"a.csv\", field=u, include=r, nrows=1)", false),
            (
                "match(file=\"a.csv\", field=u, include=r, nrows=500)",
                false,
            ),
            ("match(file=\"a.csv\", field=u, include=r, nrows=501)", true),
        ],
    );
    // `nrows` is required of `matchAsArray()`, from 1 to 10, and it has no `mode`; the
    // values of `mode` are written in small letters (functions-match, functions-matchasarray).
    boxes(
        "match",
        &[("match(file=\"a.csv\", field=u, include=r, mode=CIDR)", true)],
    );
    boxes(
        "!match",
        &[("!match(file=\"a.csv\", field=u, mode=Glob)", true)],
    );
    boxes(
        "!matchAsArray",
        &[
            ("!matchAsArray(file=\"a.csv\", field=u)", true),
            ("!matchAsArray(file=\"a.csv\", field=u, nrows=11)", true),
            (
                "!matchAsArray(file=\"a.csv\", field=u, nrows=1, mode=string)",
                true,
            ),
            ("!matchAsArray(file=\"a.csv\", field=u, nrows=10)", false),
        ],
    );
    boxes(
        "selfJoin",
        &[
            (
                "selfJoin(u, where=[{a=1}, {b=1}], collect=[a], limit=0)",
                true,
            ),
            (
                "selfJoin(u, where=[{a=1}, {b=1}], collect=[a], limit=1000000)",
                false,
            ),
            (
                "selfJoin(u, where=[{a=1}, {b=1}], collect=[a], limit=1000001)",
                true,
            ),
        ],
    );
    boxes(
        "readFile",
        &[
            ("readFile(\"a.csv\", include=[a], limit=0)", true),
            ("readFile(\"a.csv\", include=[a], limit=1)", true),
        ],
    );
}

/// Where `match()` takes several rows of a key, the events it makes hold the same
/// keys, so the box that gives them their rows may answer each differently.
#[test]
fn the_rows_match_takes_of_a_repeated_key_may_differ() {
    let one = module("match(file=\"a.csv\", field=u, include=r)");
    assert!(one.contains(r#""same_answer":"always""#), "{one}");
    let several = module("match(file=\"a.csv\", field=u, include=r, nrows=2)");
    assert!(several.contains(r#""box":"match row""#), "{several}");
    assert!(!several.contains("same_answer"), "{several}");
}

/// A filter or a value that no page gives a meaning is a box of the event and of its
/// own text, so it has one answer for an event and no value where it fails.
#[test]
fn a_form_is_a_box_of_the_event_and_its_text() {
    for (query, name, text) in [
        (r"a=/(?<n>x)\k<n>/", "regex", r"a=/(?<n>x)\k<n>/"),
        ("b := [1]", "expression", "[1]"),
    ] {
        let found = the_box(query, name);
        assert_eq!(found["reads"], "args", "{found}");
        assert_eq!(found["same_answer"], "always", "{found}");
        assert_eq!(found["on_failure"], "missing", "{found}");
        assert_eq!(found["args"][1]["const"], text, "{found}");
    }
}

/// An expression with a flag that LogScale has not is its box, in a filter, in a
/// search of the whole event and in a function.
#[test]
fn an_unknown_flag_of_a_regular_expression_is_a_box() {
    for query in [
        "a=/x/z",
        "a!=/x/z",
        "/x/z",
        r#"regex("x", field=a, flags=z)"#,
    ] {
        let module = module(query);
        assert!(module.contains("\"box\":"), "{query}: {module}");
        assert!(!module.contains("\"pattern\""), "{query}: {module}");
        assert!(!module.contains("\"op\":\"regex\""), "{query}: {module}");
    }
    for query in ["a=/x/imdgF", r#"regex("x", field=a, flags=i)"#] {
        assert!(!module(query).contains("\"box\":"), "{query}");
    }
}

/// `like` takes a text: with a regular expression it is a box.
#[test]
fn like_with_a_regular_expression_is_a_box() {
    let module = module("a like /x/");
    assert!(module.contains("\"box\":\"regex\""), "{module}");
    assert!(!module.contains("\"op\":\"regex\""), "{module}");
}

/// `(?i)` at the start is the flag `i`, and a named group is searched as a plain one.
#[test]
fn an_inline_flag_and_a_named_group_are_read_away() {
    let inline = placeless("a=/(?i)x/");
    assert!(
        inline.is_some() && inline == placeless("a=/x/i"),
        "{inline:?}"
    );
    let module = module("a=/(?<n>x)(?<m>y)/");
    assert!(module.contains("\"(x)(y)\""), "{module}");
}

/// LogScale does not read `(?P<name>`: the expression is a box.
#[test]
fn a_group_named_as_python_names_one_is_a_box() {
    for query in [
        "a=/(?P<m>y)/",
        r#"regex("(?P<m>y)", field=a)"#,
        "/(?P<m>y)/",
    ] {
        let module = module(query);
        assert!(module.contains("\"box\":"), "{query}: {module}");
        assert!(!module.contains("\"op\":\"regex\""), "{query}: {module}");
    }
}

/// The row leaves out the module's own columns, so a box is told the event's time,
/// arrival and id beside it, and the event as it was sent where a column keeps it.
#[test]
fn a_box_is_told_the_rest_of_the_event() {
    for (query, told) in [
        ("b := [1]", &["$time", "$arrived", "$id"][..]),
        ("drop(@timestamp) | b := [1]", &["$arrived", "$id"]),
        ("count() | b := [1]", &[]),
        (
            r#"lowercase(a) | b := [1] | "x""#,
            &["$time", "$arrived", "$id", "$event"],
        ),
    ] {
        let found = the_box(query, "expression");
        let columns: Vec<&str> = found["args"]
            .as_array()
            .into_iter()
            .flatten()
            .skip(2)
            .filter_map(|arg| arg["field"].as_str())
            .collect();
        assert_eq!(columns, told, "{query}: {found}");
    }
}

/// The first box of that name in the module of a query.
fn the_box(query: &str, name: &str) -> Value {
    fn boxed<'a>(of: &'a Value, name: &str) -> Option<&'a Value> {
        match of {
            Value::Object(_) if of["box"] == name => Some(of),
            Value::Object(members) => members.values().find_map(|v| boxed(v, name)),
            Value::Array(all) => all.iter().find_map(|v| boxed(v, name)),
            _ => None,
        }
    }
    let made: Value = serde_json::from_str(&module(query)).unwrap_or_default();
    boxed(&made, name).cloned().unwrap_or_default()
}

/// A column that a later stage writes is not one of a file's.
#[test]
fn a_column_written_after_a_file_is_not_read_from_it() {
    let made = module(r#"match("m.csv", field=k, column=c) | x := 1 | groupBy([x, owner])"#);
    assert!(made.contains(r#""columns":["c","owner"]"#), "{made}");
}

/// A number column that is dropped, renamed or left out of the rows is read as a field
/// of an event again, which holds a text: as a key, 5 and "5" are one. So is a name
/// that only some branches make a number.
#[test]
fn a_name_that_holds_no_number_any_more_is_a_key_as_text() {
    for (query, name) in [
        ("n := 1 | drop(n) | groupBy(n)", "n"),
        ("n := 1 | rename(n, as=m) | groupBy(n)", "n"),
        ("n := 1 | select([a]) | groupBy(n)", "n"),
        (
            r#""$run0" := 1 | session(count()) | groupBy("$run0")"#,
            "$$run0",
        ),
        // One branch of two makes a number of it, the other a text.
        (
            r#"case { x=a | n := 1 ; * | n := "1.0" } | groupBy(n)"#,
            "n",
        ),
    ] {
        let made = module(query);
        let text = format!(r#""keys":[["{name}",{{"call":"cast""#);
        assert!(made.contains(&text), "{query}: {made}");
    }
}

/// A dropped `@timestamp` has no value. It is not read as a column of that name.
#[test]
fn a_dropped_timestamp_is_not_read_as_a_column() {
    let made = module("drop(@timestamp) | x := @timestamp | table([x])");
    assert!(!made.contains(r#""field":"@timestamp""#), "{made}");
}

/// The module of a query as text, which is lowered without giving up.
#[expect(
    clippy::unwrap_used,
    reason = "a test helper: a query that does not lower fails the test"
)]
fn module(query: &str) -> String {
    let lowered = lower(query, &Definitions::default()).unwrap();
    assert_eq!(lowered.gave_up, None, "{query}");
    lowered.module.write()
}

/// Whether each query has a box of that name, as the second of its pair says.
fn boxes(name: &str, queries: &[(&str, bool)]) {
    let boxed = format!("\"box\":\"{name}\"");
    for (query, expected) in queries {
        assert_eq!(module(query).contains(&boxed), *expected, "{query}");
    }
}

/// Whether each query's `split()` asks LogScale of the fields of an object, beside the ask
/// that each has of a longer array, as the second of its pair says.
fn each_asks_twice(queries: &[(&str, bool)]) {
    for (query, expected) in queries {
        let asks = module(query).matches("\"box\":\"split\"").count();
        let splits = query.matches("split(").count();
        assert_eq!(asks > splits, *expected, "{query}: {asks} boxes");
    }
}

/// The functions of an array that give one value are read where their pages say: an element
/// of `array:exists()` without `var` goes by the array's name, a parameter is an open value,
/// and a name with square brackets is no base name for `concatArray()`.
#[test]
fn a_function_of_an_array_is_read_where_its_page_says() {
    boxes(
        "array:exists",
        &[
            (
                r#"array:exists(array="a[]", condition=in(a, values=[3]))"#,
                false,
            ),
            (r#"array:exists(array="a[]", condition={a>2})"#, false),
            (
                r#"array:exists(array="a[]", condition={a>2}, var=?v)"#,
                true,
            ),
        ],
    );
    boxes(
        "concatArray",
        &[
            (r#"x := concatArray("a")"#, false),
            (r#"x := concatArray("a[]")"#, true),
            (r#"x := concatArray(a, separator=?s)"#, true),
            (r#"x := concatArray(a, from=2000000)"#, false),
        ],
    );
    boxes(
        "array:length",
        &[
            (r#"x := array:length("a[]")"#, false),
            (r#"x := array:length("a")"#, false),
            (r#"x := array:length("a[0]")"#, true),
        ],
    );
    boxes(
        "beta:param",
        &[
            ("x := beta:param(parameter=p)", false),
            ("x := beta:param(parameter=?p)", true),
        ],
    );
}

/// Where a stage would not be what the query says, it is a box: a turned `regex()`
/// that keeps every event, a column or a named group written over an element of an array
/// that is one column, an array given to `eval()`, and a value of `in()` without the square
/// brackets that its page asks for. A field of the array's own name is
/// another field.
#[test]
fn a_stage_that_would_be_wrong_is_a_box() {
    boxes(
        "!regex",
        &[
            (r#"!regex("a", strict=false)"#, true),
            (r#"!regex("a")"#, false),
        ],
    );
    boxes(
        "in",
        &[("in(x, values=abc)", true), ("in(x, values=[abc])", false)],
    );
    boxes(
        "regex",
        &[
            (
                r#"splitString(x, by=",", as=l) | regex("(?<l[0]>.)", field=y)"#,
                true,
            ),
            (
                r#"splitString(x, by=",", as=l) | regex("(?<l>.)", field=y)"#,
                false,
            ),
            (r#"regex("(?<l>.)", field=y)"#, false),
        ],
    );
    boxes(
        "concat",
        &[
            (
                r#"splitString(x, by=",", as=c) | concat([a, b], as="c[0]")"#,
                true,
            ),
            (
                r#"splitString(x, by=",", as=_concat) | concat([a, b])"#,
                false,
            ),
            ("concat([a, b])", false),
        ],
    );
    boxes("eval", &[("eval(x=[1,2])", true), ("eval(x=1)", false)]);
}

/// `regex()` that repeats makes an event of each match, which this crate does not write, so
/// it is a box; and the groups of an expression that is a box have a value of the vendor's
/// each, where an event would else keep the field it had.
#[test]
fn a_regular_expression_that_is_a_box_still_sets_its_groups() {
    boxes(
        "regex",
        &[
            (r#"regex("(?<n>.)", field=y, repeat=true)"#, true),
            (r#"regex("(?<n>.)", field=y, repeat=false)"#, false),
        ],
    );
    for query in [r"a=/(?<n>x)\k<n>/ | n=x", r"/(?<n>x)\k<n>/ | n=x"] {
        let group = the_box(query, "regex group");
        assert_eq!(group["on_failure"], "missing", "{query}: {}", module(query));
        let args = group["args"].as_array().cloned().unwrap_or_default();
        assert_eq!(args.last().unwrap()["const"], "n", "{query}: {group}");
    }
    // One that is negated says nothing of an event it keeps.
    boxes("regex group", &[(r"a!=/(?<n>x)\k<n>/ | n=x", false)]);
}

/// The groups of an expression that looks in every field come "from the original
/// `@rawstring`": where the query wrote over that field, their value is asked.
#[test]
fn the_groups_of_free_text_come_from_the_original_event() {
    for (query, open) in [
        ("/id=(?<n>.)/ | n=7", false),
        ("@rawstring := x | /id=(?<n>.)/ | n=7", true),
    ] {
        let made = module(query);
        assert_eq!(made.contains(r#""call":"capture""#), !open, "{made}");
        assert!(made.contains(r#""box":"a free-text group""#), "{made}");
    }
}

/// A `case` of filters and assignments keeps each event where it is, as a stage that
/// takes one event at a time does (syntax-conditional): one filter and one `map`, so the
/// order of a `sort()` before it holds. The first branch that takes an event sets its
/// fields.
#[test]
fn a_case_of_filters_and_assignments_is_one_filter_and_one_map() {
    for query in [
        "sort(n) | case { x=a | y := 1 ; x=b | z := 2 ; * }",
        r#"case { x=a | "y" := n ; in(x, values=[b, c]) | !in(x, values=[d]) | y := "k" }"#,
        "x=a | case { y=1 | z := 1 ; * | z := 2 }",
        r#"sort(n) | case { x=a | y := 1 | z := "k" ; * | y := 2 }"#,
        "sort(n) | x match { a => y := 1 | z := 2 ; * => y := 3 }",
        r#"sort(n) | case { x=a | y := n | z := m | w := "k" ; * | y := m }"#,
        "sort(n) | x match { a => y := 1 | z := m ; * => y := 3 }",
        r#"sort(n) | case { x=a | y := lower(n) | z := "k" | w := m ; * | y := upper(m) | z := n }"#,
        "sort(n) | x match { a => y := lower(n) | z := 2 ; * => y := 3 }",
    ] {
        let made = module(query);
        assert!(!made.contains(r#""union""#), "{query}: {made}");
        assert!(!made.contains("row_number"), "{query}: {made}");
    }
}

/// An assignment after another reads the event that the other one changed, so a copy of a
/// field that the branch has set, or a computed value after the first assignment, is not
/// read by one `map` over the event as it came. Branches that only assign are a chain of
/// `map`s, one for each assignment, over the plan read once.
#[test]
fn a_value_that_may_read_what_the_branch_set_has_a_map_of_its_own() {
    for query in [
        "case { x=a | y := n | z := y ; * }",
        r#"case { x=a | y := "k" | z := lower(y) ; * }"#,
        r#"case { x=a | y := "k" | y := n ; * }"#,
        r#"x match { a => y := "k" | y := n ; * => y := 1 }"#,
    ] {
        let made = module(query);
        assert!(!made.contains(r#""union""#), "{query}: {made}");
        assert!(made.contains(r#""$case""#), "{query}: {made}");
    }
}

/// A branch with another stage is read branch by branch, in a union.
#[test]
fn a_branch_with_another_stage_beside_its_assignments_is_read_alone() {
    let made = module(r#"case { x=a | y := "k" | z := y | drop([n]) ; * }"#);
    assert!(made.contains(r#""union""#), "{made}");
}

/// Where one branch takes `@timestamp` away, the others write it as a column: the
/// column of the name is read after the statement, for the rows of every branch.
#[test]
fn a_branch_that_drops_the_time_leaves_the_other_branches_theirs() {
    let made = module("case { x=a | drop([@timestamp]) ; * } | @timestamp > 0");
    assert!(
        made.contains(r#"["@timestamp",{"call":"coalesce""#),
        "{made}"
    );
    let none = module("case { x=a | drop([y]) ; * } | @timestamp > 0");
    assert!(!none.contains(r#"["@timestamp","#), "{none}");
}

/// A statement inside a branch numbers its rows beside those of the statement around
/// it, whose anti join reads its own numbers.
#[test]
fn a_case_in_a_branch_numbers_its_rows_in_a_column_of_its_own() {
    let made = module("case { x=b | case { t := 1 | x=b ; * } ; * | w := 1 }");
    assert!(made.contains(r#""$row0""#), "{made}");
    assert!(made.contains(r#""$row1""#), "{made}");
}

/// After the branches of `case`, a column is one thing: where one branch makes an
/// array of a name and another does not, the stage is a box, and a name is a number
/// only where every branch makes it one.
#[test]
fn what_the_branches_of_case_leave_is_what_each_of_them_leaves() {
    let split = r#"splitString(field=m, by=",", as=x)"#;
    boxes(
        "case",
        &[
            (&format!("case {{ k=y | {split} ; * }} | x=a"), true),
            (&format!("case {{ k=y | {split} ; * | {split} }}"), false),
        ],
    );
    boxes(
        "case",
        &[
            (r#"case { !regex("a", strict=false) | x := 1 ; * }"#, true),
            (r#"case { !regex("a") | x := 1 ; * }"#, false),
        ],
    );
    let one = module("case { k=y | x := 1 ; * } | x=1");
    assert!(one.contains("cql:number_equality"), "{one}");
    let both = module("case { k=y | x := 1 ; * | x := 2 } | x=1");
    assert!(!both.contains("cql:number_equality"), "{both}");
}

/// No page says what a stage that reads all the events does inside a branch of `case`
/// or `match`, which take one event at a time (syntax-conditional): such a statement is
/// a box. So is a guard that would name a group of a regular expression, which turns the
/// event, where the page says a guard tests one field and does not transform the event.
#[test]
fn a_branch_that_reads_all_events_or_a_guard_that_turns_the_event_is_a_box() {
    boxes(
        "case",
        &[
            ("case { count() ; * }", true),
            ("case { x=1 | count() ; * }", true),
            ("case { x=1 | sort(a) ; * }", true),
            ("case { x=1 | head(3) ; * }", true),
            ("case { x=1 | tail(3) ; * }", true),
            ("case { x=1 | table([a]) ; * }", true),
            ("case { x=1 | groupBy(a) ; * }", true),
            ("case { x=1 | y := 2 ; * }", false),
        ],
    );
    boxes(
        "match",
        &[
            ("x match { /(?<n>a)/ => y := 1 ; * => y := 2 }", true),
            (
                r#"x match { regex("(?<n>a)") => y := 1 ; * => y := 2 }"#,
                true,
            ),
            (r#"x match { regex("a") => y := 1 ; * => y := 2 }"#, false),
            ("x match { /a/ => y := 1 ; * => y := 2 }", false),
            ("x match { a => count() ; * => y := 2 }", true),
            ("x match { a => sort(y) ; * => y := 2 }", true),
        ],
    );
}

/// `sort(limit=0)`, `table(limit=0)` and `tail(0)` are boxes: the pages of `sort()` and
/// `table()` give no least limit, and `tail()` has "Minimum 1". `head(0)` gives no event.
#[test]
fn a_limit_below_the_least_one_is_a_box() {
    boxes(
        "sort",
        &[("sort(n, limit=0)", true), ("sort(n, limit=1)", false)],
    );
    boxes(
        "table",
        &[
            ("table([n], limit=0)", true),
            ("table([n], limit=1)", false),
        ],
    );
    boxes("tail", &[("tail(0)", true), ("tail(1)", false)]);
    boxes("head", &[("head(0)", false), ("head(1)", false)]);
}

/// A box writes the column of its field: `$time` as the query writes it is not the
/// engine's own `$time`. One that would write a part of an array, which is one
/// column, may give any rows.
#[test]
fn a_box_writes_the_columns_of_its_fields() {
    let own = module(r#"base64Encode(field=f, as="$time")"#);
    assert!(own.contains(r#""sets":["$$time"]"#), "{own}");
    let element =
        module(r#"splitString(field=m, by=",", as=a) | base64Encode(field=f, as="a[0]")"#);
    assert!(element.contains(r#""rows":"any""#), "{element}");
    let beside = module(r#"splitString(field=m, by=",", as=a) | base64Encode(field=f, as=b)"#);
    assert!(beside.contains(r#""rows":"each""#), "{beside}");
}

/// One element of an array that is one column cannot be taken out of it.
#[test]
fn drop_of_an_element_of_an_array_is_a_box() {
    let split = "splitString(field=m, by=\",\", as=p)";
    boxes(
        "drop",
        &[
            (&format!("{split} | drop([\"p[0]\"])"), true),
            (&format!("{split} | drop([x, \"p[0]\"])"), true),
            (&format!("{split} | drop([p])"), false),
            ("drop([\"p[0]\"])", false),
        ],
    );
}

/// An argument that changes nothing the query reads is said to be left out.
#[test]
fn a_prefix_that_nothing_reads_is_left_out() {
    let lowered = lower("kvParse(as=x) | count()", &Definitions::default()).unwrap();
    assert_eq!(lowered.gave_up, None);
    let lines: Vec<&str> = lowered.left_out.iter().map(|one| one.because).collect();
    assert_eq!(lines, ["no later stage reads a field that it writes"]);
}

/// Rows keep a column of what they were ordered by only where a later stage reads
/// their order.
#[test]
fn an_order_is_kept_where_it_is_read() {
    for (query, kept) in [
        ("sort(n)", false),
        ("sort(n) | select([a])", false),
        ("sort(n) | accumulate(count())", true),
        ("sort(n) | ACCUMULATE(count())", true),
        ("sort(@timestamp) | accumulate(count())", false),
        (
            "groupBy(a, function={count() | sort(_count) | head(1)})",
            true,
        ),
    ] {
        assert_eq!(module(query).contains("$order"), kept, "{query}");
    }
}

/// No page says where the row of the rest stands among those of `top()`, so a function that
/// reads the order of the rows is a box after it, until a stage gives an order again.
#[test]
fn the_row_of_the_rest_leaves_no_order() {
    boxes(
        "accumulate",
        &[
            ("top(a) | accumulate(count())", false),
            ("top(a, rest=others) | accumulate(count())", true),
            (
                "top(a, rest=others) | _count > 1 | accumulate(count())",
                true,
            ),
            (
                "top(a, rest=others) | sort(_count) | accumulate(count())",
                false,
            ),
            (
                "top(a, rest=others) | groupBy(a) | accumulate(count())",
                false,
            ),
        ],
    );
}

#[test]
fn append_aggregation_is_a_box_where_the_two_sides_cannot_be_one() {
    let union = "groupBy(u, function=array:union(v))";
    boxes(
        "appendAggregation",
        &[
            ("appendAggregation(count())", false),
            ("appendAggregation([count(as=a), sum(n)])", false),
            // No aggregate, so nothing to add.
            ("appendAggregation({ x := 1 })", true),
            // After a union, `@id` is no longer the event's own.
            ("appendAggregation(count()) | @id=*", true),
            ("appendAggregation(count()) | @ingesttimestamp=*", true),
            ("groupBy(@id) | appendAggregation(count()) | @id=*", false),
            // A column of the vendor's that only the added rows have.
            ("appendAggregation(sum(n, as=@x))", true),
            ("@x := 1 | appendAggregation(groupBy(@x))", false),
            // A list on one side and not on the other.
            ("appendAggregation(array:union(v))", true),
            (&format!("{union} | appendAggregation(count())"), false),
            (
                &format!("{union} | appendAggregation(count(as=\"_union[0]\"))"),
                true,
            ),
            // The field `_union` is none of the array's.
            (
                &format!("{union} | appendAggregation(count(as=_union))"),
                false,
            ),
        ],
    );
}

#[test]
fn append_aggregation_nests_to_the_depth_read_and_no_deeper() {
    let nested = |n| {
        let open = "appendAggregation({ ".repeat(n);
        format!("{open}count(){}", " })".repeat(n))
    };
    let chain = vec!["appendAggregation(count())"; 20].join(" | ");
    boxes(
        "appendAggregation",
        &[(&nested(16), false), (&nested(17), true), (&chain, false)],
    );
}

#[test]
fn group_by_keeps_the_events_of_head_only_where_every_parameter_is_read() {
    boxes(
        "groupBy",
        &[
            ("groupBy(u, function=head(limit=1))", false),
            ("groupBy(u, function=head(limit=1, other=2))", true),
            ("groupBy(u, function=head(limit=1), other=2)", true),
        ],
    );
}

/// `count()` written out is the default of `groupBy()`: one node, with no `on_empty`, which a
/// grouping with keys has no use for.
#[test]
fn group_by_with_count_written_out_is_the_node_of_its_default() {
    for query in [
        "groupBy(u)",
        "groupBy(u, function=count())",
        "groupBy(u, function=[count()])",
    ] {
        let written = module(query);
        assert!(written.contains(r#""node":"group""#), "{query}: {written}");
        assert!(!written.contains("on_empty"), "{query}: {written}");
    }
}

/// `groupBy()` with functions is one `group` node with an aggregate for each. It has no
/// `on_empty`, and past its limit of groups a group may count fewer events than it has.
#[test]
fn group_by_with_functions_is_one_node_with_an_aggregate_for_each() {
    for (query, columns) in [
        ("groupBy(u, function=max(n))", &["_max"][..]),
        ("groupBy(u, function=count(f))", &["_count"]),
        ("groupBy(u, function=avg(n))", &["_avg"]),
        (
            "groupBy(u, function=[count(), max(n)])",
            &["_count", "_max"],
        ),
        (
            "groupBy([u, v], function=[count(f, as=c), min(n, as=low)])",
            &["c", "low"],
        ),
    ] {
        let written = module(query);
        assert_eq!(
            written.matches(r#""node":"group""#).count(),
            1,
            "{query}: {written}"
        );
        assert!(
            written.contains(r#""past":"partial""#),
            "{query}: {written}"
        );
        assert!(!written.contains("on_empty"), "{query}: {written}");
        for column in columns {
            assert!(written.contains(column), "{query}: {column} in {written}");
        }
    }
}

/// `selectLast()` of one field, in `groupBy()` or in a list, is a `last` aggregate in the
/// order of the times that the events came with.
#[test]
fn select_last_in_a_list_is_a_last_aggregate_of_each_field_by_the_events_time() {
    for query in [
        "groupBy(u, function=selectLast(n))",
        "groupBy(u, function=[count(), selectLast([n])])",
        "[count(), selectLast(n)]",
        "stats([selectLast(n), selectLast(h)])",
        "selectLast(n)",
        "selectLast([n])",
        "selectLast([n, h])",
        "groupBy(u, function=selectLast([n, h]))",
        "groupBy(u, function=[count(), selectLast([n, h])])",
        "[count(), selectLast([n, h])]",
        "stats([selectLast([n, h]), selectLast(m)])",
    ] {
        let written = module(query);
        assert_eq!(
            written.matches(r#""node":"group""#).count(),
            1,
            "{query}: {written}"
        );
        assert!(
            written.contains(r#""agg":"last""#) && written.contains("$time"),
            "{query}: {written}"
        );
        // Only a grouping has a limit of groups.
        assert_eq!(
            written.contains(r#""past":"partial""#),
            query.starts_with("groupBy"),
            "{query}: {written}"
        );
    }
}

/// `collect()` of one field in `groupBy()` lists the field's texts under a scratch column,
/// which a `map` puts together into the field's column and another drops.
#[test]
fn collect_in_a_grouping_puts_the_listed_texts_together_behind_the_group() {
    for query in [
        "groupBy(u, function=collect(n))",
        "groupBy(u, function=[count(), collect([n])])",
        "groupBy(u, function=[collect(n, separator=\";\"), max(h)])",
    ] {
        let written = module(query);
        assert_eq!(
            written.matches(r#""node":"group""#).count(),
            1,
            "{query}: {written}"
        );
        for part in [
            r#""agg":"set""#,
            r#""empty":"missing""#,
            r#""call":"join""#,
            r#""drop":["#,
            r#""past":"partial""#,
        ] {
            assert!(written.contains(part), "{query}: {part}: {written}");
        }
    }
}

/// The same in a list without keys, beside a count or not, and as a stage.
#[test]
fn collect_in_a_list_puts_the_listed_texts_together_behind_the_group() {
    for query in [
        "collect(n)",
        "collect([n], separator=\";\")",
        "[collect(n)]",
        "stats([collect([n], separator=\";\"), max(h)])",
        "[count(), collect(n)]",
        "stats([collect(n), count(h, distinct=true, as=d), count()])",
    ] {
        let written = module(query);
        assert_eq!(
            written.matches(r#""node":"group""#).count(),
            1,
            "{query}: {written}"
        );
        for part in [r#""agg":"set""#, r#""call":"join""#, r#""drop":["#] {
            assert!(written.contains(part), "{query}: {part}: {written}");
        }
    }
}

#[test]
fn count_of_different_values_in_a_list_is_a_distinct_aggregate_of_the_texts() {
    for query in [
        "groupBy(u, function=count(n, distinct=true))",
        "groupBy(u, function=[count(), count(n, distinct=true, as=d)])",
        "[count(), count(n, distinct=true, as=d)]",
        "count(n, distinct=true)",
    ] {
        let written = module(query);
        assert!(
            written.contains(r#""agg":"distinct""#)
                && written.contains(r#""estimate":{"typical":2}"#),
            "{query}: {written}"
        );
    }
}

/// A count, a number or an array under the name of a key would take the key's place, so the
/// call is asked of the vendor. A text collected from the key's own field is the key.
#[test]
fn group_by_gives_no_column_the_name_of_a_key() {
    boxes(
        "groupBy",
        &[
            ("groupBy(_count)", true),
            ("groupBy([u, _count])", true),
            ("groupBy(u, function=count(as=u))", true),
            ("groupBy(u, function=sum(n, as=u))", true),
            ("groupBy(u, function=array:union(v, as=u))", true),
            ("groupBy(u, function=collect([u]))", false),
            ("groupBy([u, u])", false),
        ],
    );
}

#[test]
fn top_gives_no_row_for_the_rest_where_no_page_says_what_it_holds() {
    boxes(
        "top",
        &[
            ("top(u, limit=1, rest=others)", false),
            ("top(u, limit=1, rest=true)", true),
            ("top(u, sum=n, limit=1, rest=others)", true),
        ],
    );
}

#[test]
fn group_by_beside_an_aggregate_is_read_to_a_depth() {
    let beside = "groupBy(o, function=[count(), groupBy(f)])";
    let nested = |n| {
        let open = "appendAggregation({ ".repeat(n);
        format!("{open}{beside}{}", " })".repeat(n))
    };
    let chain = [beside; 9].join(" | ");
    boxes(
        "groupBy",
        &[
            (beside, false),
            (
                "groupBy(o, function=[count(as=a), max(n), groupBy(f)])",
                false,
            ),
            (&nested(7), false),
            (&nested(8), true),
            (&chain, false),
            ("groupBy(o, function=[count(), groupBy(f)], other=2)", true),
            // `stats()` can give several rows, which have no one place here.
            ("groupBy(o, function=[stats([count()]), groupBy(f)])", false),
            ("groupBy(o, function=[table([a]), groupBy(f)])", true),
            ("groupBy(o, function=[top(a), groupBy(f)])", true),
            ("groupBy(o, function=[head(1), groupBy(f)])", true),
            ("groupBy(o, function=[sort(a), groupBy(f)])", true),
            ("groupBy(o, function=[groupBy(a), groupBy(f)])", true),
        ],
    );
}

#[test]
fn after_sankey_the_rows_are_no_longer_events() {
    let after = |stage: &str| module(&format!("sankey(source=m, target=p) | {stage}"));
    // Neither the event's id nor its time is left to read.
    assert!(!after("x := @id").contains("\"$id\""));
    assert!(!after("x := @timestamp").contains("\"$time\""));
    boxes(
        "free text",
        &[("sankey(source=m, target=p) | \"foo\"", true)],
    );
    boxes(
        "appendAggregation",
        &[(
            "sankey(source=m, target=p) | appendAggregation(count()) | @id=*",
            false,
        )],
    );
}

/// Two queries of a `correlate()`, and what follows them in the call.
fn correlate(rest: &str) -> String {
    format!("correlate(A: {{a=1}}, B: {{b=1 | k <=> A.k}}, within=2s{rest})")
}

#[test]
fn jitter_tolerance_is_at_most_within_and_of_a_sequence_only() {
    let jitter = |of: &str| correlate(&format!(", sequence=true, jitterTolerance={of}"));
    boxes(
        "correlate",
        &[
            (&jitter("1s"), false),
            (&jitter("2s"), false),
            (&jitter("3s"), true),
            (&correlate(", jitterTolerance=1s"), true),
        ],
    );
}

#[test]
fn a_sequence_by_the_ingest_time_runs_on_the_arrival_clock() {
    let start_of_the_window = |field: &str| {
        let query = correlate(&format!(
            ", sequence=true, sequenceBy={field}, aggregation=[v: {{count()}} after: \"A\"]"
        ));
        let module = placeless(&query).map(|m| m.to_string()).unwrap_or_default();
        ["$time", "$arrived"].map(|clock| {
            let test = format!(r#"{{"field":"{clock}"}},"values":[{{"param":"from"}}]"#);
            module.contains(&test)
        })
    };
    assert_eq!(start_of_the_window("@ingesttimestamp"), [false, true]);
    assert_eq!(start_of_the_window("@timestamp"), [true, false]);
}

#[test]
fn correlate_takes_eight_aggregations_of_their_own_names() {
    let with = |names: &[&str]| {
        let all: Vec<String> = names.iter().map(|n| format!("{n}: {{count()}}")).collect();
        correlate(&format!(", aggregation=[{}]", all.join(", ")))
    };
    let names = ["a1", "a2", "a3", "a4", "a5", "a6", "a7", "a8", "a9"];
    boxes(
        "correlate",
        &[
            (&with(&names[..8]), false),
            (&with(&names), true),
            (&with(&["v", "v"]), true),
            (&with(&["A"]), true),
        ],
    );
    // The stages after it are as deep as those before it.
    let beside = "groupBy(o, function=[count(), groupBy(f)])";
    let after = format!("{} | {beside}", with(&names[..8]));
    boxes("groupBy", &[(&after, false)]);
    // An aggregation that no link or window narrows has no filter.
    let free = module("correlate(A: {a=1}, B: {b=1 | k <=> A.k}, aggregation=[v: {count()}])");
    assert!(!free.contains("\"all\":[]"), "{free}");
}

#[test]
fn an_aggregation_of_correlate_takes_only_what_gives_one_row() {
    let with = |aggregation: &str| correlate(&format!(", aggregation=[{aggregation}]"));
    boxes(
        "correlate",
        &[
            (&with("v: {[count(), max(n)]}"), false),
            (&with("v: {[top(n)]}"), true),
            // An offset from an open end has to leave time within `within`.
            (&with("v: {count()} after: \"A +1s\""), false),
            (&with("v: {count()} after: \"A +2s\""), true),
            (
                &with("v: {count()} after: \"A +2s\" before: \"B +2s\""),
                false,
            ),
        ],
    );
}

#[test]
fn a_bucket_that_two_parameters_size_or_a_named_zone_cuts_is_a_box() {
    boxes(
        "bucket",
        &[
            ("bucket(span=1h)", false),
            ("bucket(span=1h, buckets=5)", true),
            ("bucket(span=1h, minSpan=1s)", true),
            ("bucket(span=1h, timezone=\"Europe/Paris\")", true),
        ],
    );
    // Spans that no whole day holds start where no page says.
    let zoned = |span: &str| module(&format!("bucket(span={span}, timezone=\"+02:00\")"));
    assert!(zoned("7h").contains("cql:bucket_origin"));
    assert!(!zoned("6h").contains("cql:bucket_origin"));
}

#[test]
fn a_file_without_include_needs_all_its_columns_known() {
    let file = "match(\"m.csv\", field=k, column=c)";
    boxes(
        "match",
        &[
            (&format!("{file} | groupBy([k, owner])"), false),
            // Nothing closes the columns.
            (&format!("{file} | owner=x"), true),
            // A stage that is not read may read every column of a row.
            (&format!("{file} | head(bogus=1) | groupBy(k)"), true),
            // So may a form that no page gives a meaning, which reads the whole row.
            (&format!("{file} | b := [1] | groupBy(k)"), true),
        ],
    );
}

#[test]
fn a_number_is_one_with_a_bare_point_too() {
    let made = module("x = .5");
    assert!(made.contains("cql:number_equality"), "{made}");
}

#[test]
fn a_default_that_is_a_number_bounds_an_order() {
    let made = module("x > ?{p=5}");
    assert!(made.contains("cql:parameter_default"), "{made}");
    assert!(made.contains(r#""box":"a parameter's value""#), "{made}");
    // A default that is no number leaves the number open.
    let open = module("x > ?{p=a}");
    assert!(!open.contains("cql:parameter_default"), "{open}");
}

#[test]
fn a_free_search_after_the_event_is_gone_asks_nothing_of_it_where_it_asks_nothing() {
    let after = |search: &str| module(&format!("count() | {search}"));
    // An empty text is in every row.
    assert!(!after("\"\"").contains("\"box\":\"free text\""));
    // A parameter with a default is the default, or `*`.
    let either = after("?{p=a}");
    assert!(either.contains("cql:parameter_default"), "{either}");
    assert!(either.contains("\"box\":\"free text\""), "{either}");
}

/// Writing over the name of an array that is one column is a box for now: the stage that does
/// it is not proved (#5245). An element of it is never written, and a name beside it is.
#[test]
fn writing_over_an_element_of_an_array_that_is_one_column_is_a_box() {
    boxes(
        ":=",
        &[
            (r#"p := splitString(field=x, by=",") | p[0] := 1"#, true),
            (
                r#"p := splitString(field=x, by=",") | case { x=abc | p[0] := 1 ; * | p[0] := 2 } | p[0]=1"#,
                true,
            ),
            (r#"p := splitString(field=x, by=",") | p := 1"#, false),
            (r#"p := splitString(field=x, by=",") | q := 1"#, false),
            (r#"p := splitString(field=x, by=",") | p[0].x := 1"#, false),
        ],
    );
}

#[test]
fn a_function_of_fields_reads_names_and_nothing_else() {
    for (query, reads) in [
        ("y := lower(x)", true),
        ("y := lower(x + 1)", false),
        ("y := lower(?p)", false),
    ] {
        // A field is lowered, with the vendor's value for the texts Java cases otherwise; the
        // rest is the vendor's alone.
        let lowered = module(query);
        assert_eq!(lowered.contains("\"call\":\"lower\""), reads, "{query}");
        assert!(lowered.contains("\"box\":\"lower\""), "{query}");
    }
    boxes(
        "getField",
        &[
            ("y := getField(source=\"x\")", false),
            ("y := getField(source=x)", true),
        ],
    );
    boxes(
        "crypto:md5",
        &[
            ("y := crypto:md5([a, b])", false),
            ("y := crypto:md5([a, b + 1])", true),
            ("y := crypto:md5(field=[a, b])", false),
            // No parameter is given twice, a list is written in `[ ]` (review (a), R5), and
            // `as` once.
            ("y := crypto:md5(field=a, field=b)", true),
            ("y := crypto:md5(field=a, as=b, as=c)", true),
        ],
    );
    // A quoted item names a field, as any other does.
    let quoted = module("y := concat([\"a.b[0]\", c])");
    assert!(quoted.contains("\"field\":\"a.b[0]\""), "{quoted}");
    assert!(!quoted.contains("\"const\":\"a.b[0]\""), "{quoted}");
    // The default of a parameter is a field unless the vendor says `*`.
    for query in [
        "y := lower(?{p=x})",
        "y := concat([?{p=x}, c])",
        "y := crypto:sha1([?{p=x}])",
    ] {
        let either = module(query);
        assert!(
            either.contains("cql:parameter_default"),
            "{query}: {either}"
        );
        assert!(either.contains("\"field\":\"x\""), "{query}: {either}");
    }
}

#[test]
fn a_flag_is_true_or_false_as_written() {
    boxes(
        "coalesce",
        &[
            ("y := coalesce([a, b], ignoreEmpty=false)", false),
            ("y := coalesce([a, b], ignoreEmpty=FALSE)", true),
        ],
    );
}

#[test]
fn a_field_written_with_backticks_in_a_text_is_the_vendors() {
    // Backticks quote a name only in `array:`'s array (syntax-array); no page says what a
    // `field=` of "`a b`" reads (review (a) of #5727, R6), so each is the vendor's, whatever the
    // function and wherever the name stands.
    for (name, query) in [
        ("lower", r#"y := lower(field="`a b`")"#),
        ("lower", r#"y := lower("`a b`")"#),
        ("lower", r#"y := lower(?{p="`a b`"})"#),
        ("upper", r#"y := upper(field="`a b`")"#),
        ("concat", r#"y := concat(field=["`a b`"])"#),
        ("concat", r#"y := concat(["`a b`", c])"#),
        ("concat", r#"y := concat([c, ?{p="`a b`"}])"#),
        ("crypto:md5", r#"y := crypto:md5(field="`a b`")"#),
        ("crypto:sha1", r#"y := crypto:sha1(["`a b`", c])"#),
        ("in", r#"in(field="`a b`", values=[x])"#),
        ("cidr", r#"cidr(field="`a b`", subnet="10.0.0.0/8")"#),
    ] {
        boxes(name, &[(query, true)]);
        let lowered = module(query);
        assert!(!lowered.contains("\"field\":\"a b\""), "{query}: {lowered}");
        assert!(
            !lowered.contains("\"call\":\"lower\""),
            "{query}: {lowered}"
        );
        assert!(!lowered.contains("\"call\":\"hash\""), "{query}: {lowered}");
    }
    // The box of a filter keeps rows, and writes no column.
    for query in [
        r#"in(field="`a b`", values=[x])"#,
        r#"cidr(field="`a b`", subnet="10.0.0.0/8")"#,
    ] {
        let lowered = module(query);
        assert!(!lowered.contains("\"node\":\"map\""), "{query}: {lowered}");
    }
    // So it is of every stage that is given a name, and of `:=`.
    for (name, query) in [
        ("sort", r#"sort("`n`", order=asc, limit=1)"#),
        ("table", r#"table(["`n`"], limit=1)"#),
        ("drop", r#"drop(["`x`"])"#),
        ("select", r#"select(["`x`"])"#),
        ("rename", r#"rename(field="`x`", as=y)"#),
        ("default", r#"default(field="`x`", value="-")"#),
        ("splitString", r#"splitString(field="`m`", by=",", as=p)"#),
        ("groupBy", r#"groupBy("`x`")"#),
        (":=", r#""`x`" := "v""#),
    ] {
        boxes(name, &[(query, true)]);
    }
    // `as` is a field's name too.
    let named = module(r#"lower(x, as="`a b`")"#);
    assert!(!named.contains("\"call\":\"lower\""), "{named}");
    // One backtick alone is no pair, so it stays a name; so does a pair with something in it that
    // is not at both ends.
    for query in [r#"y := lower(field="`")"#, r#"y := lower(field="`a")"#] {
        let lowered = module(query);
        assert!(lowered.contains("\"call\":\"lower\""), "{query}: {lowered}");
        assert!(lowered.contains("\"field\":\"`"), "{query}: {lowered}");
    }
    // A pair with nothing in it is a pair, so it names no field either.
    let empty = module(r#"y := lower(field="``")"#);
    assert!(!empty.contains("\"call\":\"lower\""), "{empty}");
    // `getField()` is no exception (review (a) of #5727, A2): its page names fields as `"foo"` and
    // says nothing of backticks.
    boxes("getField", &[(r#"y := getField(source="`a b`")"#, true)]);
    boxes("getField", &[(r#"y := getField(source="`a")"#, false)]);
    let read = module(r#"y := getField(source="`a")"#);
    assert!(read.contains("\"field\":\"`a\""), "{read}");
}

#[test]
fn a_box_of_a_call_is_told_the_event_beside_its_arguments() {
    // The vendor may answer two events apart that differ only in the field a call reads by
    // the value of another (`getField(foo)`, `lower(field=x, locale="tr")`), so a box of a
    // call is told the row, the call's text and the rest of the event first (review (a) of
    // #5727, R1).
    for (query, call) in [
        ("y := getField(foo)", "getField(foo)"),
        (
            r#"y := lower(field=x, locale="tr")"#,
            r#"lower(field=x, locale="tr")"#,
        ),
        (
            r#"cidr(field=x, file="n.csv")"#,
            r#"cidr(field=x, file="n.csv")"#,
        ),
        (
            "y := crypto:md5(field=a, field=b)",
            "crypto:md5(field=a, field=b)",
        ),
        (r#"y := concat([a, "/", b])"#, r#"concat([a, "/", b])"#),
        (r#"y := lower(field="`a b`")"#, r#"lower(field="`a b`")"#),
    ] {
        let lowered = module(query);
        assert_eq!(
            common::blind_boxes(&lowered),
            Vec::<String>::new(),
            "{query}"
        );
        assert!(lowered.contains("\"row\":true"), "{query}: {lowered}");
        let text = serde_json::to_string(call).unwrap();
        assert!(
            lowered.contains(&format!("\"const\":{text}")),
            "{query}: {lowered}"
        );
        assert!(
            lowered.contains("\"field\":\"$time\""),
            "{query}: {lowered}"
        );
    }
}

#[test]
fn a_quoted_item_of_concat_is_a_field_only_where_it_is_a_path() {
    // functions-concat: the function "is not capable of combining arbitrary strings"; of
    // `concat([dirname,"/",filename])` the page says "This will raise an error", yet its worked
    // examples quote fields as `"in.others[1].d"`. A quoted item is a field where it is a path of
    // syntax-array's grammar: identifiers (a letter, `_`, `@` or `#` first, then letters, digits
    // and `_`) joined by `.` and `[n]` (review (a) of #5727, R3, A1).
    for item in [
        "/",
        "",
        "[",
        "`",
        "{",
        "é",
        ".",
        "http://",
        " at ",
        "a/b",
        "user name",
        "a[]",
        "1a",
        "a.",
        "a-b",
        "a[0]b",
        "-a",
        "a[x]",
        ".a",
        "a..b",
        "a[0",
        "a]",
        "[0]",
        "a b",
        "a.1",
        "0",
    ] {
        let query = format!("y := concat([\"{item}\", a])");
        let lowered = module(&query);
        assert!(
            !lowered.contains("\"call\":\"concat\""),
            "{query}: {lowered}"
        );
        assert!(lowered.contains("\"box\":\"concat\""), "{query}: {lowered}");
    }
    for item in [
        "in.a",
        "x.key.others[0]",
        "in.others[1].d",
        "@e[12]",
        "_x",
        "#t",
        "a_1",
        "A",
        "Z9",
        "z",
        "a[0][1]",
        "@",
        "a.b.c",
        "a.b[0].c[1]",
    ] {
        let query = format!("y := concat([\"{item}\", a])");
        let lowered = module(&query);
        assert!(
            lowered.contains("\"call\":\"concat\""),
            "{query}: {lowered}"
        );
        assert!(
            lowered.contains(&format!("\"field\":\"{item}\"")),
            "{query}: {lowered}"
        );
        assert!(
            !lowered.contains("\"box\":\"concat\""),
            "{query}: {lowered}"
        );
    }
    // One item that is no path is enough, wherever it stands and however it is given.
    for query in [
        r#"y := concat([a, b, "."])"#,
        r#"y := concat(field=[a], field="/")"#,
        r#"y := concat(["/", "-"])"#,
        r#"y := concat([a, "/", b], as=y)"#,
    ] {
        let lowered = module(query);
        assert!(
            !lowered.contains("\"call\":\"concat\""),
            "{query}: {lowered}"
        );
    }
}

#[test]
fn a_digest_of_one_field_is_the_vendors_where_it_is_missing() {
    // The pages give the empty text for a missing field only "when providing more than one
    // field" (review (a) of #5727, R4): a test of the field comes first for one, none for more.
    for (query, tests_one) in [
        ("y := crypto:md5(a)", true),
        ("y := crypto:sha1([a])", true),
        ("y := crypto:sha256(field=[a])", true),
        ("y := crypto:md5([a, b])", false),
        ("y := crypto:sha1([a, b, c])", false),
    ] {
        let lowered = module(query);
        assert_eq!(
            lowered.contains("\"present\""),
            tests_one,
            "{query}: {lowered}"
        );
        assert_eq!(
            lowered.contains("\"box\":\"crypto:"),
            tests_one,
            "{query}: {lowered}"
        );
        assert!(lowered.contains("\"call\":\"hash\""), "{query}: {lowered}");
    }
}

#[expect(
    clippy::unwrap_used,
    reason = "a test that cannot read its module fails"
)]
/// The characters that a module of `lower` or `upper` of a field tests, each as a text of its
/// own.
fn tested_for_java(query: &str) -> std::collections::BTreeSet<char> {
    fn walk(of: &Value, out: &mut std::collections::BTreeSet<char>) {
        match of {
            Value::Object(members) => {
                if members.get("op") == Some(&json!("contains")) {
                    for value in members["values"].as_array().unwrap() {
                        let text = value["const"].as_str().unwrap();
                        let mut letters = text.chars();
                        let one = letters.next().unwrap();
                        assert!(letters.next().is_none(), "{text}");
                        out.insert(one);
                    }
                }
                members.values().for_each(|part| walk(part, out));
            }
            Value::Array(parts) => parts.iter().for_each(|part| walk(part, out)),
            _ => {}
        }
    }
    let mut out = std::collections::BTreeSet::new();
    walk(&serde_json::from_str(&module(query)).unwrap(), &mut out);
    out
}

#[expect(
    clippy::unwrap_used,
    reason = "a test that cannot read its spans fails"
)]
/// Every character of these code point spans, each end included.
fn spans(of: &[(u32, u32)]) -> std::collections::BTreeSet<char> {
    of.iter()
        .flat_map(|(from, to)| (*from..=*to).map(|n| char::from_u32(n).unwrap()))
        .collect()
}

#[test]
fn a_text_that_java_cases_otherwise_is_asked_of_the_platform_character_by_character() {
    // Measured on OpenJDK 21 (review (a) of #5727, R2): `String.toUpperCase` and `toLowerCase`
    // differ from Unicode's simple mapping at these, and at the characters given a case after
    // Unicode 13.0, the version of Java 17.
    let newer = [
        (0x19b, 0x19b),
        (0x264, 0x264),
        (0x2c2f, 0x2c2f),
        (0x2c5f, 0x2c5f),
        (0x1c89, 0x1c8a),
        (0xa7c0, 0xa7c1),
        (0xa7cb, 0xa7dc),
        (0x10570, 0x105bc),
        (0x10d50, 0x10d85),
        (0x16ea0, 0x16ed3),
    ];
    let upper = [
        (0xdf, 0xdf),
        (0x149, 0x149),
        (0x1f0, 0x1f0),
        (0x390, 0x390),
        (0x3b0, 0x3b0),
        (0x587, 0x587),
        (0x1e96, 0x1e9a),
        (0x1f50, 0x1f56),
        (0x1f80, 0x1ffc),
        (0xfb00, 0xfb17),
    ];
    let lower = [(0x130, 0x130), (0x3a3, 0x3a3)];
    let mut upper_set = spans(&newer);
    upper_set.extend(spans(&upper));
    let mut lower_set = spans(&newer);
    lower_set.extend(spans(&lower));
    assert_eq!(tested_for_java("y := upper(x)"), upper_set);
    assert_eq!(tested_for_java("y := lower(x)"), lower_set);
    // `ß` is upper-case only; `Σ` and `İ` lower-case only; `ƛ` both.
    for c in ['\u{df}', '\u{ff}', '\u{1f7f}', '\u{1ffd}'] {
        assert_eq!(upper_set.contains(&c), c == '\u{df}', "{c}");
        assert!(!lower_set.contains(&c), "{c}");
    }
    assert!(lower_set.contains(&'\u{3a3}') && !upper_set.contains(&'\u{3a3}'));
    assert!(lower_set.contains(&'\u{130}') && !upper_set.contains(&'\u{130}'));
    assert!(lower_set.contains(&'\u{19b}') && upper_set.contains(&'\u{19b}'));
}

#[test]
fn a_text_function_gives_a_value_of_no_known_type() {
    // What a call gives is a number only where its function's name says so (`call_kind` of the
    // meaning): a text that a function makes is a value like a field's, so `==` reads it as it
    // reads a field, and the vendor's way to compare is left open. A text the query writes is
    // not (review (b) of #5727, B1 to B3).
    for call in [
        "lower(x)",
        "upper(x)",
        "lower(?{p=x})",
        "concat([a, b])",
        "concat([?{p=a}, b])",
        "crypto:md5([a, b])",
        "crypto:sha1(a)",
        "crypto:sha256(?{p=a})",
        r#"getField("n")"#,
        r#"if(a > 1, then="x", else="y")"#,
        "if(a > 1, then=1, else=2)",
        "coalesce([a, b])",
    ] {
        let query = format!("test({call} == z)");
        assert!(
            module(&query).contains("cql:expression_equality"),
            "{query}"
        );
    }
    // Where the query writes a text, or the function gives a number, there is nothing open.
    for query in [
        r#"test("a" == z)"#,
        "test(length(x) == z)",
        r#"test(lower(x) == "a")"#,
        "test(lower(x) == 1)",
    ] {
        assert!(
            !module(query).contains("cql:expression_equality"),
            "{query}"
        );
    }
    // `y` is no number column where its function gives no number, whatever it was given.
    for query in [
        r#"y := if(a > 1, then=1, else="x") | y = 1"#,
        "y := if(a > 1, then=1, else=2) | y = 1",
        r#"y := if(a > 1, then="x", else="y") | y = 1"#,
        r#"y := getField("n") | y = 1"#,
        "y := lower(x) | y = 1",
        "y := concat([a, b]) | y = 1",
        "y := crypto:md5(a) | y = 1",
    ] {
        assert!(module(query).contains("cql:number_equality"), "{query}");
    }
    // Where `x` is missing `y` keeps what the event had, which may be a text, so only a column
    // that held a number before holds one after (`:=` keeps a value where there is no new one).
    assert!(module("y := length(x) | y = 1").contains("cql:number_equality"));
    assert!(!module("y := 1 | y := length(x) | y = 1").contains("cql:number_equality"));
    // The vendor is asked of a text that `math:abs()` or `time:hour()` is given, and no page
    // says that it answers with a number.
    for call in ["now()", "length(x)"] {
        let query = format!("y := 1 | y := {call} | y = 1");
        assert!(!module(&query).contains("cql:number_equality"), "{query}");
    }
    for call in ["math:abs(x)", "round(x)", "time:hour(x)", "length(?{p=x})"] {
        let query = format!("y := 1 | y := {call} | y = 1");
        assert!(module(&query).contains("cql:number_equality"), "{query}");
    }
}

#[test]
fn the_box_of_a_value_is_unsupported_where_this_crate_does_not_lower_the_call() {
    // `Why::Unsupported` is what `explain` shows of it (review (b) of #5727, B4).
    for query in [
        r#"y := lower(field=x, locale="tr")"#,
        "y := lower(x + 1)",
        "y := getField(foo)",
        "y := upper(?p)",
        r#"y := concat([a, "/"])"#,
        "y := crypto:md5(a + 1)",
        "y := crypto:sha1(field=a, field=b)",
    ] {
        let lowered = module(query);
        assert!(
            lowered.contains("\"why\":\"unsupported\""),
            "{query}: {lowered}"
        );
        assert!(
            !lowered.contains("\"why\":\"closed\""),
            "{query}: {lowered}"
        );
        assert!(
            !lowered.contains("\"why\":\"dynamic\""),
            "{query}: {lowered}"
        );
        assert!(
            !lowered.contains("\"why\":\"unresolved\""),
            "{query}: {lowered}"
        );
    }
}

#[test]
fn a_parameter_given_twice_is_the_vendors_in_every_function_of_texts() {
    // No page lets a parameter repeat (review (a) of #5727, R5); a list is written `[ ]`.
    for (name, query) in [
        ("lower", "y := lower(field=a, field=b)"),
        ("upper", "y := upper(field=a, field=b)"),
        ("concat", "y := concat(field=a, field=b)"),
        ("crypto:md5", "y := crypto:md5(field=a, field=b)"),
        ("crypto:sha1", "y := crypto:sha1(field=a, field=b)"),
        ("crypto:sha256", "y := crypto:sha256(field=a, field=b)"),
        ("coalesce", "y := coalesce(expressions=a, expressions=b)"),
        ("getField", r#"y := getField(source="a", source="b")"#),
        ("if", r#"y := if(a, then=1, then=2, else=3)"#),
        ("lower", "y := lower(field=a, as=y, as=z)"),
    ] {
        let lowered = module(query);
        assert!(
            lowered.contains(&format!("\"box\":\"{name}\"")),
            "{query}: {lowered}"
        );
        for lowered_call in ["lower", "hash", "concat"] {
            assert!(
                !lowered.contains(&format!("\"call\":\"{lowered_call}\"")),
                "{query}: {lowered}"
            );
        }
    }
}

#[test]
fn a_parameter_given_twice_is_the_vendors_in_every_stage() {
    for (name, query, boxed) in [
        ("drop", "drop(fields=a, fields=b)", true),
        ("drop", "drop([a, b])", false),
        ("select", "select(fields=a, fields=b)", true),
        ("sort", "sort(field=a, field=b)", true),
        ("groupBy", "groupBy(field=a, field=b)", true),
        ("eval", "eval(a=1, a=2)", false),
    ] {
        boxes(name, &[(query, boxed)]);
    }
}

#[test]
fn a_function_of_the_characters_of_a_text_reads_an_expression() {
    // A text in quotes is that text, and a name without them is the field.
    for (call, text) in [
        (r#"text:trim(" b ")"#, true),
        ("text:trim(b)", false),
        (r#"text:length("b")"#, true),
        ("text:length(b)", false),
        (r#"text:substring("b", begin=0)"#, true),
        ("text:substring(b, begin=0)", false),
    ] {
        let lowered = module(&format!("test({call} == z)"));
        assert_eq!(
            lowered.contains(r#""field":"b""#),
            !text,
            "{call}: {lowered}"
        );
    }
    // The places are whole numbers in order, and the side is one of the page's three words.
    for (call, own) in [
        ("text:substring(b, begin=1, end=3)", r#""call":"substring""#),
        ("text:trim(b, mode=start)", r#""call":"trim""#),
    ] {
        assert!(module(&format!("y := {call}")).contains(own), "{call}");
    }
    for call in [
        "text:substring(b, begin=3, end=1)",
        "text:substring(b, begin=1.5)",
        "text:substring(b, begin=x)",
        "text:trim(b, mode=left)",
    ] {
        let lowered = module(&format!("y := {call}"));
        assert!(
            !lowered.contains(r#""call":"substring""#) && !lowered.contains(r#""call":"trim""#),
            "{call}: {lowered}"
        );
        assert!(lowered.contains("\"box\":"), "{call}: {lowered}");
    }
}

#[test]
fn a_part_of_a_split_text_is_the_vendors_where_an_end_is_empty_or_the_pattern_is_more_than_a_text()
{
    // Whether `/a/b` has three parts or two is on no page.
    for (call, own) in [
        (r#"splitString(x, by="/", index=0)"#, true),
        (r#"splitString(x, by="\\|", index=-1)"#, true),
        (r#"splitString(x, by="a.b", index=0)"#, false),
        (r#"splitString(x, by="", index=0)"#, false),
        (r#"splitString(x, by="/", index=1.5)"#, false),
    ] {
        let lowered = module(&format!("y := {call}"));
        assert_eq!(
            lowered.contains(r#""call":"split""#),
            own,
            "{call}: {lowered}"
        );
        assert!(lowered.contains("\"box\":"), "{call}: {lowered}");
    }
}

#[test]
fn a_function_of_two_numbers_asks_the_vendor_where_the_numbers_give_none() {
    for call in [
        "math:mod(a, divisor=b)",
        "math:mod(a, divisor=3)",
        "math:pow(a, exponent=-0.5)",
        "math:arctan2(x=a, y=b)",
    ] {
        let lowered = module(&format!("y := {call}"));
        assert!(lowered.contains(r#""call":"#), "{call}: {lowered}");
        assert!(lowered.contains(r#""box":"math:"#), "{call}: {lowered}");
    }
    // Without one of the two, or with a number where the page has a field, no number is known.
    for call in [
        "math:mod(a)",
        "math:pow(exponent=2)",
        "math:arctan2(x=a)",
        "math:mod(a, divisor=lower(b))",
    ] {
        let lowered = module(&format!("y := {call}"));
        assert!(!lowered.contains(r#""cast""#), "{call}: {lowered}");
        assert!(lowered.contains(r#""box":"math:"#), "{call}: {lowered}");
    }
}

#[test]
fn a_duration_is_the_milliseconds_it_writes_or_the_vendors() {
    for (written, millis) in [
        ("1m", Some("60000")),
        ("2 h", Some("7200000")),
        ("5ms", Some("5")),
        ("3quarters", Some("23328000000")),
        // No unit, two spaces, a unit of the calendar, and more than 64 bits hold.
        ("5", None),
        ("2  h", None),
        ("1d@d", None),
        ("300000000000years", None),
        ("99999999999999999999ms", None),
    ] {
        let lowered = module(&format!("y := duration(\"{written}\")"));
        let own = millis.is_some_and(|n| lowered.contains(&format!(r#""const":{n}"#)));
        assert_eq!(own, millis.is_some(), "{written}: {lowered}");
        assert_eq!(
            lowered.contains(r#""box":"duration""#),
            !own,
            "{written}: {lowered}"
        );
    }
}

#[test]
fn a_replacement_by_a_group_is_the_vendors_where_a_match_may_lack_the_group() {
    for (call, own) in [
        (
            r#"replace("(\\w+)@(?<host>.*)", with="$2 $1", field=x)"#,
            true,
        ),
        (r#"replace("[(|](a)\\(", with="$1", field=x)"#, true),
        (r#"replace("(?i)(?:(a)b)+", with="$0$1", field=x)"#, true),
        // A group that is left out, that there is not, or that is one of ten or more.
        (r#"replace("(a)|(b)", with="$1", field=x)"#, false),
        (r#"replace("(a)?b", with="$1", field=x)"#, false),
        (r#"replace("(a)b", with="$2", field=x)"#, false),
        (r#"replace("[(](a)", with="$2", field=x)"#, false),
        (r#"replace("(a)(?!(b))", with="$1", field=x)"#, false),
        (r#"replace("(a)b", with="$11", field=x)"#, false),
        (r#"replace("(?<n>a)b", with="${n}", field=x)"#, false),
        (r#"replace("(a)|(b)", with="-", field=x)"#, true),
        (r#"replace("a", with="b", replacement="c", field=x)"#, false),
        (r#"replace("a", with="b", flags=g, field=x)"#, false),
    ] {
        let lowered = module(&format!("y := {call}"));
        assert_eq!(
            lowered.contains(r#""call":"replace""#),
            own,
            "{call}: {lowered}"
        );
        assert_eq!(
            lowered.contains(r#""box":"replace""#),
            !own,
            "{call}: {lowered}"
        );
    }
}

#[test]
fn the_box_of_a_call_that_is_asked_before_its_arms_has_the_type_the_meaning_gives() {
    // A parameter given twice and a field in backticks make the call the vendor's before any
    // arm reads it, and what the vendor gives is of the type of its function's name: a number
    // where `call_kind` says so, else of no known type (review (b), round 2, F1 and F2).
    for (call, number) in [
        ("lower(field=a, field=b)", false),
        ("upper(field=a, field=b)", false),
        (r#"lower("`a`")"#, false),
        ("concat(field=a, field=b)", false),
        ("crypto:md5(field=a, field=b)", false),
        (r#"getField(source="a", source="b")"#, false),
        ("if(a, then=1, then=2, else=3)", false),
        ("coalesce(expressions=a, expressions=b)", false),
        ("text:trim(field=a, field=b)", false),
        ("urlDecode(field=a, field=b)", false),
        ("shannonEntropy(field=a, field=b)", true),
        ("parseInt(field=a, field=b)", true),
        (r#"parseInt(field="`a`")"#, true),
        ("round(field=a, field=b)", true),
        ("math:abs(field=a, field=b)", true),
        ("length(field=a, field=b)", true),
        ("text:length(string=a, string=b)", true),
        ("array:length(array=a, array=b)", true),
        ("time:hour(field=a, field=b)", true),
        ("parseTimestamp(field=a, field=b)", true),
    ] {
        let query = format!("test({call} == z)");
        let lowered = module(&query);
        assert_eq!(
            lowered.contains("cql:expression_equality"),
            !number,
            "{query}: {lowered}"
        );
        assert!(lowered.contains("\"box\":"), "{query}: {lowered}");
    }
}

#[test]
fn a_parameter_that_is_no_field_may_hold_backticks() {
    // Backticks make a name no field's only where the parameter names a field (review (a) of
    // #5727, R6); a format, a pattern or a replacement is a text (review (b), round 2, F3).
    for (query, name) in [
        (r#"y := format("`%s`", field=a)"#, "format"),
        (r#"y := replace(regex="`", with="`x`", field=a)"#, "replace"),
        (r#"regex("`a`", field=b)"#, "regex"),
        (r#"in(field=a, values=["`b`"])"#, "in"),
        (r#"wildcard(pattern="`a`*", field=b)"#, "wildcard"),
    ] {
        let lowered = module(query);
        assert!(
            !lowered.contains(&format!("\"box\":\"{name}\"")),
            "{query}: {lowered}"
        );
    }
}

#[test]
fn a_parameter_given_twice_is_seen_wherever_the_second_stands() {
    // Not only right after the first (review (b), round 2, F4).
    for (name, query) in [
        ("if", "y := if(a, then=1, else=2, then=3)"),
        ("if", "y := if(a, then=1, else=2, condition=b)"),
        ("lower", "y := lower(field=a, as=y, field=b)"),
        ("crypto:md5", "y := crypto:md5(field=a, as=y, field=b)"),
        (
            "coalesce",
            "y := coalesce(expressions=a, ignoreEmpty=true, expressions=b)",
        ),
        ("concat", "y := concat(field=a, as=y, field=b)"),
        ("getField", r#"y := getField(source="a", as=y, source="b")"#),
    ] {
        let lowered = module(query);
        assert!(
            lowered.contains(&format!("\"box\":\"{name}\"")),
            "{query}: {lowered}"
        );
        // A box of a value, in the map of its column, not a stage of the plan.
        assert!(!lowered.contains("\"node\":\"box\""), "{query}: {lowered}");
    }
}

#[test]
fn the_default_of_a_parameter_in_backticks_names_no_field_of_any_function() {
    // `field_in` proves it of the functions of this part; the others ask `in_backticks`
    // (review (b), round 2, F5). A function that is not lowered gives the box of a value in
    // the map of its column, not a stage of the plan, and so it does where the call is asked
    // before its arms.
    for (name, query) in [
        ("shannonEntropy", r#"y := shannonEntropy(?{p="`a b`"})"#),
        ("parseInt", r#"y := parseInt(?{p="`a b`"}, radix=10)"#),
    ] {
        let lowered = module(query);
        assert!(
            lowered.contains(&format!("\"box\":\"{name}\"")),
            "{query}: {lowered}"
        );
        assert!(!lowered.contains("\"node\":\"box\""), "{query}: {lowered}");
    }
}

#[test]
fn parse_int_is_a_box_only_where_its_page_says_nothing() {
    // `0X`, a prefix before digits of another base and a `radix` that the query does not
    // write are the vendor's; a base from 2 to 36 is read, with the prefixes in a box.
    for query in [
        "y := parseInt(a)",
        "y := parseInt(a, radix=2)",
        "y := parseInt(a, radix=36)",
    ] {
        let lowered = module(query);
        assert!(lowered.contains("\"index_of\""), "{query}: {lowered}");
        assert!(
            lowered.contains("\"box\":\"parseInt\""),
            "{query}: {lowered}"
        );
    }
    for query in [
        "y := parseInt(a, radix=37)",
        "y := parseInt(a, radix=?r)",
        "y := parseInt(a, endian=middle)",
        "y := parseInt(a, radix=10, endian=little)",
    ] {
        let lowered = module(query);
        assert!(
            lowered.contains("\"box\":\"parseInt\""),
            "{query}: {lowered}"
        );
        assert!(!lowered.contains("\"index_of\""), "{query}: {lowered}");
    }
}

/// `groupBy()` of named fields with its default function is one node, which keeps 20,000
/// groups unless the query says how many, and past them may count fewer events than a
/// group has.
#[test]
fn a_grouping_that_counts_keeps_so_many_groups_and_counts_in_part_past_them() {
    for (query, limit) in [
        (
            "groupBy(a)",
            r#""max_groups":{"value":20000,"from":"default"}"#,
        ),
        ("groupBy([a, b], limit=7)", r#""max_groups":7,"#),
        ("groupBy(a, limit=max)", r#""max_groups":1000000,"#),
    ] {
        let made = module(query);
        assert!(made.contains(limit), "{query}: {made}");
        assert!(made.contains(r#""past":"partial""#), "{query}: {made}");
        assert!(made.contains(r#""missing_key":"same""#), "{query}: {made}");
    }
}

/// Of `%d`, `%i`, `%x` and `%X` the page says what `,`, `0` with a width, a width of
/// zeros and the length `h` write. What it does not say is the vendor's: blanks, a
/// `0` without a width, `,` in hexadecimal and the length `l`. So is a number that
/// is none or that the length does not hold, which is asked for where an event has it.
#[test]
fn a_whole_number_of_format_is_written_as_its_page_says() {
    for of in ["%,05d", "%hd", "%hx", "%08hX", "%,i", "%05d"] {
        let lowered = module(&format!("y := format(\"{of}\", field=a)"));
        assert!(lowered.contains("\"format_number\""), "{of}: {lowered}");
        // The box is the value of an event whose number is not one of these.
        assert!(lowered.contains("\"box\":\"format\""), "{of}: {lowered}");
    }
    for of in ["%0d", "%5d", "%,x", "%lx", "%x %lx", "%+d"] {
        let lowered = module(&format!("y := format(\"{of}\", field=[a, a])"));
        assert!(lowered.contains("\"box\":\"format\""), "{of}: {lowered}");
        assert!(!lowered.contains("\"format_number\""), "{of}: {lowered}");
    }
}

/// A format that is a saved search's parameter is its default, or `*`; where the vendor
/// says `*` for a parameter that has a default, the text is `*`.
#[test]
fn a_format_may_be_the_parameter_of_a_saved_search() {
    let lowered = module(r#"y := format(?{p="<%s>"}, field=a)"#);
    assert!(lowered.contains("cql:parameter_default"), "{lowered}");
    assert!(!lowered.contains("\"box\":\"format\""), "{lowered}");
    let lowered = module("y := format(?p, field=a)");
    assert!(lowered.contains("\"const\":\"*\""), "{lowered}");
    assert!(!lowered.contains("\"box\":\"format\""), "{lowered}");
}

/// A `%s` that the page of `format()` gives no meaning is the vendor's: `,` groups
/// the digits of a number, and the page lists the length `h` for a whole number only,
/// and no length `l`. A field that no `%` reads changes nothing in the text.
#[test]
fn a_specifier_that_the_page_gives_no_meaning_is_the_vendors_call() {
    let boxed = |query: &str| {
        let module = lower(query, &Definitions::default())
            .unwrap()
            .module
            .write();
        module.contains(r#""box":"format""#)
    };
    for of in ["%,s", "%,.4s", "%hs", "%ls", "%lx"] {
        assert!(boxed(&format!("y := format(\"{of}\", field=a)")), "{of}");
    }
    assert!(!boxed(r#"y := format("%.4s", field=a)"#));
    assert!(!boxed(r#"y := format("%s", field=[a, b])"#));
}

#[test]
fn parse_timestamp_of_an_iso_time_is_computed_and_asks_about_the_rest() {
    // functions-parsetimestamp: the default format. A text with a `T` that does not read as a time,
    // and a time before 1677 or after 2262, are the vendor's.
    let lowered = module("parseTimestamp(field=t, as=y)");
    assert!(lowered.contains(r#""to":"time""#), "{lowered}");
    assert!(lowered.contains(r#""box":"parseTimestamp""#), "{lowered}");
    // Beside its value it writes `@timezone` and an error field, which only the vendor does.
    for query in [
        "parseTimestamp(field=t, as=y, addErrors=true)",
        "parseTimestamp(field=t, as=y, timezoneAs=z)",
        "parseTimestamp(field=t, as=y, timezoneField=z)",
        "parseTimestamp(field=t, as=y) | z := @timezone",
        "parseTimestamp(field=t, as=y) | z := @error",
        "parseTimestamp(field=t, as=y) | z := time:hour(field=y, timezone=UTC)",
    ] {
        let lowered = module(query);
        // The computed form looks for a small `z` at the end of the text.
        assert!(!lowered.contains(r#""op":"suffix""#), "{query}: {lowered}");
        assert!(
            lowered.contains(r#""box":"parseTimestamp""#),
            "{query}: {lowered}"
        );
    }
}

#[test]
fn the_names_the_week_and_the_millisecond_of_a_time_are_computed_where_there_is_one() {
    // functions-time-dayofweekname, -monthname, -millisecond and -weekofyear: of `@timestamp`, or the field
    // that is named; no page says what an event without a time gives, so that is the vendor's.
    for (name, part) in [
        ("time:dayOfWeekName", r#""part":"weekday""#),
        ("time:monthName", r#""part":"month""#),
        ("time:millisecond", r#""call":"modulo""#),
        ("time:weekOfYear", r#""part":"yearday""#),
    ] {
        let lowered = module(&format!("y := {name}(field=t, timezone=UTC)"));
        assert!(lowered.contains(part), "{name}: {lowered}");
        assert!(
            lowered.contains(&format!("\"box\":\"{name}\"")),
            "{name}: {lowered}"
        );
        // Only the vendor reads the zone that a field names.
        // A millisecond is the same in every zone, so the field `@timezone` is not asked.
        let open = module(&format!("y := {name}(field=t)"));
        assert_eq!(
            open.contains("@timezone"),
            name != "time:millisecond",
            "{name}: {open}"
        );
        let zoned = module(&format!("y := {name}(timezoneField=z)"));
        assert!(!zoned.contains(part), "{name}: {zoned}");
        assert!(
            zoned.contains(&format!("\"box\":\"{name}\"")),
            "{name}: {zoned}"
        );
    }
}

#[test]
fn a_list_of_min_and_max_reads_numbers_as_they_do_alone() {
    // functions-stats, functions-min and functions-max: one group of all events, which gives
    // its row also of none, and each number read exactly.
    for query in ["[min(n), max(n)]", "stats([min(n), max(n)])"] {
        let lowered = module(query);
        assert!(
            lowered.contains(r#""fraction":"missing""#),
            "{query}: {lowered}"
        );
        assert!(
            lowered.contains(r#""on_empty":"row""#),
            "{query}: {lowered}"
        );
    }
}

#[test]
fn a_list_beside_several_rows_keeps_its_row_of_no_event() {
    // functions-stats: "If any of the subaggregators outputs zero rows, it is taken as it
    // is outputting a single empty row", so the one row is never open to being none.
    for query in ["[top(h), count()]", "[groupBy(h), max(n)]"] {
        let lowered = module(query);
        assert!(
            lowered.contains(r#""on_empty":"row""#),
            "{query}: {lowered}"
        );
        assert!(!lowered.contains(r#""on_empty":{"#), "{query}: {lowered}");
    }
}

#[test]
fn a_list_with_a_count_drops_the_count_of_rows_that_it_adds() {
    // functions-stats: a count() of no event may give a row or none, so the list counts its rows
    // under a name that no query writes, asks that count, and leaves it out of the row.
    let lowered = module("[count(), max(n)]");
    assert!(lowered.contains(r#""drop":["rows::"#), "{lowered}");
    assert!(lowered.contains("cql:empty_aggregate"), "{lowered}");
    assert!(
        lowered.contains(r#""fraction":"missing""#),
        "a list with count() reads max() exactly: {lowered}"
    );
}

#[test]
fn a_sum_in_a_list_is_taken_out_of_the_row_of_no_event() {
    // functions-stats gives one row of no event, and what sum() is in it is open, as a count is:
    // the list asks the count of rows that it adds, then drops it. max() beside it reads exactly.
    for query in ["[sum(n), max(n)]", "stats([sum(n), max(n), count()])"] {
        let lowered = module(query);
        assert!(!lowered.contains(r#""box""#), "{query}: {lowered}");
        assert!(lowered.contains(r#""drop":["rows::"#), "{query}: {lowered}");
        assert!(
            lowered.contains("cql:empty_aggregate"),
            "{query}: {lowered}"
        );
        assert!(lowered.contains("cql:sum_empty"), "{query}: {lowered}");
        assert!(
            lowered.contains(r#""fraction":"missing""#),
            "{query}: {lowered}"
        );
    }
}

/// A name of `include` that is quoted with its backticks is the field that they quote, the column
/// that `match()` then asks the table for.
#[test]
fn a_table_has_the_columns_that_its_include_quotes_in_backticks() {
    let made = module(
        "defineTable(query={t=def}, name=\"roles\", include=[u, \"`role`\"]) | match(\"roles\", field=u, include=role)",
    );
    assert!(!made.contains("\"box\":\"match\""), "{made}");
}

/// functions-definetable: `include` lists the columns, each parameter once, and a table has a
/// name. A pattern among the columns, a parameter written twice and an empty name are what no
/// page says anything of, so such a call is a box.
#[test]
fn a_table_that_no_page_writes_is_a_box() {
    for table in [
        r#"defineTable(query={t=def}, name="", include=[u])"#,
        r#"defineTable(query={t=def}, name="roles", include=["u*"])"#,
        r#"defineTable(query={t=def}, name="roles", include=[u], include=[role])"#,
    ] {
        let made = module(&format!("{table} | t=use"));
        assert!(made.contains(r#""box":"defineTable""#), "{table}: {made}");
    }
}

#[test]
fn the_flags_as_one_text_read_digits_alone_and_stand_from_the_lowest_bit() {
    let lowered = module("s := bitfield:extractFlagsAsString(field=f, flagNames=[[2,c],[0,a]])");
    // The number is held where the sum of its text and 0 is an `int`, as for one flag.
    assert!(lowered.contains("\"call\":\"type_of\""), "{lowered}");
    assert!(!lowered.contains("-?[0-9]+"), "{lowered}");
    let (a, c) = (
        lowered.find("\"const\":\"a\"").expect("the flag of bit 0"),
        lowered.find("\"const\":\"c\"").expect("the flag of bit 2"),
    );
    assert!(a < c, "{lowered}");
    // Two flags of one bit, a field that is computed and a parameter have no value here.
    for query in [
        "s := bitfield:extractFlagsAsString(field=f, flagNames=[[0,a],[0,b]])",
        "s := bitfield:extractFlagsAsString(field=lower(f), flagNames=[[0,a]])",
        "s := bitfield:extractFlagsAsString(field=?f, flagNames=[[0,a]])",
    ] {
        let lowered = module(query);
        assert!(
            !lowered.contains("\"call\":\"bit_and\""),
            "{query}: {lowered}"
        );
    }
}

#[test]
fn a_date_past_64_bits_of_nanoseconds_is_the_box_of_a_parsed_time() {
    // The year is read again where it stands: at the start, or behind it to the end.
    for format in ["yyyy-MM-dd HH:mm:ss", "dd/MM/yyyy", "MMM d HH:mm:ss yyyy"] {
        let lowered = module(&format!(
            "ms := parseTimestamp(\"{format}\", field=t, timezone=UTC)"
        ));
        assert!(
            lowered.contains("\"box\":\"parseTimestamp\""),
            "{format}: {lowered}"
        );
        // The year's first and last month tell whether its dates fit.
        assert!(
            lowered.contains("\"format\":\"%Y%m\""),
            "{format}: {lowered}"
        );
    }
}

#[test]
fn a_parsed_time_with_a_zone_takes_a_year_as_a_number_is_held() {
    // Only a number at the year's place can be a year past what a time holds.
    for format in [
        "yyyy-MM-dd HH:mm:ss",
        "dd/MM/yyyy",
        "HH:mm:ss dd.MM.yyyy",
        "dd-MMM-yyyy",
        "MMM d HH:mm:ss yyyy",
    ] {
        let lowered = module(&format!(
            "ms := parseTimestamp(\"{format}\", field=t, timezone=\"Europe/Paris\")"
        ));
        assert!(lowered.contains("\"type_of\""), "{format}: {lowered}");
        assert!(!lowered.contains("^-?[0-9]+$"), "{format}: {lowered}");
    }
}

#[test]
fn a_parsed_time_without_a_zone_is_no_time_unless_the_event_names_one() {
    // "the timestamp will not be parsed" without `timezone` and `@timezone`; only the
    // vendor reads the zone that the field names.
    let lowered = module("ms := parseTimestamp(\"dd/MM/yyyy\", field=t)");
    assert!(lowered.contains("@timezone"), "{lowered}");
    assert!(!lowered.contains("parse_time"), "{lowered}");
}

#[test]
fn the_letters_of_a_java_pattern_of_digits_are_read_as_java_has_them() {
    for (pattern, format) in [
        ("yyyy-MM-dd HH:mm:ss.SSS", "%Y-%m-%d %H:%M:%S.%3f"),
        ("yyyy-MM-dd'T'HH:mm:ss", "%Y-%m-%dT%H:%M:%S"),
        ("d/M/yyyy HH:mm", "%-d/%-m/%Y %H:%M"),
        ("yyyy ''%''", "%Y '%%'"),
    ] {
        let lowered = module(&format!(
            "ms := parseTimestamp(\"{pattern}\", field=t, timezone=UTC)"
        ));
        assert!(
            lowered.contains(&format!("\"format\":\"{format}\"")),
            "{pattern}: {lowered}"
        );
    }
}

#[test]
fn top_estimates_only_past_the_values_it_counts_exactly() {
    let counted = module("top(u)");
    assert!(counted.contains("cql:top_shown"), "{counted}");
    assert!(counted.contains("\"const\":6144"), "{counted}");
    assert!(!module("top(u, sum=n)").contains("cql:top_shown"));
}

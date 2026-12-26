//! Falco's rule condition: `src/falco/`.
#![expect(
    clippy::expect_used,
    reason = "helpers outside #[test] functions: a panic fails the test"
)]

use opentide_falco::exceptions::{Exception, Item, Strs};
use opentide_falco::expr::{LIST_OPERATORS, MODIFIERS, OPERATORS, TRANSFORMERS};
use opentide_lower::falco::{Definitions, lower, profile};
use opentide_lower::session::Refused;
use serde_json::{Value, json};

use crate::common::{cases, census, corpus, root};

fn text(of: &Value) -> String {
    of.as_str().expect("a text").to_owned()
}

fn item(of: &Value) -> Item {
    match of.as_array() {
        Some(all) => Item::List(all.iter().map(item).collect()),
        None => Item::Scalar(text(of)),
    }
}

fn strs(of: &Value) -> Strs {
    match of.as_array() {
        Some(all) => Strs::Many(all.iter().map(text).collect()),
        None => Strs::One(text(of)),
    }
}

/// The definitions a case gives beside its condition.
fn definitions(with: &Value) -> Definitions {
    let mut of = Definitions::default();
    if let Some(source) = with.get("source") {
        of.source = text(source);
    }
    of.appends_to = with.get("appends_to").map(text);
    if let Some(default_rules) = with.get("default_rules") {
        of.default_rules = default_rules.as_bool().expect("true or false");
    }
    if let Some(complete) = with.get("complete") {
        of.complete = complete.as_bool().expect("true or false");
    }
    for (name, condition) in with
        .get("macros")
        .and_then(Value::as_object)
        .into_iter()
        .flatten()
    {
        of.macros.insert(name.clone(), text(condition));
    }
    // Lists as an object, or as pairs of a name and items where the order of
    // definition matters or a name comes again.
    let pairs: Vec<(String, &Value)> = match with.get("lists") {
        Some(Value::Array(all)) => all.iter().map(|one| (text(&one[0]), &one[1])).collect(),
        other => other
            .and_then(Value::as_object)
            .into_iter()
            .flatten()
            .map(|(name, items)| (name.clone(), items))
            .collect(),
    };
    for (name, items) in pairs {
        let items = items.as_array().expect("items").iter().map(text).collect();
        of.lists.push((name, items));
    }
    for one in with
        .get("exceptions")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
    {
        of.exceptions.push(Exception {
            name: text(&one["name"]),
            fields: one.get("fields").map(strs),
            comps: one.get("comps").map(strs),
            values: one["values"]
                .as_array()
                .expect("values")
                .iter()
                .map(item)
                .collect(),
        });
    }
    of
}

#[test]
fn the_profile_has_the_whole_language() {
    let named = |of: &'static str, names: &[&str]| {
        names
            .iter()
            .map(|n| (of, (*n).to_owned()))
            .collect::<Vec<_>>()
    };
    assert!(LIST_OPERATORS.iter().all(|op| OPERATORS.contains(op)));
    let all = [
        named("connective", &["and", "or", "not"]),
        named("operator", OPERATORS),
        named("modifier", MODIFIERS),
        named("transformer", TRANSFORMERS),
        named("transformer", &["val"]),
    ]
    .concat();
    census(profile().expect("the profile"), all, &[]);
}

#[test]
fn the_cases_give_their_rows() {
    cases(profile().expect("the profile"), |case| {
        lower(&case.query, &definitions(&case.with))
    });
}

#[test]
fn every_condition_of_the_corpora_lowers() {
    let mut queries: Vec<(String, String, String)> = Vec::new();
    let testdata = root().join("crates/testdata");
    let read = |path: &std::path::Path| std::fs::read_to_string(path).expect("a condition");
    let files = |dir: std::path::PathBuf| {
        let mut all: Vec<_> = std::fs::read_dir(dir)
            .expect("a directory")
            .map(|e| e.expect("an entry").path())
            .collect();
        all.sort();
        all
    };
    for path in files(testdata.join("corpus/falco")) {
        let name = path
            .file_name()
            .expect("a name")
            .to_string_lossy()
            .into_owned();
        if name.ends_with("__valid.falco") {
            // The first line names the grammar rule the fixture is of.
            let text = read(&path);
            let condition = text.split_once('\n').expect("two lines").1;
            queries.push((name, "syscall".to_owned(), condition.trim_end().to_owned()));
        }
    }
    for dir in files(testdata.join("conformance/external/falco")) {
        if !dir.is_dir() {
            continue;
        }
        let source = dir
            .file_name()
            .expect("a name")
            .to_string_lossy()
            .into_owned();
        for path in files(dir) {
            let name = path
                .file_name()
                .expect("a name")
                .to_string_lossy()
                .into_owned();
            let falco = path.extension().is_some_and(|e| e == "falco");
            if falco && !name.contains(".broken.") {
                queries.push((format!("{source}/{name}"), source.clone(), read(&path)));
            }
        }
    }
    // The harness gives the lowering the text alone, so the source is found
    // by it.
    let sources: std::collections::HashMap<&str, &str> = queries
        .iter()
        .map(|(_, source, query)| (query.as_str(), source.as_str()))
        .collect();
    let all: Vec<(String, String)> = queries
        .iter()
        .map(|(name, _, query)| (name.clone(), query.clone()))
        .collect();
    corpus(profile().expect("the profile"), &all, |query| {
        let mut definitions = Definitions::default();
        // A cut text is one of no source; it is read as a system call's.
        if let Some(source) = sources.get(query) {
            (*source).clone_into(&mut definitions.source);
        }
        lower(query, &definitions)
    });
}

/// Lowers, and says why the lowering gave up, where it did.
fn gives_up(query: &str, definitions: &Definitions) -> Option<String> {
    lower(query, definitions).ok()?.gave_up
}

#[test]
fn a_deep_or_wide_condition_fits_a_small_stack() {
    let small = std::thread::Builder::new().stack_size(1 << 20);
    let run = small.spawn(|| {
        let mut with = Definitions::default();
        // A chain of macros, two that double with each level, and one that
        // calls itself.
        for n in 0..3000 {
            let next = format!("chain{}", n + 1);
            with.macros
                .insert(format!("chain{n}"), format!("a = 1 or not {next}"));
        }
        for n in 0..40 {
            let next = format!("twice{}", n + 1);
            with.macros
                .insert(format!("twice{n}"), format!("{next} and {next}"));
        }
        // The longest terms, at the bottom of as many macros as are expanded.
        for n in 0..9 {
            let next = format!("down{}", n + 1);
            with.macros
                .insert(format!("down{n}"), format!("a = 1 or {next}"));
        }
        let long = "basename(".repeat(40) + "proc.name" + &")".repeat(40) + " = a";
        with.macros.insert("down9".to_owned(), long);
        with.macros
            .insert("again".to_owned(), "a = 1 and again".to_owned());
        with.lists
            .push(("round".to_owned(), vec!["round".to_owned(), "x".to_owned()]));
        let mut nested = "proc.name = a".to_owned();
        for n in 0..18 {
            let join = if n % 2 == 0 { "and" } else { "or" };
            nested = format!("not (proc.pid = {n} {join} {nested})");
        }
        let queries = [
            "chain0".to_owned(),
            "twice0".to_owned(),
            "down0".to_owned(),
            "again".to_owned(),
            "proc.name in (round)".to_owned(),
            nested,
            "not ".repeat(5000) + "proc.name = a",
            "(".repeat(12) + "proc.name = a" + &")".repeat(12),
            vec!["proc.name = a"; 5000].join(" and "),
            format!("proc.name in ({})", vec!["a"; 5000].join(", ")),
            "tolower(".repeat(40) + "proc.name" + &")".repeat(40) + " = a",
            "len(".repeat(40) + "proc.name" + &")".repeat(40) + " = 1",
            "basename(".repeat(40) + "proc.aname" + &")".repeat(40) + " = a",
            "concat(".repeat(20) + "proc.name" + &", \"a\")".repeat(20) + " = a",
            // Terms as deep as the parser allows, under as many predicates
            // as a module gets.
            "not (proc.pid = 1 and ".repeat(5)
                + &"basename(".repeat(30)
                + "proc.name"
                + &")".repeat(30)
                + " = a"
                + &")".repeat(5),
        ];
        for query in &queries {
            let short: String = query.chars().take(60).collect();
            let made = lower(query, &with).map(|made| made.gave_up);
            assert_eq!(made, Ok(None), "{short}");
        }
    });
    run.expect("a thread").join().expect("no overflow");
}

#[test]
fn no_condition_makes_the_lowering_give_up() {
    const PARTS: [&str; 48] = [
        "and ",
        "or ",
        "not ",
        "(",
        ")",
        " ",
        "\n",
        ",",
        "proc.name",
        "fd.ip",
        "fd.net",
        "fd.port",
        "proc.aname",
        "proc.aname[2]",
        "fd.sip.name",
        "ka.user.groups",
        "evt.arg.flags",
        "evt.around[1]",
        "nothing",
        "spawned_process",
        "shells",
        " = ",
        " != ",
        " in ",
        " intersects ",
        " pmatch ",
        " glob ",
        " regex ",
        " < ",
        " contains ",
        " bcontains ",
        " exists",
        " anyof ",
        " oneof ",
        " allof ",
        "tolower(",
        "len(",
        "join(",
        "concat(",
        "val(",
        "b64(",
        "getopt(",
        "\"a b\"",
        "'[é'",
        "/etc",
        "10.0.0.0/8",
        "7",
        "é",
    ];
    arbtest::arbtest(|u| {
        let mut query = String::new();
        for _ in 0..u.int_in_range(1..=14)? {
            query.push_str(u.choose(&PARTS)?);
        }
        let mut with = Definitions::default();
        if u.arbitrary()? {
            "k8s_audit".clone_into(&mut with.source);
        }
        if u.arbitrary()? {
            "a plugin".clone_into(&mut with.source);
        }
        if u.arbitrary()? {
            with.appends_to = Some("evt.type = open".to_owned());
        }
        if u.arbitrary()? {
            let part = |u: &mut arbtest::arbitrary::Unstructured<'_>| {
                u.choose(&PARTS).map(|p| (*p).to_owned())
            };
            let row = vec![
                Item::Scalar(part(u)?),
                Item::List(vec![Item::Scalar(part(u)?)]),
            ];
            with.exceptions.push(Exception {
                name: part(u)?,
                fields: Some(Strs::Many(vec![part(u)?, part(u)?])),
                comps: Some(Strs::Many(vec![part(u)?, part(u)?])),
                values: vec![Item::List(row)],
            });
            with.exceptions.push(Exception {
                name: part(u)?,
                fields: Some(Strs::One(part(u)?)),
                comps: None,
                values: vec![Item::Scalar(part(u)?)],
            });
        }
        assert_eq!(
            gives_up(&query, &with),
            None,
            "{query} {:?}",
            with.exceptions
        );
        Ok(())
    })
    .budget_ms(4_000);
}

/// What Falco refuses, or what is not known, is a box that says so.
#[test]
fn what_falco_refuses_is_a_box() {
    // A list in a macro's condition, where the text it leaves there is none.
    let lists = json!({
        "lists": {"two": ["a", "b"], "none": []},
        "macros": {"m": "proc.name in two", "n": "proc.name = two", "o": "proc.name in none"},
    });
    let exception = |of: Value| json!({"exceptions": [of]});
    let none = json!({});
    for (query, with, why) in [
        ("m", &lists, "closed"),
        ("n", &lists, "closed"),
        ("o", &lists, "closed"),
        ("proc.name in three", &none, "unresolved"),
        ("proc.pid in (three)", &none, "unresolved"),
        ("proc.pid in (three)", &json!({"complete": true}), "closed"),
        ("fd.port = my_port", &none, "unresolved"),
        ("proc.pid = 0x10", &none, "closed"),
        ("proc.pid = 1.5", &none, "closed"),
        ("container.privileged = 1", &none, "closed"),
        ("fd.sip = ::ffff:1.2.3.4", &none, "closed"),
        ("fd.net = 10.0.0.0", &none, "closed"),
        ("fd.net intersects (\"10.0.0.0/8\")", &none, "unsupported"),
        ("evt.buffer bcontains 123", &none, "closed"),
        ("evt.buffer bcontains cafebabe", &none, "unsupported"),
        ("proc.name bcontains 12", &none, "closed"),
        ("proc.name glob \"[é]\"", &none, "unsupported"),
        ("proc.name glob \"[!a]?\"", &none, "unsupported"),
        ("proc.name regex \"(?i)a\"", &none, "closed"),
        ("proc.name regex \"[\\\\d]\"", &none, "closed"),
        ("proc.name = val(proc.pid)", &none, "closed"),
        ("proc.aname = val(proc.name)", &none, "closed"),
        (
            "evt.type = open",
            &exception(json!({"name": "e", "fields": ["proc.name", "fd.name"], "values": [["a"]]})),
            "closed",
        ),
        (
            "evt.type = open",
            &exception(json!({"name": "e", "values": ["a"]})),
            "unresolved",
        ),
        (
            "evt.type = open",
            &exception(json!({"name": "e", "fields": "proc.name", "values": [""]})),
            "closed",
        ),
        (
            "evt.type = open",
            &exception(json!({"name": "e", "fields": [], "values": []})),
            "closed",
        ),
        (
            "evt.type = open",
            &exception(
                json!({"name": "e", "fields": ["proc.name"], "comps": "=", "values": [["a"]]}),
            ),
            "closed",
        ),
        (
            "evt.type = open",
            &exception(json!({"name": "e", "fields": ["proc.name"], "comps": ["~"], "values": []})),
            "closed",
        ),
        (
            "evt.type = open",
            &exception(
                json!({"name": "e", "fields": "proc.name", "comps": "= a or proc.name in", "values": ["b"]}),
            ),
            "closed",
        ),
        (
            "evt.type = open",
            &exception(json!({"name": "e", "comps": "in", "values": ["a"]})),
            "closed",
        ),
    ] {
        let lowered = lower(query, &definitions(with)).expect("a module");
        assert_eq!(lowered.gave_up, None, "{query}");
        let module = lowered.module.write();
        let whys: Vec<&str> = ["closed", "unresolved", "unsupported"]
            .into_iter()
            .filter(|why| module.contains(&format!(r#""why":"{why}""#)))
            .collect();
        assert_eq!(whys, [why], "{query}: {module}");
    }
}

/// Falco refuses a macro that calls itself, at once or through another.
#[test]
fn a_macro_that_calls_itself_is_a_box() {
    for (query, macros, name) in [
        (
            "shell",
            json!({"shell": "proc.name = sh or shell"}),
            "shell",
        ),
        (
            "one",
            json!({"one": "two and evt.type = open", "two": "not one"}),
            "one",
        ),
    ] {
        let all = boxes_of(query, &json!({"macros": macros}));
        assert_eq!(all.len(), 1, "{query}: {all:?}");
        assert_eq!(all[0]["box"], name, "{query}");
        assert_eq!(all[0]["why"], "closed", "{query}");
    }
}

/// Falco joins the texts of a condition and its fragment, and `or` binds last.
/// An appended `and` after a condition with an `or` of its own would join only
/// the last part of it, so that is a box. An appended `or` never does.
#[test]
fn a_fragment_after_a_condition_with_an_or() {
    let with = json!({"appends_to": "evt.type = open or evt.type = execve"});
    for query in [
        "and proc.name = bash",
        "and proc.name = bash or proc.name = sh",
    ] {
        let all = boxes_of(query, &with);
        assert_eq!(all.len(), 1, "{query}: {all:?}");
        assert_eq!(all[0]["box"], "tuned_rule_condition", "{query}");
    }
    for query in ["or proc.name = bash", " \t\nor proc.name = bash"] {
        assert_eq!(boxes_of(query, &with), Vec::<Value>::new(), "{query}");
    }
}

/// A name is the rule's own macro, and only else one of Falco's default rules,
/// where those are loaded and have it for the rule's source.
#[test]
fn a_macro_is_the_rules_own_before_a_default_one() {
    assert_eq!(
        boxes_of("open_write", &json!({})),
        Vec::<Value>::new(),
        "a default macro"
    );
    let own = json!({"macros": {"open_write": "proc.name = mine"}});
    let lowered = lower("open_write", &definitions(&own)).expect("a module");
    let module = lowered.module.write();
    assert!(module.contains(r#""const":"mine""#), "{module}");
    assert!(!module.contains("evt.is_open_write"), "{module}");
    for with in [
        json!({"default_rules": false}),
        json!({"source": "k8s_audit"}),
    ] {
        let all = boxes_of("open_write", &with);
        assert_eq!(all.len(), 1, "{with}: {all:?}");
        assert_eq!(all[0]["box"], "open_write", "{with}");
        assert_eq!(all[0]["why"], "unresolved", "{with}");
    }
}

/// libsinsp's tree has one `not` for three of them, and the module keeps each as
/// it is written. Too many of them are past how deep a module may go, whatever
/// the tree says.
#[test]
fn every_written_not_counts_to_the_depth() {
    let written = |query: &str| {
        let lowered = lower(query, &Definitions::default()).expect("a module");
        lowered.module.write().matches(r#""not":"#).count()
    };
    for (query, nots) in [
        ("not not evt.type = open", 2),
        ("not (not evt.type = open)", 2),
        ("not not not evt.type = open", 3),
    ] {
        assert_eq!(written(query), nots, "{query}");
    }
    let many = format!("{}evt.type = open", "not not ".repeat(12));
    let all = boxes_of(&many, &json!({}));
    assert_eq!(all.len(), 1, "{all:?}");
    assert_eq!(all[0]["box"], "condition");
}

/// Where released versions of Falco answer in a way that a later one may
/// change, or that the order of a hash table picks, only the host says.
#[test]
fn what_falco_answers_its_own_way_is_a_box() {
    for (query, name) in [
        ("tolower(fd.types) in (file)", "in"),
        ("toupper(fd.types) intersects (FILE)", "intersects"),
        ("basename(fd.types) intersects (file)", "intersects"),
        ("proc.name in basename(proc.exepath)", "in"),
        ("proc.name intersects toupper(proc.pname)", "intersects"),
        ("tolower(proc.name) in tolower(proc.pname)", "in"),
        ("fd.cnet = anyof (\"10.0.0.0/8\")", "="),
        ("fd.snet == anyof (\"10.0.0.0/8\")", "=="),
        ("fd.lnet != allof (\"10.0.0.0/8\")", "!="),
        ("fd.rnet = anyof (\"10.0.0.0/8\", \"1.0.0.0/8\")", "="),
        ("join(toupper(\"-\"), (\"a\", proc.name)) = a", "join"),
        ("join(tolower(proc.name), fd.types) = a", "join"),
        (
            "concat(join(basename(proc.exe), (\"a\", \"b\")), \"c\") = a",
            "concat",
        ),
        ("proc.exepath pmatch (/l*/x, \"/?ib\")", "pmatch"),
        ("proc.name glob a\\", "glob"),
    ] {
        let all = boxes_of(query, &json!({}));
        assert_eq!(all.len(), 1, "{query}: {all:?}");
        assert_eq!(all[0]["box"], name, "{query}");
    }
    // Beside those, each is compared.
    for query in [
        "fd.types intersects (file)",
        "len(tolower(fd.types)) > 0",
        "tolower(proc.name) in (a, b)",
        "tolower(proc.name) intersects (a)",
        "tolower(proc.name) = tolower(proc.pname)",
        "proc.name = toupper(proc.pname)",
        "proc.name in val(proc.pname)",
        "tolower(proc.name) in val(proc.pname)",
        "fd.cnet = oneof (\"10.0.0.0/8\")",
        "fd.cnet = allof (\"10.0.0.0/8\")",
        "fd.cnet != anyof (\"10.0.0.0/8\")",
        "fd.cnet in (\"10.0.0.0/8\")",
        "fd.net = anyof (\"10.0.0.0/8\")",
        "join(\"-\", (\"a\", toupper(proc.name))) = a",
        "proc.exepath pmatch (\"/l*/x\", /usr)",
        "proc.aname[-1] = a",
    ] {
        assert_eq!(boxes_of(query, &json!({})), [] as [Value; 0], "{query}");
    }
}

/// A condition that the items of its lists leave no condition is refused, as
/// Falco refuses the rule. A list that names a later list twice doubles the
/// text at each such list, and is refused past a limit.
#[test]
fn a_condition_that_its_lists_break_is_refused() {
    let lists = json!({"lists": {"two": ["a", "b"], "none": [], "odd": ["a)b"]}});
    for query in [
        "proc.name in two",
        "proc.name = two",
        "proc.name in none",
        "proc.name in (odd)",
    ] {
        let refused = lower(query, &definitions(&lists));
        assert!(matches!(refused, Err(Refused::Syntax(..))), "{query}");
    }
    let doubling: Vec<Value> = (0..60)
        .map(|n| {
            let next = format!("l{}", n + 1);
            json!([format!("l{n}"), [next.clone(), next]])
        })
        .collect();
    let refused = lower(
        "proc.name in (l0)",
        &definitions(&json!({"lists": doubling})),
    );
    assert!(matches!(refused, Err(Refused::Syntax(..))));
}

/// The module says which lists were read: those of the condition and of each
/// macro's, with those whose items they take.
#[test]
fn the_lists_of_a_condition_and_its_macros_are_said_to_be_read() {
    let with = json!({
        "lists": [["inner", ["a"]], ["outer", ["inner"]], ["other", ["b"]], ["unused", ["c"]]],
        "macros": {"m": "fd.name in (other)"},
    });
    let lowered = lower("proc.name in (outer) and m", &definitions(&with)).expect("a module");
    let module = lowered.module.write();
    for name in ["list::outer", "list::inner", "list::other"] {
        assert!(module.contains(name), "{name}: {module}");
    }
    assert!(!module.contains("list::unused"), "{module}");
}

/// Every box of a module, wherever it stands.
fn boxes(of: &Value, into: &mut Vec<Value>) {
    match of {
        Value::Object(members) => {
            if members.contains_key("box") {
                into.push(of.clone());
            }
            members.values().for_each(|of| boxes(of, into));
        }
        Value::Array(items) => items.iter().for_each(|of| boxes(of, into)),
        _ => {}
    }
}

fn boxes_of(query: &str, with: &Value) -> Vec<Value> {
    let lowered = lower(query, &definitions(with)).expect("a module");
    assert_eq!(lowered.gave_up, None, "{query}");
    let module = serde_json::from_str(&lowered.module.write()).expect("JSON");
    let mut all = Vec::new();
    boxes(&module, &mut all);
    all
}

/// What only the event decides is asked of the event and the text of the test:
/// a box that reads its arguments only has to have the event among them.
#[test]
fn a_box_over_the_event_is_given_the_event() {
    for (query, name) in [
        ("b64(proc.cmdline) = id", "b64"),
        ("getopt(proc.args, \"nt:\")[t] = value", "getopt"),
        ("evt.rawarg.flags = 1", "evt.rawarg"),
    ] {
        let all = boxes_of(query, &json!({}));
        assert_eq!(all.len(), 1, "{query}: {all:?}");
        let made = &all[0];
        assert_eq!(made["box"], name, "{query}");
        assert_eq!(
            made["args"],
            json!([{"row": true}, {"const": query}]),
            "{query}"
        );
        assert_eq!(made["reads"], "args", "{query}");
        assert_eq!(made["same_answer"], "always", "{query}");
    }
}

/// A condition is true or false: where the host fails, a box is `missing`, so
/// its test is false and its row goes on.
#[test]
fn no_box_stops_its_row_when_the_host_fails() {
    let refused = json!({"exceptions": [
        {"name": "e", "fields": ["proc.name", "fd.name"], "values": [["a"]]}
    ]});
    let none = json!({});
    for (query, with) in [
        ("proc.pid = 0x10", &none),
        ("b64(proc.name) = x", &none),
        ("proc.name in three", &none),
        ("proc.name glob val(proc.pname)", &none),
        ("fd.sip.name = a", &none),
        ("nothing", &none),
        ("evt.type = open", &refused),
    ] {
        let all = boxes_of(query, with);
        assert!(!all.is_empty(), "{query}");
        for made in all {
            assert_eq!(made["on_failure"], "missing", "{query}: {made}");
        }
    }
}

/// Whether the bytes of one field are in those of another is no equality, so
/// only the host says. `evt.buffer` is the one field of bytes, so no log tells
/// the two readings apart.
#[test]
fn bytes_of_another_field_are_a_box() {
    for op in ["bcontains", "bstartswith"] {
        let query = format!("evt.buffer {op} val(evt.buffer)");
        let all = boxes_of(&query, &json!({}));
        assert_eq!(all.len(), 1, "{query}: {all:?}");
        let made = &all[0];
        assert_eq!(made["box"], op, "{query}");
        let args = made["args"].as_array().expect("arguments");
        assert_eq!(args.len(), 3, "{query}: {made}");
        assert_eq!(args[0]["field"], "evt.buffer", "{query}");
        assert_eq!(args[1]["field"], "evt.buffer", "{query}");
        assert_eq!(args[2]["const"], query, "{query}");
    }
}

/// Falco writes a list's items from the first that is not empty, so the empty
/// items at the start leave the condition whole.
#[test]
fn a_list_that_starts_with_empty_items_is_read() {
    let with = definitions(&json!({"lists": {"shells": ["", "", "bash"]}}));
    for query in ["proc.name in (shells)", "proc.name = shells"] {
        assert!(lower(query, &with).is_ok(), "{query}");
    }
}

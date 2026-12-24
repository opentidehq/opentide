//! Every language's lowering, held to the same three things: `common` says what.

mod common;

/// The runner itself: a case that is wrong is found, so that one that passes
/// says something.
mod runner {
    use std::sync::LazyLock;

    use opentide_lower::form::{Op, Plan, Predicate, Term};
    use opentide_lower::profile::{Profile, Wrong};
    use opentide_lower::session::Session;
    use opentide_lower::words::Truth;

    use crate::common::{Case, run};

    static PROFILE: LazyLock<Result<Profile, Wrong>> =
        LazyLock::new(|| Profile::read(&["profile = \"toy/1\"\nlanguage = \"toy\""]));

    fn said(expected: &str) -> Vec<String> {
        let case: Case = serde_json::from_str(&format!(
            r#"{{"name": "one", "query": "x", "covers": [], "says": "hand", "source": "-",
                "events": [{{"fields": {{"x": 1}}}}, {{"fields": {{"x": 2}}}}], {expected}}}"#
        ))
        .unwrap();
        let test = Predicate::test(
            Term::field("x", None),
            Op::Gt,
            vec![Term::constant(opentide_lower::form::Constant::Int(1))],
            Truth::False,
        );
        let session = Session::new(PROFILE.as_ref().unwrap(), "x");
        let lowered = session
            .finish(Plan::source(&["events".to_owned()]).filter(test))
            .unwrap();
        let module = serde_json::from_str(&lowered.module.write()).unwrap();
        run(&[(&case, module)])
    }

    #[test]
    fn a_right_case_passes() {
        assert_eq!(said(r#""ids": ["b"]"#), Vec::<String>::new());
        assert_eq!(said(r#""rows": [{"x": 2}]"#), Vec::<String>::new());
    }

    #[test]
    fn a_wrong_case_is_found() {
        for wrong in [
            r#""ids": ["a"]"#,
            r#""ids": []"#,
            r#""rows": [{"x": 1}]"#,
            r#""stops": true"#,
        ] {
            assert_eq!(said(wrong).len(), 1, "{wrong}");
        }
    }
}

/// Falco's rule condition: `src/falco/`.
#[expect(
    clippy::expect_used,
    reason = "helpers outside #[test] functions: a panic fails the test"
)]
mod falco {
    use opentide_falco::exceptions::{Exception, Item, Strs};
    use opentide_falco::expr::{LIST_OPERATORS, MODIFIERS, OPERATORS, TRANSFORMERS};
    use opentide_lower::falco::{Definitions, lower, profile};
    use serde_json::Value;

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
        for (name, condition) in with
            .get("macros")
            .and_then(Value::as_object)
            .into_iter()
            .flatten()
        {
            of.macros.insert(name.clone(), text(condition));
        }
        for (name, items) in with
            .get("lists")
            .and_then(Value::as_object)
            .into_iter()
            .flatten()
        {
            let items = items.as_array().expect("items").iter().map(text).collect();
            of.lists.insert(name.clone(), items);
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
                .insert("round".to_owned(), vec!["round".to_owned(), "x".to_owned()]);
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
}

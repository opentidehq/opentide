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
}

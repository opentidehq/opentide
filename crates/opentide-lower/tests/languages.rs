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

/// Datadog's log search syntax.
mod datadog {
    use opentide_datadog::Profile as Surface;
    use opentide_lower::datadog::{lower, profile};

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
                let text = std::fs::read_to_string(&path).unwrap();
                queries.push((name, text.trim_end_matches(['\n', '\r']).to_owned()));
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
}

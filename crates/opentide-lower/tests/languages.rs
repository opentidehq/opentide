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

mod exabeam {
    #![expect(clippy::unwrap_used, reason = "a test helper: a panic fails the test")]

    use std::path::PathBuf;

    use opentide_exabeam::Profile as Runs;
    use opentide_lower::exabeam::{lower, profile};

    use crate::common::{cases as run, census as held, corpus as read, root};

    /// What `with` says a case's query is: a search, or a correlation rule's.
    fn runs(with: Option<&str>) -> Runs {
        match with {
            Some("rule") => Runs::Rule,
            _ => Runs::Search,
        }
    }

    #[test]
    fn census() {
        let catalogue = opentide_exabeam::completions("", 0)
            .into_iter()
            .filter_map(|item| match item.kind.as_str() {
                "function" => Some(("function", item.label)),
                "keyword" => Some(("keyword", item.label)),
                _ => None,
            });
        held(profile().unwrap(), catalogue, &[]);
    }

    #[test]
    fn cases() {
        run(profile().unwrap(), |case| {
            lower(&case.query, runs(case.with.as_str()))
        });
    }

    /// `(name, query)` of the parser's fixtures, whose first line is a tag,
    /// and of the conformance queries that are not broken.
    fn queries() -> Vec<(String, String)> {
        let root = root().join("crates/testdata");
        let mut files: Vec<PathBuf> = Vec::new();
        for folder in [
            "corpus/exabeam",
            "conformance/exabeam/valid",
            "conformance/external/exabeam",
        ] {
            for entry in std::fs::read_dir(root.join(folder)).unwrap() {
                let path = entry.unwrap().path();
                let name = path.file_name().unwrap().to_string_lossy().into_owned();
                let wanted = if folder.starts_with("corpus") {
                    name.ends_with("__valid.exabeam")
                } else {
                    name.ends_with(".exabeam") && !name.contains(".broken.")
                };
                if wanted {
                    files.push(path);
                }
            }
        }
        files.sort();
        files
            .into_iter()
            .map(|path| {
                let text = std::fs::read_to_string(&path).unwrap();
                let text = match text.split_once('\n') {
                    Some((tag, query)) if tag.starts_with("# prod:") => query.to_owned(),
                    _ => text,
                };
                let name = path.file_name().unwrap().to_string_lossy().into_owned();
                (name, text.trim_end().to_owned())
            })
            .collect()
    }

    #[test]
    fn corpus() {
        let queries = queries();
        read(profile().unwrap(), &queries, |query| {
            let rule = queries
                .iter()
                .any(|(name, q)| q == query && name.contains(".rule."));
            lower(query, if rule { Runs::Rule } else { Runs::Search })
        });
    }
}

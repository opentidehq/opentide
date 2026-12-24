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

mod yaral {
    use opentide_lower::yaral::{lower, profile};
    use opentide_yaral::catalog::Functions;

    use crate::common::{self, root};

    /// What the profile has a row for beside the functions.
    const OTHERS: &[(&str, &[&str])] = &[
        (
            "operator",
            &[
                "=",
                "!=",
                "<",
                "<=",
                ">",
                ">=",
                "nocase",
                "/regex/",
                "in %list",
                "in regex %list",
                "in cidr %list",
                "and",
                "or",
                "not",
                "any",
                "all",
                "[n]",
                "[\"key\"]",
                "+ - * / %",
                "if",
                "placeholder",
                "event exists",
                "event absent",
                "event count",
                "any of [..]",
            ],
        ),
        ("window", &["over", "by", "before", "after"]),
        (
            "section",
            &[
                "meta",
                "events",
                "match",
                "outcome",
                "condition",
                "options",
                "export",
                "dedup",
                "order",
                "limit",
                "select",
                "unselect",
                "setup",
                "stage",
                "cross join",
            ],
        ),
        ("option", &["allow_zero_values", "suppression_window"]),
    ];

    #[test]
    fn census() {
        let functions = Functions::cached()
            .all()
            .map(|f| ("function", f.name.clone()));
        let others = OTHERS
            .iter()
            .flat_map(|(of, names)| names.iter().map(|n| (*of, (*n).to_owned())));
        common::census(profile().unwrap(), functions.chain(others), &[]);
    }

    #[test]
    fn cases() {
        common::cases(profile().unwrap(), |case| lower(&case.query));
    }

    #[test]
    fn corpus() {
        let mut queries = Vec::new();
        for dir in [
            "crates/testdata/corpus/yaral",
            "crates/testdata/conformance/external/yaral",
            "crates/testdata/conformance/google-yaral",
        ] {
            let mut paths: Vec<_> = std::fs::read_dir(root().join(dir))
                .unwrap()
                .map(|e| e.unwrap().path())
                .collect();
            paths.sort();
            for path in paths {
                let name = path.file_name().unwrap().to_string_lossy().into_owned();
                let query = path
                    .extension()
                    .is_some_and(|x| x.eq_ignore_ascii_case("yaral"))
                    && !name.contains(".broken.")
                    && !name.contains("__invalid.");
                if query {
                    queries.push((name, std::fs::read_to_string(&path).unwrap()));
                }
            }
        }
        common::corpus(profile().unwrap(), &queries, lower);
    }
}

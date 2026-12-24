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

    #[expect(clippy::unwrap_used, reason = "a helper of the tests below")]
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

mod kql {
    use std::collections::BTreeSet;

    use opentide_kql::{Catalog, Dialect};
    use opentide_lower::kql;
    use opentide_lower::session::{Lowered, Refused};

    use crate::common;

    /// The table `D` that the measured cases read.
    const TABLE: &str = include_str!("cases/kql.table.kql");

    fn lower(query: &str) -> Result<Lowered, Refused> {
        kql::lower(query, Dialect::Sentinel)
    }

    #[test]
    fn cases() {
        common::cases(kql::profile().unwrap(), |case| {
            if case.with == "D" {
                lower(&format!("{TABLE}{}", case.query))
            } else {
                lower(&case.query)
            }
        });
    }

    #[test]
    fn corpus() {
        // The queries, but those that do not parse and the control commands, of the parser's own corpus and of public rules.
        let mut queries = Vec::new();
        for folder in ["corpus/kql", "conformance/external/kql"] {
            let folder = common::root().join("crates/testdata").join(folder);
            for entry in std::fs::read_dir(&folder).unwrap() {
                let path = entry.unwrap().path();
                let name = path.file_name().unwrap().to_string_lossy().into_owned();
                let none = ["invalid", "broken", "control_command"];
                if path.extension().is_some_and(|e| e == "kql")
                    && !none.iter().any(|n| name.contains(n))
                {
                    queries.push((name, std::fs::read_to_string(&path).unwrap()));
                }
            }
        }
        queries.sort();
        common::corpus(kql::profile().unwrap(), &queries, lower);
    }

    #[test]
    fn census() {
        let catalog = Catalog::for_workspace(Dialect::Sentinel, "");
        let named = |of: &'static str, names: BTreeSet<String>| {
            names.into_iter().map(move |name| (of, name))
        };
        // A function's row may be one for each count of its arguments.
        let profile = kql::profile().unwrap();
        let known = |name: &String| {
            ["function", "aggregate"].iter().any(|of| {
                profile.row(of, name).is_some()
                    || (0..6).any(|n| profile.row(of, &format!("{name}::{n}")).is_some())
            })
        };
        let without: Vec<String> = catalog
            .function_names()
            .into_iter()
            .filter(|name| !known(name))
            .collect();
        assert!(without.is_empty(), "no row: {without:?}");
        let catalogue = named("stage", catalog.operator_names().into_iter().collect())
            .chain(named(
                "operator",
                catalog
                    .scalar_operators
                    .iter()
                    .map(|o| o.name.clone())
                    .collect(),
            ))
            .chain(named(
                "plugin",
                catalog.plugins.iter().map(|o| o.name.clone()).collect(),
            ));
        common::census(profile, catalogue, &[]);
    }

    /// What is too deep or too large for a module is a box of its own, and what
    /// goes round is not followed: none of these overflows the stack or takes
    /// longer than a real query.
    #[test]
    fn a_hostile_query_gives_a_module_or_a_reason() {
        let nested = |open: &str, close: &str, n: usize| {
            format!("T | extend x = {}a{}", open.repeat(n), close.repeat(n))
        };
        let mut doubles = "let f0 = (x: long) { x };\n".to_owned();
        for n in 1..40 {
            let last = n - 1;
            doubles += &format!("let f{n} = (x: long) {{ f{last}(x) + f{last}(x) }};\n");
        }
        let queries = [
            format!("T | extend x = a{}", " + a".repeat(5000)),
            format!("T | extend x = a{}", " * a".repeat(5000)),
            format!("T | extend x = 1{}", " + 1".repeat(5000)),
            format!("T | where a == 1{}", " and a == 1".repeat(1000)),
            format!("T{}", " | extend a = a + 1".repeat(1000)),
            nested("iff(b == 1, 1, ", ")", 150),
            nested("replace_string(", ", 'b', 'c')", 30),
            nested("strcat('x', ", ")", 100),
            format!("{doubles}T | extend y = f39(a)"),
            format!("{}T{}", "(".repeat(100), " | where a == 1)".repeat(100)),
            "let f = (x: long) { f(x) }; T | extend y = f(a)".to_owned(),
            format!("T | where a > {}d", "9".repeat(38)),
        ];
        for query in queries {
            let start: String = query.chars().take(60).collect();
            let lowered = lower(&query).unwrap_or_else(|e| panic!("{start}: {e}"));
            assert_eq!(lowered.gave_up, None, "{start}");
        }
        // The parser counts brackets, and not members.
        let members = format!("T | where a{} == 1", ".b".repeat(2000));
        assert!(lower(&members).is_err());
    }
}

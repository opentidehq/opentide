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

/// The CrowdStrike Query Language.
mod cql {
    use std::path::Path;

    use opentide_lower::cql::{lower, profile};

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
}

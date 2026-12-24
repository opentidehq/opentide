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

/// The files of a directory of `crates/testdata` with their texts, those whose
/// name ends as asked.
fn queries(directory: &str, wanted: impl Fn(&str) -> bool) -> Vec<(String, String)> {
    let path = common::root().join("crates/testdata").join(directory);
    let mut names: Vec<String> = std::fs::read_dir(&path)
        .unwrap_or_else(|e| panic!("{}: {e}", path.display()))
        .filter_map(Result::ok)
        .map(|entry| entry.file_name().to_string_lossy().into_owned())
        .filter(|name| wanted(name))
        .collect();
    names.sort();
    names
        .into_iter()
        .map(|name| {
            let text =
                std::fs::read_to_string(path.join(&name)).unwrap_or_else(|e| panic!("{name}: {e}"));
            (name, text)
        })
        .collect()
}

mod s1ql {
    use opentide_lower::s1ql::{lower, profile};
    use opentide_s1ql::catalog::{Catalog, FunctionKind};

    use crate::common;

    #[test]
    fn census() {
        let catalog = Catalog::cached();
        let operators = catalog
            .operators
            .iter()
            .map(|o| ("operator", o.name.clone()));
        let functions = catalog
            .functions
            .iter()
            .filter(|f| f.kind == FunctionKind::Scalar)
            .map(|f| ("scalar", f.name.clone()));
        let shortcuts = catalog
            .shortcuts
            .iter()
            .map(|s| ("shortcut", s.name.clone()));
        common::census(
            profile().unwrap(),
            operators.chain(functions).chain(shortcuts),
            &[],
        );
    }

    #[test]
    fn cases() {
        common::cases(profile().unwrap(), |case| lower(&case.query));
    }

    #[test]
    fn corpus() {
        let mut queries = crate::queries("corpus/s1ql", |name| {
            name.strip_suffix(".s1ql")
                .is_some_and(|stem| stem.ends_with("__valid"))
        });
        queries.extend(crate::queries("conformance/external/s1ql", |name| {
            let stem = name.strip_suffix(".s1ql");
            stem.is_some_and(|stem| !stem.ends_with(".broken"))
        }));
        common::corpus(profile().unwrap(), &queries, lower);
    }

    /// The parser allows 1,000 levels, and a thread may have 1 MB of stack.
    #[test]
    fn deep_queries_survive_a_small_stack() {
        let nested = |open: &str, inner: &str, close: &str, levels: usize| {
            format!("{}{inner}{}", open.repeat(levels), close.repeat(levels))
        };
        let queries = [
            nested("(", "a = 1", ")", 990),
            nested("!", "a", "", 990),
            nested("not ", "(a = 1)", "", 990),
            nested("(a = 1 and (b = 2 or ", "c", "))", 400),
            nested("(y ? ", "1", " : 0)", 300),
            nested("min(", "y", ", 1)", 300),
            nested("bool(", "y", ")", 900),
            format!("{} = 1", vec!["a"; 5000].join(" + ")),
        ];
        std::thread::Builder::new()
            .stack_size(1 << 20)
            .spawn(move || {
                for query in &queries {
                    let lowered = lower(query).unwrap();
                    assert_eq!(lowered.gave_up, None, "{query}");
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }
}

mod powerquery {
    use opentide_lower::profile::{Lowers, Row};
    use opentide_lower::s1ql::{lower_search, profile, search_profile};
    use opentide_mir::{Json, Kind};
    use opentide_s1ql::catalog::{Catalog, FunctionKind};

    use crate::common;

    #[test]
    fn census() {
        let catalog = Catalog::cached();
        let operators = catalog
            .operators
            .iter()
            .map(|o| ("operator", o.name.clone()));
        let functions = catalog.functions.iter().map(|f| {
            let of = match f.kind {
                FunctionKind::Scalar => "scalar",
                FunctionKind::Aggregate => "aggregate",
                FunctionKind::Window => "window",
                FunctionKind::Array => "array",
            };
            (of, f.name.clone())
        });
        let shortcuts = catalog
            .shortcuts
            .iter()
            .map(|s| ("shortcut", s.name.clone()));
        let commands = catalog.commands.iter().map(|c| ("command", c.name.clone()));
        common::census(
            search_profile().unwrap(),
            operators.chain(functions).chain(shortcuts).chain(commands),
            &[],
        );
    }

    #[test]
    fn cases() {
        common::cases(search_profile().unwrap(), |case| lower_search(&case.query));
    }

    #[test]
    fn corpus() {
        let queries = crate::queries("corpus/s1ql-search", |name| {
            name.strip_suffix(".powerquery")
                .is_some_and(|stem| stem.ends_with("__valid"))
        });
        common::corpus(search_profile().unwrap(), &queries, lower_search);
    }

    /// The two profiles share the rows of the initial filter's expressions.
    #[test]
    fn shared_rows_agree_with_the_rule_body() {
        let hunt = search_profile().unwrap();
        for (of, name, row) in profile().unwrap().rows() {
            if of == "shortcut" {
                continue;
            }
            let theirs = hunt.row(of, name).expect(name);
            assert_eq!(
                described(row).replace("s1ql:", "powerquery:"),
                described(theirs),
                "{of}::{name}"
            );
        }
    }

    fn text(of: &Json) -> String {
        match &of.kind {
            Kind::Null => "null".to_owned(),
            Kind::Bool(b) => b.to_string(),
            Kind::Int(n) => n.to_string(),
            Kind::Huge(minus, digits) => format!("{minus}{digits}"),
            Kind::Real(bits) => format!("r{bits}"),
            Kind::Str(s) => format!("{s:?}"),
            Kind::List(of) => format!("[{}]", of.iter().map(text).collect::<Vec<_>>().join(",")),
            Kind::Object(members) => format!(
                "{{{}}}",
                members
                    .iter()
                    .map(|(key, value)| format!("{key:?}:{}", text(value)))
                    .collect::<Vec<_>>()
                    .join(",")
            ),
        }
    }

    /// What a row says, as text.
    fn described(row: &Row) -> String {
        let lowers = match &row.lowers {
            Lowers::Term(json) => format!("term {}", text(json)),
            Lowers::Test(json) => format!("test {}", text(json)),
            Lowers::Code(says) => format!("code {says}"),
            Lowers::Box(signature) => format!("box {signature:?}"),
            Lowers::Nothing(says) => format!("nothing {says}"),
        };
        format!(
            "{lowers} {:?} {:?} {:?} {:?} {}",
            row.takes, row.gives, row.absent, row.status, row.source
        )
    }

    /// The parser allows 1,000 levels and any number of stages, and a thread may
    /// have 1 MB of stack.
    #[test]
    fn deep_queries_survive_a_small_stack() {
        let nested = |open: &str, inner: &str, close: &str, levels: usize| {
            format!("{}{inner}{}", open.repeat(levels), close.repeat(levels))
        };
        let queries = [
            "a = 1".to_owned() + &" | filter b = 2".repeat(400),
            "a = 1".to_owned() + &" | let c = c + 1".repeat(300),
            "a = 1".to_owned() + &" | sort b | limit 5".repeat(100),
            "a = 1".to_owned() + &" | group n = count() by a".repeat(200),
            "a = 1".to_owned() + &" | columns a, b".repeat(300),
            nested("| union (", "a = 1", "), (b = 2)", 200),
            nested(
                "| join (",
                "a = 1 | columns a",
                "), (b = 2 | columns b)",
                100,
            ),
            nested("x in (", "y = 1 | columns x", " | columns x)", 100),
            nested("a in (a = 1 and ", "b", " | columns a)", 100),
            format!("| let z = {}y{}", "array(".repeat(400), ")".repeat(400)),
            "| let z = x.len()".to_owned() + &".len()".repeat(500),
            format!(
                "| filter {}",
                nested("(a = 1 and (b = 2 or ", "c", "))", 400)
            ),
            // Stages that are read and then left in a box.
            format!("k in (a = 1{})", " | filter b = 2".repeat(40)),
            format!("| join (a = 1{}), (b = 2)", " | filter b = 2".repeat(40)),
        ];
        std::thread::Builder::new()
            .stack_size(1 << 20)
            .spawn(move || {
                for query in &queries {
                    let lowered = lower_search(query).unwrap();
                    assert_eq!(lowered.gave_up, None, "{query}");
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }
}

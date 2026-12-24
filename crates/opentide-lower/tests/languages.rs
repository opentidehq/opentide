//! Every language's lowering, held to the same three things: `common` says what.
#![expect(clippy::unwrap_used, reason = "a helper that fails fails its test")]

mod common;

#[path = "languages/sigma.rs"]
mod sigma;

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

/// SPL (#4519).
mod spl {
    use opentide_core::splunk_macros::{Macro, MacroWorkspace, Origin, Sharing, Tenant};
    use opentide_lower::spl::{Context, Macros, lower, profile};
    use opentide_spl::Catalog;

    use crate::common::{self, root};

    #[test]
    fn census() {
        let of = Catalog::cached();
        let commands = of.commands.iter().map(|c| ("command", c.name.clone()));
        let functions = of
            .functions
            .iter()
            .map(|f| (f.kind.as_deref().unwrap_or("eval"), f.name.clone()));
        let options = of
            .options
            .iter()
            .map(|o| ("option", format!("{}:{}", o.command, o.name)));
        let macros = of.macros.iter().map(|m| ("macro", m.name.clone()));
        let all = commands.chain(functions).chain(options).chain(macros);
        common::census(profile(), all, &[]);
    }

    /// `with` is the time zone of the user the search runs as.
    #[test]
    fn cases() {
        common::cases(profile(), |case| {
            let context = Context {
                zone: Some(case.with.as_str().unwrap_or("UTC")),
                ..Context::default()
            };
            lower(&case.query, &context)
        });
    }

    /// The public rules and the searches Splunk's own parser was asked about.
    fn corpus_of_searches() -> Vec<(String, String)> {
        let mut found = Vec::new();
        for (folder, only) in [
            ("corpus/spl", "__valid"),
            ("oracles/spl", ""),
            ("conformance/external/spl", ""),
        ] {
            let folder = root().join("crates/testdata").join(folder);
            for file in std::fs::read_dir(&folder).unwrap() {
                let path = file.unwrap().path();
                let name = path.file_name().unwrap().to_string_lossy().into_owned();
                if path.extension().is_none_or(|e| e != "spl")
                    || name.contains(".broken")
                    || !name.contains(only)
                {
                    continue;
                }
                let text = std::fs::read_to_string(&path).unwrap();
                // The corpus has a line of its own before the search.
                let search = match text.split_once('\n') {
                    Some((head, rest)) if head.starts_with("``` prod:") => rest.to_owned(),
                    _ => text,
                };
                found.push((name, search));
            }
        }
        found.sort();
        found
    }

    #[test]
    fn corpus() {
        common::corpus(profile(), &corpus_of_searches(), |search| {
            lower(search, &Context::default())
        });
    }

    fn defined(name: &str, args: &[&str], definition: &str) -> Macro {
        Macro {
            name: name.to_owned(),
            args: args.iter().map(|a| (*a).to_owned()).collect(),
            definition: definition.to_owned(),
            iseval: false,
            validation: String::new(),
            description: String::new(),
            app: None,
            sharing: Sharing::Global,
            tenants: vec!["one".to_owned()],
            origin: Origin::File(0),
        }
    }

    /// A macro is read as its definition, and a part of the module says that it
    /// comes from one; a macro nobody defined is a box.
    #[test]
    fn a_macro_is_its_definition() {
        let workspace = MacroWorkspace {
            macros: vec![
                defined("events_of", &["host"], "index=main h=$host$"),
                defined("allowed", &[], "search NOT u=svc OR u=root"),
            ]
            .into(),
            ..MacroWorkspace::default()
        };
        let tenant = Tenant {
            name: "one".to_owned(),
            app: "search".to_owned(),
        };
        let macros = Some(Macros {
            workspace: &workspace,
            tenant: &tenant,
            catalogue: &|_| Vec::new(),
        });
        let search = "`events_of(web1)` | `allowed` | stats count by u";
        let known = lower(search, &Context { macros, zone: None }).unwrap();
        assert_eq!(known.gave_up, None);
        let known = known.module.write();
        assert!(!known.contains("\"box\""), "{known}");
        assert!(known.contains("\"via\""), "{known}");
        assert!(known.contains("\"web1\""), "{known}");

        let unknown = lower(search, &Context::default()).unwrap();
        assert_eq!(unknown.gave_up, None);
        let unknown = unknown.module.write();
        assert!(unknown.contains("\"unresolved\""), "{unknown}");
    }

    /// `eval "a{f}"=1` sets the field that `a` and the value of `f` name, so
    /// which one is not known (measured).
    #[test]
    fn a_field_named_by_a_value_is_a_box() {
        for search in [
            "index=main | eval \"a{f}\"=1",
            "index=main | eval b=1, \"{f}\"=2",
        ] {
            let lowered = lower(search, &Context::default()).unwrap();
            assert_eq!(lowered.gave_up, None, "{search}");
            let module = lowered.module.write();
            assert!(module.contains("\"box\""), "{module}");
            assert!(!module.contains("{f}\","), "{module}");
        }
    }

    fn levels(of: &serde_json::Value) -> usize {
        match of {
            serde_json::Value::Array(all) => 1 + all.iter().map(levels).max().unwrap_or(0),
            serde_json::Value::Object(all) => 1 + all.values().map(levels).max().unwrap_or(0),
            _ => 0,
        }
    }

    /// `opentide-mir` reads 64 levels. A long search stays under them, by plans
    /// of their own for its stages and a box for an expression that nests more.
    #[test]
    fn a_long_search_nests_little() {
        let of =
            |join: &str, one: fn(usize) -> String| (0..70).map(one).collect::<Vec<_>>().join(join);
        for search in [
            format!("index=main | eval x={}", of("+", |i| format!("f{i}"))),
            format!("index=main | eval x={}", of(".", |i| format!("f{i}"))),
            format!("index=main | eval {}", of(", ", |i| format!("x=x+{i}"))),
            format!("index=main {}", of(" ", |i| format!("| eval x=x+{i}"))),
            format!("index=main | where {}", of(" XOR ", |i| format!("f{i}=1"))),
            format!("index=main | where {}", of(" OR ", |i| format!("f{i}=1"))),
            format!(
                "index=main | eval x={}f{}",
                "lower(".repeat(50),
                ")".repeat(50)
            ),
        ] {
            let lowered = lower(&search, &Context::default()).unwrap();
            assert_eq!(lowered.gave_up, None, "{search}");
            let module = serde_json::from_str(&lowered.module.write()).unwrap();
            assert!(
                levels(&module) <= 64,
                "{} levels: {search}",
                levels(&module)
            );
        }
    }

    /// Without the user's zone, where a day begins is open.
    #[test]
    fn a_zone_nobody_gave_is_open() {
        let search = "index=main | bin _time span=1d | stats count by _time";
        let of = |zone| {
            let context = Context { macros: None, zone };
            lower(search, &context).unwrap().module.write()
        };
        assert!(of(None).contains("spl:zone"), "{}", of(None));
        assert!(!of(Some("Europe/Paris")).contains("spl:zone"));
    }
}

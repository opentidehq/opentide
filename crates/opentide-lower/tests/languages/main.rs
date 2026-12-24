//! Every language's lowering, held to the same three things: `common` says what.
#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

#[path = "../common/mod.rs"]
mod common;

mod cql;
mod datadog;
mod exabeam;
mod falco;
mod powerquery;
mod s1ql;
mod yaral;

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

/// The runner itself: a case that is wrong is found, so that one that passes
/// says something.
#[expect(clippy::unwrap_used, reason = "a test helper: a panic fails the test")]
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

/// Sigma: its modifiers, the attributes of its three kinds of document, and its correlations.
mod sigma {
    use opentide_lower::session::{Lowered, Refused};
    use opentide_lower::sigma::{Context, lower, profile};
    use opentide_sigma::Dialect;
    use opentide_sigma::catalog::{Catalog, CatalogKind, Document, Spec};
    use serde::Deserialize;

    use crate::common::{Case, cases, census, corpus, root};

    #[test]
    fn every_entry_has_a_row() {
        let spec = Spec::cached();
        let modifiers = spec
            .modifiers()
            .iter()
            .map(|m| ("modifier", m.name.clone()));
        let own = Catalog::cached(CatalogKind::HarfangLab)
            .dialect_only_modifiers()
            .map(|m| ("modifier", m.name.clone()));
        let types = spec
            .correlation_types()
            .iter()
            .map(|t| ("correlation type", t.name.clone()));
        let attributes = [
            ("detection", Document::Detection),
            ("correlation", Document::Correlation),
            ("filter", Document::Filter),
        ]
        .into_iter()
        .flat_map(|(of, document)| spec.attributes(document).map(move |a| (of, a.path.clone())));
        census(
            profile(),
            modifiers.chain(own).chain(types).chain(attributes),
            &[],
        );
    }

    /// What a case gives beside its rule.
    #[derive(Default, Deserialize)]
    #[serde(default, deny_unknown_fields)]
    struct With {
        /// The rule is HarfangLab's.
        harfanglab: bool,
        /// Other files.
        files: Vec<(String, String)>,
    }

    #[test]
    fn every_case_gives_its_rows() {
        cases(profile(), |case: &Case| {
            let with: With = if case.with.is_null() {
                With::default()
            } else {
                serde_json::from_value(case.with.clone()).unwrap()
            };
            let files: Vec<(&str, &str)> = with
                .files
                .iter()
                .map(|(name, text)| (name.as_str(), text.as_str()))
                .collect();
            let dialect = if with.harfanglab {
                Dialect::HarfangLab
            } else {
                Dialect::Standard
            };
            lower(
                &case.query,
                &Context {
                    dialect,
                    files: &files,
                },
            )
        });
    }

    /// The rules of a folder of the repository's test data, by name.
    fn rules(folder: &str) -> Vec<(String, String)> {
        let mut all: Vec<(String, String)> = std::fs::read_dir(root().join(folder))
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| path.extension().is_some_and(|e| e == "sigma" || e == "yml"))
            .map(|path| {
                let name = path.file_name().unwrap().to_string_lossy().into_owned();
                (name, std::fs::read_to_string(&path).unwrap())
            })
            .filter(|(name, _)| !name.contains(".broken.") && !name.contains("__invalid"))
            .collect();
        all.sort();
        assert!(!all.is_empty(), "{folder}");
        all
    }

    fn alone(source: &str) -> Result<Lowered, Refused> {
        lower(source, &Context::default())
    }

    #[test]
    fn every_public_rule_lowers() {
        let mut all = rules("crates/testdata/conformance/external/sigma");
        all.extend(rules("crates/testdata/conformance/sigma/valid"));
        all.extend(rules("crates/testdata/corpus/sigma"));
        // HarfangLab's have a test of their own, and a filter alone finds nothing.
        all.retain(|(name, _)| !name.contains(".harfanglab.") && !name.starts_with("filter"));
        corpus(profile(), &all, alone);
    }

    #[test]
    fn every_harfanglab_rule_lowers() {
        let mut all = rules("crates/testdata/conformance/sigma/valid");
        all.retain(|(name, _)| name.contains(".harfanglab."));
        assert!(!all.is_empty());
        for (name, rule) in all {
            let context = Context {
                dialect: Dialect::HarfangLab,
                files: &[],
            };
            let lowered = lower(&rule, &context).unwrap();
            assert_eq!(lowered.gave_up, None, "{name}");
        }
    }

    /// What random edits of the cases showed to be left out of a module, or in it twice.
    #[test]
    fn a_broken_rule_keeps_its_parts() {
        let rule =
            "title: r\nname: r\nlogsource:\n  product: t\ndetection:\n  s:\n    f: a\n    g: b\n";
        let whole = format!("{rule}  condition: s\n");
        let count = |by: &str, more: &str| {
            format!(
                "title: c\ncorrelation:\n  type: event_count\n  rules: [r]\n  group-by: {by}\n  timespan: 1m\n  condition:\n    gte: 2\n{more}---\n{whole}"
            )
        };
        for broken in [
            // No condition, so no search has a place in one.
            rule.to_owned(),
            // No log source.
            whole.replace("product", "prod uct"),
            // Written twice.
            format!("detection:\n{whole}"),
            // A key named twice.
            count("[u, u]", ""),
            // A correlation with the name of the rule it is of, which is then its own.
            count("[u]", "name: r\n"),
            // A part of a collection of Sigma 1.
            format!("action: global\n{whole}"),
        ] {
            let lowered = alone(&broken).unwrap();
            assert_eq!(lowered.gave_up, None, "{broken}");
        }
    }

    #[test]
    fn a_filter_alone_is_no_query() {
        for (name, rule) in rules("crates/testdata/conformance/sigma/valid") {
            if name.starts_with("filter") {
                assert!(matches!(alone(&rule), Err(Refused::Empty)), "{name}");
            }
        }
    }
}

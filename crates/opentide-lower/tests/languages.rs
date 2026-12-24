//! Every language's lowering, held to the same three things: `common` says what.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a panic is how a test fails, also in the helpers outside #[test]"
)]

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

mod esql {
    use opentide_esql::Catalog;
    use opentide_lower::esql::{Context, lower, profile};
    use serde::Deserialize;

    use crate::common::{Case, cases, census, corpus};

    /// What a case gives beside its query.
    #[derive(Debug, Default, Deserialize)]
    #[serde(deny_unknown_fields)]
    struct With {
        limit: Option<u32>,
    }

    fn context(case: &Case) -> Context {
        let with: Option<With> = serde_json::from_value(case.with.clone()).unwrap();
        Context {
            limit: with.unwrap_or_default().limit,
        }
    }

    #[test]
    fn every_entry_has_a_row() {
        let catalogue = Catalog::cached();
        let commands = catalogue.commands.iter().map(|c| ("command", &c.name));
        let functions = catalogue.functions.iter().map(|f| ("function", &f.name));
        let operators = catalogue.operators.iter().map(|o| ("operator", &o.name));
        let types = catalogue.types.iter().map(|t| ("type", &t.name));
        census(
            profile(),
            commands
                .chain(functions)
                .chain(operators)
                .chain(types)
                .map(|(of, name)| (of, name.clone())),
            &[],
        );
    }

    #[test]
    fn a_query_gives_what_elasticsearch_gives() {
        cases(profile(), |case| lower(&case.query, context(case)));
    }

    /// The queries of the corpus that parse.
    #[test]
    fn every_query_lowers() {
        let queries = crate::corpus_of("esql", opentide_esql::parses);
        corpus(profile(), &queries, |query| {
            lower(query, Context::default())
        });
    }

    /// Elastic's public rules, whose licence keeps them out of this repository:
    /// a file of `{"lang", "id", "query"}` lines that `OPENTIDE_ELASTIC_RULES`
    /// names.
    #[test]
    #[ignore = "needs the rules: OPENTIDE_ELASTIC_RULES"]
    fn every_public_rule_lowers() {
        crate::elastic_rules("esql", profile(), |query| lower(query, Context::default()));
    }
}

mod eql {
    use opentide_eql::Catalog;
    use opentide_lower::eql::{Context, lower, profile};
    use serde::Deserialize;

    use crate::common::{cases, census, corpus};

    /// What a case gives beside its query: what a request says.
    #[derive(Debug, Default, Deserialize)]
    #[serde(deny_unknown_fields, default)]
    struct With {
        category: Option<String>,
        timestamp: Option<String>,
        tiebreaker: Option<String>,
    }

    #[test]
    fn every_entry_has_a_row() {
        let catalogue = Catalog::cached();
        let functions = catalogue.functions.iter().map(|f| ("function", &f.name));
        let pipes = catalogue.pipes.iter().map(|p| ("pipe", &p.name));
        census(
            profile(),
            functions.chain(pipes).map(|(of, name)| (of, name.clone())),
            &[],
        );
    }

    #[test]
    fn a_query_gives_what_elasticsearch_gives() {
        cases(profile(), |case| {
            let with: Option<With> = serde_json::from_value(case.with.clone()).unwrap();
            let with = with.unwrap_or_default();
            let context = Context {
                indices: &[],
                category: with.category.as_deref(),
                timestamp: with.timestamp.as_deref(),
                tiebreaker: with.tiebreaker.as_deref(),
            };
            lower(&case.query, context)
        });
    }

    /// The queries of the corpus that parse.
    #[test]
    fn every_query_lowers() {
        let queries = crate::corpus_of("eql", |query| {
            opentide_eql::parser::parse(query).errors.is_empty()
        });
        corpus(profile(), &queries, |query| {
            lower(query, Context::default())
        });
    }

    /// Elastic's public rules: see the same test of `esql`.
    #[test]
    #[ignore = "needs the rules: OPENTIDE_ELASTIC_RULES"]
    fn every_public_rule_lowers() {
        let context = Context {
            indices: &["logs-*"],
            ..Context::default()
        };
        crate::elastic_rules("eql", profile(), |query| lower(query, context));
    }
}

/// The queries of a language's corpus that parse, by the name of their file.
fn corpus_of(language: &str, parses: impl Fn(&str) -> bool) -> Vec<(String, String)> {
    let folder = common::root().join("crates/testdata/corpus").join(language);
    let mut files: Vec<_> = std::fs::read_dir(folder)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    files.sort();
    files
        .iter()
        .map(|path| {
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            (name, std::fs::read_to_string(path).unwrap())
        })
        .filter(|(_, query)| parses(query))
        .collect()
}

/// Lowers the rules of one language in the file that `OPENTIDE_ELASTIC_RULES`
/// names.
fn elastic_rules(
    language: &str,
    profile: &opentide_lower::profile::Profile,
    lower: impl Fn(&str) -> Result<opentide_lower::session::Lowered, opentide_lower::session::Refused>,
) {
    #[derive(serde::Deserialize)]
    struct Rule {
        id: String,
        lang: String,
        query: String,
    }
    let path = std::env::var("OPENTIDE_ELASTIC_RULES").unwrap();
    let queries: Vec<(String, String)> = std::fs::read_to_string(path)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str::<Rule>(line).unwrap())
        .filter(|rule| rule.lang == language)
        .map(|rule| (rule.id, rule.query))
        .collect();
    common::corpus_as(profile, "rules", &queries, lower);
}

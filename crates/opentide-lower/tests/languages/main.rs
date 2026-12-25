//! Every language's lowering, held to the same three things: `common` says what.

#[path = "../common/mod.rs"]
mod common;

mod cql;
mod datadog;
mod eql;
mod esql;
mod exabeam;
mod falco;
mod kql;
mod kuery;
mod lucene;
mod powerquery;
mod s1ql;
mod sigma;
mod spl;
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

/// The queries of a language's corpus that parse, by the name of their file.
#[expect(clippy::unwrap_used, reason = "a test helper: a panic fails the test")]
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
#[expect(clippy::unwrap_used, reason = "a test helper: a panic fails the test")]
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

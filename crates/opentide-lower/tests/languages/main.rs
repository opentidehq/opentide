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

    use opentide_lower::form::{Keys, Limit, Op, Order, Plan, Predicate, Term};
    use opentide_lower::profile::{Profile, Wrong};
    use opentide_lower::session::Session;
    use opentide_lower::words::{PastKeep, Truth};

    use crate::common::{Case, evaluate, run};

    static PROFILE: LazyLock<Result<Profile, Wrong>> =
        LazyLock::new(|| Profile::read(&["profile = \"toy/1\"\nlanguage = \"toy\""]));

    /// What the reference says of a case, and what the proved evaluator says.
    fn said(expected: &str) -> [Vec<String>; 2] {
        said_of(&[1, 2], expected, |plan| plan)
    }

    /// The same for these values of `x`, with something more after the module's
    /// filter.
    fn said_of(x: &[i64], expected: &str, then: impl Fn(Plan) -> Plan) -> [Vec<String>; 2] {
        let events: Vec<String> = x
            .iter()
            .map(|x| format!(r#"{{"fields": {{"x": {x}}}}}"#))
            .collect();
        let case: Case = serde_json::from_str(&format!(
            r#"{{"name": "one", "query": "x", "covers": [], "says": "hand", "source": "-",
                "events": [{}], {expected}}}"#,
            events.join(",")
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
            .finish(then(Plan::source(&["events".to_owned()]).filter(test)))
            .unwrap();
        let module = serde_json::from_str(&lowered.module.write()).unwrap();
        let cases = [(&case, module)];
        [run(&cases), evaluate::run(&cases).0]
    }

    #[test]
    fn a_right_case_passes() {
        for right in [r#""ids": ["b"]"#, r#""rows": [{"x": 2}]"#] {
            assert_eq!(said(right), [const { Vec::<String>::new() }; 2], "{right}");
        }
    }

    #[test]
    fn a_run_that_fails_is_told_from_one_that_gives_no_row() {
        // Two rows pass the filter, and one more than this lets through.
        let fails = |plan: Plan| {
            plan.keep(Limit::stated(1), Keys::None, Order::default())
                .past(PastKeep::Fail)
        };
        let none = [const { Vec::<String>::new() }; 2];
        assert_eq!(said_of(&[2, 3], r#""stops": true"#, fails), none);
        assert_eq!(said_of(&[2], r#""ids": ["a"]"#, fails), none);
        // A run that fails gives no row, and is still not one without rows.
        let empty = said_of(&[2, 3], r#""rows": []"#, fails);
        assert_eq!(empty.map(|of| of.len()), [1, 1]);
    }

    #[test]
    fn a_wrong_case_is_found() {
        for wrong in [
            r#""ids": ["a"]"#,
            r#""ids": []"#,
            r#""rows": [{"x": 1}]"#,
            r#""stops": true"#,
        ] {
            assert_eq!(said(wrong).map(|of| of.len()), [1, 1], "{wrong}");
        }
    }
}

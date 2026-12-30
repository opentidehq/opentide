//! Every language's lowering, held to the same three things: `common` says what.

#[path = "../common/mod.rs"]
mod common;

mod cql;
mod datadog;
mod eql;
mod eql_pipes;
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

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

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

/// A query of one of Elastic's public rules, with what the rule says beside it.
struct Rule {
    /// The rule's file in the checkout, and the key of the query in it.
    name: String,
    query: String,
    /// The index patterns the rule reads; none when nobody says, as for a
    /// hunt, or for a rule over a data view, whose indices are Kibana's.
    indices: Vec<String>,
    category: Option<String>,
    timestamp: Option<String>,
    tiebreaker: Option<String>,
}

/// The `.toml` files below a directory of the checkout.
#[expect(clippy::unwrap_used, reason = "a test helper: a panic fails the test")]
fn rule_files(directory: &Path, out: &mut Vec<PathBuf>) {
    let entries =
        std::fs::read_dir(directory).unwrap_or_else(|e| panic!("{}: {e}", directory.display()));
    for entry in entries {
        let path = entry.unwrap().path();
        if path.is_dir() {
            rule_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "toml") {
            out.push(path);
        }
    }
}

/// The language of a rule's query, by its `type` and `language`, as
/// `opentide_analysis::tide::elastic_query_language` reads them.
fn language_of(rule_type: Option<&str>, language: Option<&str>) -> Option<&'static str> {
    match rule_type? {
        "esql" => Some("esql"),
        "eql" => Some("eql"),
        "query" | "threshold" | "new_terms" | "threat_match" => match language {
            None | Some("kuery") => Some("kuery"),
            Some("lucene") => Some("lucene"),
            Some(_) => None,
        },
        _ => None,
    }
}

/// The queries of one language in a rule's file: the rule's query, its threat
/// query, and those of a hunt that lists exactly one language.
fn queries_of(language: &str, name: &str, file: &toml::Table, out: &mut Vec<Rule>) {
    let empty = toml::Table::new();
    let rule = file.get("rule").and_then(toml::Value::as_table);
    let rule = rule.unwrap_or(&empty);
    let text = |key: &str| rule.get(key).and_then(toml::Value::as_str);
    let owned = |key: &str| text(key).map(str::to_owned);
    let strings = |key: &str| -> Vec<String> {
        let all = rule.get(key).and_then(toml::Value::as_array);
        let all = all.into_iter().flatten();
        all.filter_map(toml::Value::as_str)
            .map(str::to_owned)
            .collect()
    };
    let index = if text("data_view_id").is_some() {
        Vec::new()
    } else {
        strings("index")
    };
    let mut add = |key: &str, query: &str, indices: Vec<String>| {
        out.push(Rule {
            name: format!("{name}#{key}"),
            query: query.to_owned(),
            indices,
            category: owned("event_category_override"),
            timestamp: owned("timestamp_field"),
            tiebreaker: owned("tiebreaker_field"),
        });
    };
    if language_of(text("type"), text("language")) == Some(language)
        && let Some(query) = text("query")
    {
        add("query", query.trim_end(), index);
    }
    if text("type") == Some("threat_match")
        && language_of(text("type"), text("threat_language")) == Some(language)
        && let Some(query) = text("threat_query")
    {
        add("threat_query", query.trim_end(), strings("threat_index"));
    }
    let Some(hunt) = file.get("hunt").and_then(toml::Value::as_table) else {
        return;
    };
    let list = |key: &str| hunt.get(key).and_then(toml::Value::as_array);
    let languages: Vec<&str> = list("language")
        .into_iter()
        .flatten()
        .filter_map(toml::Value::as_str)
        .collect();
    let of_hunt = match languages.as_slice() {
        ["ES|QL"] => "esql",
        ["EQL"] => "eql",
        _ => return,
    };
    if of_hunt == language {
        let queries = list("query").into_iter().flatten();
        for (at, query) in queries.filter_map(toml::Value::as_str).enumerate() {
            add(&format!("hunt.query.{at}"), query.trim(), Vec::new());
        }
    }
}

/// Lowers the queries of one language of Elastic's public rules, read from the
/// `elastic/detection-rules` checkout that `OPENTIDE_DETECTION_RULES` names.
/// Their licence keeps them out of this repository. The nightly pins the
/// commit, which the snapshot of each language counts: a new pin records them
/// again. A count below the minimum of `scripts/ci/minimums.toml` fails.
#[expect(clippy::unwrap_used, reason = "a test helper: a panic fails the test")]
fn elastic_rules(
    language: &str,
    profile: &opentide_lower::profile::Profile,
    lower: impl Fn(&Rule) -> Result<opentide_lower::session::Lowered, opentide_lower::session::Refused>,
) {
    let root = std::env::var_os("OPENTIDE_DETECTION_RULES").map_or_else(
        || panic!("OPENTIDE_DETECTION_RULES names the checkout"),
        PathBuf::from,
    );
    let mut files = Vec::new();
    for directory in ["rules", "rules_building_block", "hunting"] {
        rule_files(&root.join(directory), &mut files);
    }
    files.sort();
    let mut rules = Vec::new();
    for path in &files {
        let text = std::fs::read_to_string(path).unwrap();
        let file: toml::Table = text
            .parse()
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let name = path.strip_prefix(&root).unwrap_or(path);
        queries_of(language, &name.to_string_lossy(), &file, &mut rules);
    }
    if !rules.is_empty() {
        let queries: Vec<(&str, &str)> = rules
            .iter()
            .map(|rule| (rule.name.as_str(), rule.query.as_str()))
            .collect();
        let by_name: BTreeMap<&str, &Rule> = rules
            .iter()
            .map(|rule| (rule.name.as_str(), rule))
            .collect();
        common::corpus_as(profile, "rules", &queries, |name, query| {
            let rule = by_name.get(name).unwrap();
            // A query cut short is lowered with what its rule says too.
            lower(&Rule {
                name: name.to_owned(),
                query: query.to_owned(),
                indices: rule.indices.clone(),
                category: rule.category.clone(),
                timestamp: rule.timestamp.clone(),
                tiebreaker: rule.tiebreaker.clone(),
            })
        });
    }
    let status = std::process::Command::new("python3")
        .arg("-I")
        .arg(common::root().join("scripts/ci/compared.py"))
        .arg(format!("lower.elastic.{language}"))
        .arg(rules.len().to_string())
        .status()
        .unwrap();
    assert!(status.success(), "too few {language} rules lowered");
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
